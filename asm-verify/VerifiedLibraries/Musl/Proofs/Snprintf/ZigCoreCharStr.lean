/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv

import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame

/-!
# Verified `%c`, `%s`, and `%.*s` Arms of Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreCharStr`)

Proves the character (`%c`, `bArmChar = 127`) and string (`%s` / `%.*s`, `bArmStr = 162`)
conversion arms of Zig 0.17.1 / musl 1.2.5 `printf_core` on ProofLib V5 `MidProg`
(`CoreWpBlk`), chaining through `strnlen` (`coreStrnlenV4Spec`) and
`core_emit_lstr_epilogue_ok` at `bEmitPrefixLStr` (`b185`) back to `bLoop` (`b1`):

- `coreArmCharArgs`, `coreArmStrArgs`: exact `entryLocs`-matched block argument lists.
- `printfCoreRodataMem_nullStr`: persistent projection of `symNullStr` (`"(null)\0"`).
- `core_arm_char_ok`: `%c` (all widths, `-` left-adjust, precision ignored), reclaiming both
  `buf` (`[ab 0 + 360 .. 384)`) and `arg` (`[ab 0 + 384 .. 392)`).
- `core_arm_str_ok`: `%s` and `%.*s` covering NUL-terminated strings, non-NUL-terminated
  bounded `%.*s` buffers (`FmtArgMem.str`), and NULL pointers (`FmtArgMem.nullStr`),
  preserving `valMem.mem` intact and reclaiming `arg`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

local macro "anyWpBlk" onExit:term:arg ext:term:arg ab:term:arg post:term:arg blk:term:arg args:term:arg : term =>
  `(wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg $ext { tlsBase := 0#64 } (fun o _ => $onExit o))
      .erased $ext { tlsBase := 0#64 } zigPrintfCore_l2 $ab $post $post (fun o _ => $onExit o) $blk $args)

/-! ## 1. Pure Bitvector, Formatting, & Separation-Logic Helpers -/

private theorem fmtFlags_noZeroPad_idem (fl0 : FmtFlags) :
    ({ (if fl0.leftAdj then { fl0 with zeroPad := false } else fl0) with zeroPad := false } : FmtFlags) =
      { fl0 with zeroPad := false } := by
  cases fl0 with | mk l a z p s => cases l <;> rfl

private theorem fmtDirectiveBytes_char_eq (fl0 : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (v : BitVec 64) :
    fmtDirectiveBytes fl0 wNat prec len .c (.int v) =
      fmtPadAssemble { fl0 with zeroPad := false } wNat 1 [] [v.truncate 8] := by
  simp only [fmtDirectiveBytes, FmtArg.asInt64, fmtFlags_noZeroPad_idem]

private theorem fmtDirectiveBytes_str_eq (fl0 : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (arg : FmtArg) :
    let src := match arg with | .str bs => bs | _ => nullStrBytes
    let body := match prec with | none => src | some pNat => src.take pNat
    fmtDirectiveBytes fl0 wNat prec len .s arg =
      fmtPadAssemble { fl0 with zeroPad := false } wNat body.length [] body := by
  cases arg <;> cases prec <;> simp only [fmtDirectiveBytes, fmtFlags_noZeroPad_idem]

private theorem bv32_msb_iff (x : BitVec 32) : x.msb = true ↔ 2 ^ 31 ≤ x.toNat := by
  rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]

private theorem bv32_strnlen_bound (pVal : BitVec 32) :
    (if pVal.ult 0x7fffffff#32 = true then pVal else 0x7fffffff#32).zeroExtend 64 =
      BitVec.ofNat 64 (if pVal.msb then 0x7fffffff else pVal.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hmsb := bv32_msb_iff pVal; have hlt := pVal.isLt
  by_cases hm : pVal.msb = true
  · have hge := hmsb.mp hm
    have hnf : pVal.ult 0x7fffffff#32 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    simp only [hm, ↓reduceIte, hnf, Bool.false_eq_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · have hmf : pVal.msb = false := Bool.eq_false_iff.mpr hm
    have hlo : pVal.toNat < 2 ^ 31 := by
      have : ¬ (2 ^ 31 ≤ pVal.toNat) := fun h => hm (hmsb.mpr h); omega
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    by_cases hcmp : pVal.ult 0x7fffffff#32 = true
    · simp only [hcmp, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pVal.toNat < 2 ^ 64)]
    · have hcf : pVal.ult 0x7fffffff#32 = false := Bool.eq_false_iff.mpr hcmp
      have hge : 0x7fffffff ≤ pVal.toNat := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hcf; omega
      have heq : pVal.toNat = 0x7fffffff := by omega
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat, heq]

private theorem bv64_tbz31_eq (pVal : BitVec 32) :
    ((pVal.zeroExtend 64 &&& 0x0000000080000000#64) == 0#64) = !pVal.msb := by
  have hbit : (pVal.zeroExtend 64 &&& 0x0000000080000000#64) =
      if pVal.msb then 0x0000000080000000#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h31 : i = 31
    · subst h31
      have hmsb : pVal.getLsbD 31 = pVal.msb := by rw [BitVec.msb_eq_getLsbD_last]
      rw [hmsb]; cases pVal.msb <;> decide
    · have hzero : (0x0000000080000000#64 : BitVec 64).getLsbD i = false := by
        revert i hi h31; decide
      cases pVal.msb <;> simp [hzero]
  rw [hbit]; cases pVal.msb <;> decide

private theorem bv64_trunc32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

private theorem bv64_ofNat_maxlen_toNat (pVal : BitVec 32) :
    (BitVec.ofNat 64 (if pVal.msb then 0x7fffffff else pVal.toNat)).toNat =
      if pVal.msb then 0x7fffffff else pVal.toNat := by
  have hlt := pVal.isLt
  cases pVal.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ptsTo_split_app {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : (bs1 ++ bs2).length ≤ 2 ^ 64) :
    ptsTo addr dq (bs1 ++ bs2) ⊢
      ptsTo addr dq bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2 := by
  have h := AtomSep.ptsTo_split_prefix (addr := addr) (dq := dq) (bs := bs1 ++ bs2)
    (n := bs1.length) (by simp) hlen
  simp only [List.take_left, List.drop_left] at h; rw [h]; exact Entails.refl _

private theorem ptsTo_nullStr_va (addr : BitVec 64) :
    ptsTo addr .discarded (nullStrBytes ++ [0#8]) ⊢
      ⌜addr.toNat + 7 ≤ 2 ^ 64⌝ ∗ ptsTo addr .discarded (nullStrBytes ++ [0#8]) := by
  have hDup : ptsTo addr .discarded (nullStrBytes ++ [0#8]) ⊢
      ptsTo addr .discarded (nullStrBytes ++ [0#8]) ∗
      ptsTo addr .discarded (nullStrBytes ++ [0#8]) := by rw [← pers_dup]; exact Entails.refl _
  refine Entails.trans hDup (sepConj_mono ?_ (Entails.refl _))
  refine Entails.trans (AtomSep.ptsTo_va_bound (by decide : nullStrBytes ++ [0#8] ≠ [])) ?_
  exact pure_elim fun h => pure_intro (by
    have hlen : (nullStrBytes ++ [0#8]).length = 7 := by decide
    have hva : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega)

private theorem strnlen_str_args (pVal : BitVec 32) (bs tail : List (BitVec 8))
    (hNoNul : 0#8 ∉ bs)
    (hCase : (bs.length < 2 ^ 31 ∧ ∃ rest, tail = 0#8 :: rest) ∨
             (∃ p, (if pVal.msb then none else some pVal.toNat) = some p ∧ p ≤ bs.length ∧ p < 2 ^ 31)) :
    let maxlenNat := if pVal.msb then 0x7fffffff else pVal.toNat
    let body := if pVal.msb then bs else bs.take pVal.toNat
    let rest := (if pVal.msb then [] else bs.drop pVal.toNat) ++ tail
    body ++ rest = bs ++ tail ∧ 0#8 ∉ body ∧ body.length < 2 ^ 31 ∧
    (maxlenNat = body.length ∨ (body.length < maxlenNat ∧ ∃ t, rest = 0#8 :: t)) ∧
    (pVal.msb = true → ∃ t, rest = 0#8 :: t) := by
  cases hm : pVal.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt31 : pVal.toNat < 2 ^ 31 := by
      have hmsb := bv32_msb_iff pVal
      have : ¬ (2 ^ 31 ≤ pVal.toNat) := fun h => Bool.false_ne_true (hm ▸ hmsb.mpr h); omega
    refine ⟨by rw [← List.append_assoc, List.take_append_drop],
      fun hmem => hNoNul (List.mem_of_mem_take hmem),
      by simp only [List.length_take]; omega, ?_, False.elim⟩
    rcases hCase with ⟨_, rest0, rfl⟩ | ⟨p, hp, hple, _⟩
    · by_cases hle : pVal.toNat ≤ bs.length
      · left; simp only [List.length_take]; omega
      · right
        have hdrop : bs.drop pVal.toNat = [] := List.drop_eq_nil_of_le (by omega)
        exact ⟨by simp only [List.length_take]; omega, rest0, by simp [hdrop]⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
      subst hp; left; simp only [List.length_take]; omega
  · simp only [↓reduceIte, List.nil_append]
    rcases hCase with ⟨hLen, rest0, rfl⟩ | ⟨_, hp, _, _⟩
    · refine ⟨trivial, hNoNul, hLen, ?_, fun _ => ⟨rest0, rfl⟩⟩
      by_cases heq : bs.length = 0x7fffffff
      · left; omega
      · right; exact ⟨by omega, rest0, rfl⟩
    · simp [hm] at hp

/-! ## 2. Shared `%s` Engine (`b163` → `b164`/`b165` → `b185` → `b1`) -/

private theorem core_arm_str_b163_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem bodyPtr argVal : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc body rest : List (BitVec 8)}
    {bodyDq : Dfrac} {flEff : FmtFlags} {pVal : BitVec 32} {F F' : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      ext.calls symStrnlen 10 (coreStrnlenV4Spec (ptr, maxlen, dq, xs, rest)))
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hNoNul : 0#8 ∉ body) (hFullVa : bodyPtr.toNat + (body ++ rest).length ≤ 2 ^ 64)
    (hBodyLt : body.length < 2 ^ 31)
    (hStrnCond : (if pVal.msb then 0x7fffffff else pVal.toNat) = body.length ∨
      (body.length < (if pVal.msb then 0x7fffffff else pVal.toNat) ∧ ∃ t, rest = 0#8 :: t))
    (hNulWhenNoPrec : pVal.msb = true → ∃ t, rest = 0#8 :: t)
    (hCntLt : cnt < 2 ^ 31) (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble flEff wNat body.length [] body).length < 2 ^ 31)
    (hAfter : (ptsTo bodyPtr bodyDq body ∗ ptsTo (bodyPtr + BitVec.ofNat 64 body.length) bodyDq rest ∗
       ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat body.length [] body) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat body.length [] body).length fp v8')) :
    (ptsTo bodyPtr bodyDq (body ++ rest) ∗ sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢
    anyWpBlk onExit ext ab post 163
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (flEff.toMask.zeroExtend 64), Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 cntRem, Val.int .w64 bodyPtr,
       Val.int .w64 (BitVec.ofNat 64 wNat), Val.int .w64 (pVal.zeroExtend 64)] := by
  prog_steps_block
  rw [bv32_strnlen_bound]
  prog_ext_call! (hStrnlen bodyPtr
    (BitVec.ofNat 64 (if pVal.msb then 0x7fffffff else pVal.toNat)) bodyDq body rest) => r0
  · refine ⟨rfl, rfl, hNoNul, hFullVa, ?_⟩; rw [bv64_ofNat_maxlen_toNat]; exact hStrnCond
  · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
    prog_steps_block
    rw [bv64_tbz31_eq]
    have hEmit : ∀ (v8mid : BitVec 128), v8mid.truncate 64 = v8.truncate 64 →
        (ptsTo bodyPtr bodyDq (body ++ rest) ∗ sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
         ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) ⊢
        anyWpBlk onExit ext ab post 165
          [Val.int .w64 (BitVec.ofNat 64 body.length), Val.int .w64 (BitVec.ofNat 64 cnt),
           Val.int .w64 sc.fAddr, Val.int .w64 sPtr, Val.int .w64 (flEff.toMask.zeroExtend 64),
           Val.int .w64 fp, Val.v128 v8mid, Val.int .w64 cntRem,
           Val.int .w64 (bodyPtr + BitVec.ofNat 64 body.length), Val.int .w64 bodyPtr,
           Val.int .w64 (BitVec.ofNat 64 wNat)] := by
      intro v8mid hV8mid; prog_steps_block
      have hEnc32 : ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w32 (Val.int .w32 flEff.toMask)) =
          ptsToU32 (ab 0 + 104#64) .full flEff.toMask := rfl
      rw [hEnc32, bv64_trunc32_zext64_ofNat hBodyLt]
      have hBodyVa : bodyPtr.toNat + body.length ≤ 2 ^ 64 := by
        have : (body ++ rest).length = body.length + rest.length := List.length_append; omega
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo bodyPtr bodyDq (body ++ rest) ∗ (ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
          sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 384#64) .full argVal ∗ F)) ?_
      refine Entails.trans (sepConj_mono (ptsTo_split_app (by omega)) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm)
        (core_emit_lstr_epilogue_any_ok (ext := ext) (sc := sc) (ab := ab)
          (post := post) (cnt := cnt) (wNat := wNat) (pNat := body.length) (sPtr := sPtr) (fp := fp)
          (cntRem := cntRem) (endPtr := bodyPtr + BitVec.ofNat 64 body.length)
          (bodyPtr := bodyPtr) (v8 := v8mid) (td := td) (acc := acc) (bodyBytes := body)
          (bodyDq := bodyDq) (flEff := flEff)
          (F := ptsTo (bodyPtr + BitVec.ofNat 64 body.length) bodyDq rest ∗
                ptsToU64 (ab 0 + 384#64) .full argVal ∗ F) (F' := F')
          hFwritex hPad hFl rfl hBodyVa hCntLt hCntRem hWLt hBodyLt hBodyLt hNoOvf hAfter
          (fun v8' hV8' => hLoop v8' (hV8'.trans hV8mid)))
    cases hm : pVal.msb
    · prog_branch_true; exact hEmit _ (by assumption)
    · prog_branch_false
      obtain ⟨rest0, hRestEq⟩ := hNulWhenNoPrec hm
      have hLenAll : (body ++ ([0#8] ++ rest0)).length ≤ 2 ^ 64 := by
        have : body ++ ([0#8] ++ rest0) = body ++ rest := by rw [hRestEq]; rfl
        rw [this]; omega
      have hLenTail : ([0#8] ++ rest0).length ≤ 2 ^ 64 := by
        have : (body ++ ([0#8] ++ rest0)).length = body.length + ([0#8] ++ rest0).length := List.length_append
        omega
      have hSplit3 : ptsTo bodyPtr bodyDq (body ++ rest) ⊢ ptsTo bodyPtr bodyDq body ∗
          ptsTo (bodyPtr + BitVec.ofNat 64 body.length) bodyDq [0#8] ∗
          ptsTo (bodyPtr + BitVec.ofNat 64 body.length + 1#64) bodyDq rest0 := by
        rw [hRestEq, show (0#8 :: rest0) = [0#8] ++ rest0 from rfl]
        exact Entails.trans (ptsTo_split_app hLenAll) (sepConj_mono (Entails.refl _) (ptsTo_split_app hLenTail))
      have hCoal3 : (ptsTo bodyPtr bodyDq body ∗ ptsTo (bodyPtr + BitVec.ofNat 64 body.length) bodyDq [0#8] ∗
          ptsTo (bodyPtr + BitVec.ofNat 64 body.length + 1#64) bodyDq rest0) ⊢ ptsTo bodyPtr bodyDq (body ++ rest) := by
        rw [hRestEq, show (0#8 :: rest0) = [0#8] ++ rest0 from rfl]
        exact Entails.trans (sepConj_mono (Entails.refl _) (AtomSep.ptsTo_coalesce_entails rfl))
          (AtomSep.ptsTo_coalesce_entails rfl)
      refine Entails.trans (sepConj_mono hSplit3 (Entails.refl _)) ?_
      prog_steps_block; prog_branch_false
      exact Entails.trans (by sep_perm : _ ⊢
          (ptsTo bodyPtr bodyDq body ∗ ptsTo (bodyPtr + BitVec.ofNat 64 body.length) bodyDq [0#8] ∗
           ptsTo (bodyPtr + BitVec.ofNat 64 body.length + 1#64) bodyDq rest0) ∗
          (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU64 (ab 0 + 384#64) .full argVal ∗ F))
        (Entails.trans (sepConj_mono hCoal3 (Entails.refl _)) (hEmit _ (by assumption)))

/-! ## 3. Public Block-Argument Helpers & `.rodata` Projection -/

public section

/-- Exact 8-value argument list for `bArmChar` (`b127`, `off=0x084c`, `%c`). -/
@[expose] def coreArmCharArgs (cnt : Nat) (fAddr sPtr : BitVec 64)
    (flNoZero : BitVec 32) (fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (w : Nat) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr,
   Val.int .w64 (flNoZero.zeroExtend 64), Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 cntRem, Val.int .w64 (BitVec.ofNat 64 w)]

/-- Exact 9-value argument list for `bArmStr` (`b162`, `off=0x0a08`, `%s` / `%.*s`). -/
@[expose] def coreArmStrArgs (cnt : Nat) (fAddr sPtr : BitVec 64)
    (flNoZero : BitVec 32) (fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (w : Nat) (pVal : BitVec 32) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr, Val.int .w64 sPtr,
   Val.int .w64 (flNoZero.zeroExtend 64), Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 cntRem, Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (pVal.zeroExtend 64)]

/-- Extract persistent `"(null)\0"` ownership from `printfCoreRodataMem`. -/
theorem printfCoreRodataMem_nullStr (symAddr : SymId → BitVec 64) :
    printfCoreRodataMem symAddr ⊢ ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) := by
  unfold printfCoreRodataMem
  exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))))))

/-! ## 4. Verified `%c` Conversion Arm (`bArmChar`, `b127` → `b128` → `b185` → `b1`) -/

/-- `Arm64EnvCtx`-polymorphic `%c` arm from `bArmChar` (`b127`, `0x084c`) through
    `bEmitPrefixLStr` (`b185`) back to `bLoop` (`b1`): loads the low byte from `arg`
    (`[ab 0 + 384]`), writes it to `buf[23]` (`ab 0 + 383`), clears `ZERO_PAD` into `[ab 0 + 104]`,
    emits via `core_emit_lstr_epilogue_any_ok`, and reclaims both `buf` and `arg` back to
    `ptsToUninit`. -/
theorem core_arm_char_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {prec : Option Nat} {len : FmtLength}
    {sPtr fp cntRem v : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl0 : FmtFlags} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes fl0 wNat prec len .c (.int v)).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes fl0 wNat prec len .c (.int v)
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full v ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmChar
      (coreArmCharArgs cnt sc.fAddr sPtr ({ fl0 with zeroPad := false } : FmtFlags).toMask
        fp v8 cntRem wNat) := by
  let flEff : FmtFlags := { fl0 with zeroPad := false }
  have hBufSplit : ptsToUninit (ab 0 + 360#64) 24 ⊢
      ptsToUninit (ab 0 + 360#64) 23 ∗ ptsToUninit (ab 0 + 383#64) 1 :=
    AtomSep.spatial_ptsToUninit_carve_prefix rfl (by rw [BitVec.add_assoc]; rfl) (by omega) (by omega)
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono hBufSplit (Entails.refl _)))))) ?_
  dsimp only [bArmChar, coreArmCharArgs]
  prog_steps_block; prog_steps_block
  have hEnc32 : ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w32 (Val.int .w32 flEff.toMask)) =
      ptsToU32 (ab 0 + 104#64) .full flEff.toMask := rfl
  have hEnc8 : ptsTo (ab 0 + 383#64) .full (Val.encodeLE .w8 (Val.int .w8 (v.truncate 8))) =
      ptsTo (ab 0 + 383#64) .full [v.truncate 8] := rfl
  rw [hEnc32, hEnc8]
  have hBodyVa : (ab 0 + 383#64).toNat + [v.truncate 8].length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 383 < 2 ^ 64)]
    simp only [List.length_singleton]; omega
  have hNoOvf' : cnt + (fmtPadAssemble flEff wNat 1 [] [v.truncate 8]).length < 2 ^ 31 := by
    rwa [← fmtDirectiveBytes_char_eq fl0 wNat prec len v]
  have hAfter : (ptsTo (ab 0 + 383#64) .full [v.truncate 8] ∗
       (ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 360#64) 23 ∗ ptsToU64 (ab 0 + 384#64) .full v ∗ F)) ⊢
      |==> (ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) := by
    have hBuf := coreBuf_downgrade (ab 0) [v.truncate 8] (by simp)
    simp only [List.length_singleton] at hBuf
    exact Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (ab 0 + 360#64) 23 ∗ ptsTo (ab 0 + 383#64) .full [v.truncate 8]) ∗
       ptsToU64 (ab 0 + 384#64) .full v) ∗
      (ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ F))
      (Entails.trans (sepConj_mono (bupd_pair hBuf (coreArg_downgrade (ab 0) v)) (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  exact Entails.trans (by sep_perm)
    (core_emit_lstr_epilogue_any_ok (ext := ext) (sc := sc) (ab := ab)
      (post := post) (cnt := cnt) (wNat := wNat) (pNat := 1) (sPtr := sPtr) (fp := fp)
      (cntRem := cntRem) (endPtr := ab 0 + 384#64) (bodyPtr := ab 0 + 383#64)
      (v8 := v8) (td := td) (acc := acc) (bodyBytes := [v.truncate 8]) (bodyDq := .full)
      (flEff := flEff)
      (F := ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToUninit (ab 0 + 360#64) 23 ∗ ptsToU64 (ab 0 + 384#64) .full v ∗ F)
      (F' := ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
             ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F)
      hFwritex hPad (fun _ => rfl) (by rw [BitVec.add_assoc]; rfl) hBodyVa hCntLt hCntRem hWLt (by omega)
      (by simp) hNoOvf' hAfter
      (fun v8' hV8' => by
        rw [← fmtDirectiveBytes_char_eq fl0 wNat prec len v]
        exact Entails.trans (by sep_perm) (hLoop v8' hV8')))

/-- Verified `%c` arm from `bArmChar` (`b127`, `0x084c`) through `bEmitPrefixLStr` (`b185`)
    back to `bLoop` (`b1`): loads the low byte from `arg` (`[ab 0 + 384]`), writes it to
    `buf[23]` (`ab 0 + 383`), clears `ZERO_PAD` into `[ab 0 + 104]`, emits via
    `core_emit_lstr_epilogue_ok`, and reclaims both `buf` and `arg` back to `ptsToUninit`. -/
theorem core_arm_char_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {prec : Option Nat} {len : FmtLength}
    {sPtr fp cntRem v : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl0 : FmtFlags} {F : SepProp}
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes fl0 wNat prec len .c (.int v)).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes fl0 wNat prec len .c (.int v)
      (sc.fileOwn true (acc ++ out) ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToU64 (ab 0 + 384#64) .full v ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmChar
      (coreArmCharArgs cnt sc.fAddr sPtr ({ fl0 with zeroPad := false } : FmtFlags).toMask
        fp v8 cntRem wNat) :=
  core_arm_char_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hAb0NoWrap hCntLt hCntRem hWLt hNoOvf hLoop

/-! ## 5. Verified `%s` / `%.*s` Conversion Arm (`bArmStr`, `b162` → `b163` → `b164`/`b165` → `b185` → `b1`) -/

/-- `Arm64EnvCtx`-polymorphic `%s` / `%.*s` arm from `bArmStr` (`b162`, `0x0a08`) through `strnlen`
    (`symStrnlen`) and `bEmitPrefixLStr` (`b185`) back to `bLoop` (`b1`). Covers NUL-terminated
    strings, non-NUL-terminated bounded `%.*s` buffers (`FmtArgMem.str`), and NULL pointers
    (`FmtArgMem.nullStr`), preserving `valMem.mem` intact and reclaiming `arg`. -/
theorem core_arm_str_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {prec : Option Nat} {len : FmtLength}
    {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl0 : FmtFlags}
    {pVal : BitVec 32} {valMem : FmtArgMem} {F : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      ext.calls symStrnlen 10 (coreStrnlenV4Spec (ptr, maxlen, dq, xs, rest)))
    (hPrec : prec = if pVal.msb then none else some pVal.toNat)
    (hValid : FmtConvValValid .s prec valMem)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes fl0 wNat prec len .s valMem.toArg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes fl0 wNat prec len .s valMem.toArg
      (sc.fileOwn true (acc ++ out) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ valMem.mem ∗ F) ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (ptsTo (ext.symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗ sc.fileOwn td acc ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU64 (ab 0 + 384#64) .full valMem.rawVal ∗
     valMem.mem ∗ F) ⊢
    anyWpBlk onExit ext ab post bArmStr
      (coreArmStrArgs cnt sc.fAddr sPtr ({ fl0 with zeroPad := false } : FmtFlags).toMask
        fp v8 cntRem wNat pVal) := by
  subst hPrec
  let flEff : FmtFlags := { fl0 with zeroPad := false }
  cases valMem with
  | int v => exact False.elim hValid
  | f64 _ | f128 _ => exact False.elim hValid
  | nullStr =>
    refine Entails.trans (sepConj_mono (ptsTo_nullStr_va (ext.symAddr symNullStr)) (Entails.refl _)) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hNullVa => ?_
    let body := if pVal.msb then nullStrBytes else nullStrBytes.take pVal.toNat
    let rest := (if pVal.msb then [] else nullStrBytes.drop pVal.toNat) ++ [0#8]
    obtain ⟨hApp, hNoNul, hBodyLt, hStrnCond, hNulNoPrec⟩ :=
      strnlen_str_args pVal nullStrBytes [0#8] nullStrBytes_no_nul
        (Or.inl ⟨by rw [nullStrBytes_length]; omega, [], rfl⟩)
    have hFullVa : (ext.symAddr symNullStr).toNat + (body ++ rest).length ≤ 2 ^ 64 := by
      rw [hApp]; exact hNullVa
    have hFmtEq : fmtDirectiveBytes fl0 wNat (if pVal.msb then none else some pVal.toNat)
        len .s .nullStr = fmtPadAssemble flEff wNat body.length [] body := by
      rw [fmtDirectiveBytes_str_eq]
      cases hm : pVal.msb <;> simp only [body, hm, Bool.false_eq_true, ↓reduceIte] <;> rfl
    have hNoOvf' : cnt + (fmtPadAssemble flEff wNat body.length [] body).length < 2 ^ 31 := by
      rwa [← hFmtEq]
    dsimp only [FmtArgMem.rawVal, FmtArgMem.mem, FmtArgMem.toArg] at hLoop ⊢
    rw [show ptsTo (ext.symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) =
        ptsTo (ext.symAddr symNullStr) .discarded (body ++ rest) by rw [hApp]]
    dsimp only [bArmStr, coreArmStrArgs]
    prog_steps_block
    have hAfter : (ptsTo (ext.symAddr symNullStr) .discarded body ∗
        ptsTo (ext.symAddr symNullStr + BitVec.ofNat 64 body.length) .discarded rest ∗
        ptsToU64 (ab 0 + 384#64) .full 0#64 ∗ (emp ∗ F)) ⊢
        |==> (ptsToUninit (ab 0 + 384#64) 8 ∗ emp ∗ F) :=
      Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ext.symAddr symNullStr) .discarded body ∗
         ptsTo (ext.symAddr symNullStr + BitVec.ofNat 64 body.length) .discarded rest) ∗
        (ptsToU64 (ab 0 + 384#64) .full 0#64 ∗ (emp ∗ F)))
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_mono (coreArg_downgrade (ab 0) 0#64) (Entails.refl _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
    exact Entails.trans (by sep_perm : _ ⊢
      ptsTo (ext.symAddr symNullStr) .discarded (body ++ rest) ∗ sc.fileOwn td acc ∗
      ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU64 (ab 0 + 384#64) .full 0#64 ∗ (emp ∗ F))
      (core_arm_str_b163_ok (ext := ext) (F := emp ∗ F) hFwritex hPad hStrnlen (fun _ => rfl)
        hNoNul hFullVa hBodyLt hStrnCond hNulNoPrec hCntLt hCntRem hWLt hNoOvf' hAfter
        (fun v8' hV8' => by rw [← hFmtEq]; exact Entails.trans (by sep_perm) (hLoop v8' hV8')))
  | str ptr dq bs tail =>
    obtain ⟨hPtrNe, hNoNul, hVa, hCase⟩ := hValid
    let body := if pVal.msb then bs else bs.take pVal.toNat
    let rest := (if pVal.msb then [] else bs.drop pVal.toNat) ++ tail
    obtain ⟨hApp, hBodyNoNul, hBodyLt, hStrnCond, hNulNoPrec⟩ :=
      strnlen_str_args pVal bs tail hNoNul hCase
    have hFullVa : ptr.toNat + (body ++ rest).length ≤ 2 ^ 64 := by rw [hApp]; exact hVa
    have hFmtEq : fmtDirectiveBytes fl0 wNat (if pVal.msb then none else some pVal.toNat)
        len .s (.str bs) = fmtPadAssemble flEff wNat body.length [] body := by
      rw [fmtDirectiveBytes_str_eq]
      cases hm : pVal.msb <;> simp only [body, hm, Bool.false_eq_true, ↓reduceIte] <;> rfl
    have hNoOvf' : cnt + (fmtPadAssemble flEff wNat body.length [] body).length < 2 ^ 31 := by
      rwa [← hFmtEq]
    dsimp only [FmtArgMem.rawVal, FmtArgMem.mem, FmtArgMem.toArg] at hLoop ⊢
    rw [show ptsTo ptr dq (bs ++ tail) = ptsTo ptr dq (body ++ rest) by rw [hApp]]
    dsimp only [bArmStr, coreArmStrArgs]
    prog_steps_block
    rw [beq_false_of_ne hPtrNe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAfter : (ptsTo ptr dq body ∗ ptsTo (ptr + BitVec.ofNat 64 body.length) dq rest ∗
        ptsToU64 (ab 0 + 384#64) .full ptr ∗ F) ⊢
        |==> (ptsToUninit (ab 0 + 384#64) 8 ∗ ptsTo ptr dq (bs ++ tail) ∗ F) := by
      have hCoal : (ptsTo ptr dq body ∗ ptsTo (ptr + BitVec.ofNat 64 body.length) dq rest) ⊢
          ptsTo ptr dq (bs ++ tail) := by rw [← hApp]; exact AtomSep.ptsTo_coalesce_entails rfl
      exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 384#64) .full ptr ∗
          ((ptsTo ptr dq body ∗ ptsTo (ptr + BitVec.ofNat 64 body.length) dq rest) ∗ F))
        (Entails.trans (sepConj_mono (coreArg_downgrade (ab 0) ptr) (sepConj_mono hCoal (Entails.refl _)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    exact Entails.trans (by sep_perm : _ ⊢
        ptsTo (ext.symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗
        (ptsTo ptr dq (body ++ rest) ∗ sc.fileOwn td acc ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU64 (ab 0 + 384#64) .full ptr ∗ F))
      (Entails.trans (sepConj_elim_right _ _)
        (core_arm_str_b163_ok (ext := ext) hFwritex hPad hStrnlen (fun _ => rfl) hBodyNoNul hFullVa hBodyLt hStrnCond
          hNulNoPrec hCntLt hCntRem hWLt hNoOvf' hAfter
          (fun v8' hV8' => by rw [← hFmtEq]; exact Entails.trans (by sep_perm) (hLoop v8' hV8'))))

/-- Verified `%s` / `%.*s` arm from `bArmStr` (`b162`, `0x0a08`) through `strnlen` (`symStrnlen`)
    and `bEmitPrefixLStr` (`b185`) back to `bLoop` (`b1`). Covers NUL-terminated strings,
    non-NUL-terminated bounded `%.*s` buffers (`FmtArgMem.str`), and NULL pointers
    (`FmtArgMem.nullStr`), preserving `valMem.mem` intact and reclaiming `arg`. -/
theorem core_arm_str_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {prec : Option Nat} {len : FmtLength}
    {sPtr fp cntRem : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl0 : FmtFlags}
    {pVal : BitVec 32} {valMem : FmtArgMem} {F : SepProp}
    (hPrec : prec = if pVal.msb then none else some pVal.toNat)
    (hValid : FmtConvValValid .s prec valMem)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes fl0 wNat prec len .s valMem.toArg).length < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes fl0 wNat prec len .s valMem.toArg
      (sc.fileOwn true (acc ++ out) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ valMem.mem ∗ F) ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length fp v8')) :
    (ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗ sc.fileOwn td acc ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU64 (ab 0 + 384#64) .full valMem.rawVal ∗
     valMem.mem ∗ F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bArmStr
      (coreArmStrArgs cnt sc.fAddr sPtr ({ fl0 with zeroPad := false } : FmtFlags).toMask
        fp v8 cntRem wNat pVal) :=
  core_arm_str_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    (printfCoreEnvCtx_calls_strnlen symAddr sc vc)
    hPrec hValid hCntLt hCntRem hWLt hNoOvf hLoop

end

end VerifiedLibraries.Musl.Snprintf.Zig
