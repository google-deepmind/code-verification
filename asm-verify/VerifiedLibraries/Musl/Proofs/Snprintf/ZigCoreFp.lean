/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCorePass1
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreParse
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreInt
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreHexOct
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreCharStr
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFp
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas
import VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-!
# End-to-End Mixed Integer + Floating-Point Pass-2 Proof for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreFp`)

ProofLib V5 (`MidProg`, `CoreFpWpBlk`) end-to-end Pass-2 (`f ≠ 0`) verification of stock Zig 0.17.1
/ musl 1.2.5 `printf_core` (`zigPrintfCoreAtom`) over general mixed integer, string, pointer,
character, literal/`%%`, and decimal floating-point (`%e`/`%E`/`%f`/`%F`/`%g`/`%G` with `double`
and `long double`, all 5 flags `-`/`+`/` `/`#`/`0`, fixed & `*` width, fixed & `.*` precision)
format strings on FP-capable AAPCS64 `va_list` ownership (`VaFpCfg` / `VaFpOwn`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.F128
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. FP `va_list` Cursor Advancement, `VaFpSlotsMatch`, & Public `AbiSpec` -/

public section

/-- Next GPR slot index after consuming one `FmtArgMem` entry. -/
@[expose] def vaFpNextGrIdx (gprLen grIdx : Nat) : FmtArgMem → Nat
  | .int _ | .str _ _ _ _ | .nullStr => vaFpNextIntGrIdx gprLen grIdx
  | .f64 _ | .f128 _ => grIdx

/-- Next FP/SIMD VR slot index after consuming one `FmtArgMem` entry. -/
@[expose] def vaFpNextVrIdx (vrLen vrIdx : Nat) : FmtArgMem → Nat
  | .int _ | .str _ _ _ _ | .nullStr => vrIdx
  | .f64 _ => vaFpNextDblVrIdx vrLen vrIdx
  | .f128 _ => vaFpNextLdblVrIdx vrLen vrIdx

/-- Next 8-byte stack slot index after consuming one `FmtArgMem` entry. -/
@[expose] def vaFpNextStkIdx (gprLen vrLen grIdx vrIdx stkIdx : Nat) : FmtArgMem → Nat
  | .int _ | .str _ _ _ _ | .nullStr => vaFpNextIntStkIdx gprLen grIdx stkIdx
  | .f64 _ => vaFpNextDblStkIdx vrLen vrIdx stkIdx
  | .f128 _ => vaFpNextLdblStkIdx vrLen vrIdx stkIdx

/-- Advance `(grIdx, vrIdx, stkIdx)` across one `FmtArgMem` entry in AAPCS64 `va_list` order. -/
@[expose] def vaFpAdvance (gprLen vrLen grIdx vrIdx stkIdx : Nat) (m : FmtArgMem) :
    Nat × Nat × Nat :=
  (vaFpNextGrIdx gprLen grIdx m, vaFpNextVrIdx vrLen vrIdx m,
   vaFpNextStkIdx gprLen vrLen grIdx vrIdx stkIdx m)

/-- Final `(grIdx, vrIdx, stkIdx)` cursor after consuming `mems` from `vc` starting at
    `(grIdx, vrIdx, stkIdx)`. -/
@[expose] def vaFpFinalIdx (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat) :
    List FmtArgMem → Nat × Nat × Nat
  | [] => (grIdx, vrIdx, stkIdx)
  | m :: ms =>
    let (gr', vr', stk') := vaFpAdvance vc.gprSlots.length vc.vrSlots.length grIdx vrIdx stkIdx m
    vaFpFinalIdx vc gr' vr' stk' ms

/-- Recursive FP-capable `va_list` slot alignment: every entry of `mems` matches the
    corresponding GPR/VR/stack slot of `vc` starting at `(grIdx, vrIdx, stkIdx)`. -/
@[expose] def VaFpSlotsMatch (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat) :
    List FmtArgMem → Prop
  | [] => True
  | m :: ms =>
    match m with
    | .int _ | .str _ _ _ _ | .nullStr =>
      ∃ h : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx,
        vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx h = m.rawVal ∧
        VaFpSlotsMatch vc
          (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
          (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ms
    | .f64 d =>
      ∃ h : VaFpHasDbl vc.vrSlots vc.stackSlots vrIdx stkIdx,
        vaFpDblVal vc.vrSlots vc.stackSlots vrIdx stkIdx h = d ∧
        VaFpSlotsMatch vc
          grIdx (vaFpNextDblVrIdx vc.vrSlots.length vrIdx)
          (vaFpNextDblStkIdx vc.vrSlots.length vrIdx stkIdx) ms
    | .f128 q =>
      ∃ h : VaFpHasLdbl vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx,
        vaFpLdblVal vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx h = q ∧
        VaFpSlotsMatch vc
          grIdx (vaFpNextLdblVrIdx vc.vrSlots.length vrIdx)
          (vaFpNextLdblStkIdx vc.vrSlots.length vrIdx stkIdx) ms

@[simp] theorem vaFpFinalIdx_nil (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat) :
    vaFpFinalIdx vc grIdx vrIdx stkIdx [] = (grIdx, vrIdx, stkIdx) := rfl

theorem vaFpFinalIdx_cons (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (m : FmtArgMem) (ms : List FmtArgMem) :
    vaFpFinalIdx vc grIdx vrIdx stkIdx (m :: ms) =
      let (gr', vr', stk') := vaFpAdvance vc.gprSlots.length vc.vrSlots.length grIdx vrIdx stkIdx m
      vaFpFinalIdx vc gr' vr' stk' ms := rfl

theorem vaFpFinalIdx_append (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (xs ys : List FmtArgMem) :
    vaFpFinalIdx vc grIdx vrIdx stkIdx (xs ++ ys) =
      let (gr', vr', stk') := vaFpFinalIdx vc grIdx vrIdx stkIdx xs
      vaFpFinalIdx vc gr' vr' stk' ys := by
  induction xs generalizing grIdx vrIdx stkIdx with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append, vaFpFinalIdx]
    exact ih _ _ _

@[simp] theorem vaFpSlotsMatch_nil (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx [] = True := rfl

theorem vaFpSlotsMatch_cons_int (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (v : BitVec 64) (ms : List FmtArgMem) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx (.int v :: ms) ↔
      ∃ h : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx,
        vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx h = v ∧
        VaFpSlotsMatch vc
          (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
          (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ms := Iff.rfl

theorem vaFpSlotsMatch_cons_str (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (ptr : BitVec 64) (dq : Dfrac) (bs tail : List (BitVec 8)) (ms : List FmtArgMem) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx (.str ptr dq bs tail :: ms) ↔
      ∃ h : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx,
        vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx h = ptr ∧
        VaFpSlotsMatch vc
          (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
          (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ms := Iff.rfl

theorem vaFpSlotsMatch_cons_nullStr (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (ms : List FmtArgMem) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx (.nullStr :: ms) ↔
      ∃ h : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx,
        vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx h = 0#64 ∧
        VaFpSlotsMatch vc
          (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
          (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ms := Iff.rfl

theorem vaFpSlotsMatch_cons_f64 (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (d : BitVec 64) (ms : List FmtArgMem) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx (.f64 d :: ms) ↔
      ∃ h : VaFpHasDbl vc.vrSlots vc.stackSlots vrIdx stkIdx,
        vaFpDblVal vc.vrSlots vc.stackSlots vrIdx stkIdx h = d ∧
        VaFpSlotsMatch vc
          grIdx (vaFpNextDblVrIdx vc.vrSlots.length vrIdx)
          (vaFpNextDblStkIdx vc.vrSlots.length vrIdx stkIdx) ms := Iff.rfl

theorem vaFpSlotsMatch_cons_f128 (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (q : BitVec 128) (ms : List FmtArgMem) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx (.f128 q :: ms) ↔
      ∃ h : VaFpHasLdbl vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx,
        vaFpLdblVal vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx h = q ∧
        VaFpSlotsMatch vc
          grIdx (vaFpNextLdblVrIdx vc.vrSlots.length vrIdx)
          (vaFpNextLdblStkIdx vc.vrSlots.length vrIdx stkIdx) ms := Iff.rfl

theorem vaFpSlotsMatch_append (vc : VaFpCfg) (grIdx vrIdx stkIdx : Nat)
    (xs ys : List FmtArgMem) :
    VaFpSlotsMatch vc grIdx vrIdx stkIdx (xs ++ ys) ↔
      VaFpSlotsMatch vc grIdx vrIdx stkIdx xs ∧
      let fin := vaFpFinalIdx vc grIdx vrIdx stkIdx xs
      VaFpSlotsMatch vc fin.1 fin.2.1 fin.2.2 ys := by
  induction xs generalizing grIdx vrIdx stkIdx with
  | nil => simp [VaFpSlotsMatch, vaFpFinalIdx]
  | cons m ms ih =>
    cases m with
    | int v =>
      simp only [List.cons_append, VaFpSlotsMatch, vaFpFinalIdx, vaFpAdvance,
        vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx, FmtArgMem.rawVal]
      constructor
      · rintro ⟨h, hv, hRest⟩
        obtain ⟨h1, h2⟩ := (ih _ _ _).1 hRest
        exact ⟨⟨h, hv, h1⟩, h2⟩
      · rintro ⟨⟨h, hv, h1⟩, h2⟩
        exact ⟨h, hv, (ih _ _ _).2 ⟨h1, h2⟩⟩
    | str ptr dq bs tail =>
      simp only [List.cons_append, VaFpSlotsMatch, vaFpFinalIdx, vaFpAdvance,
        vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx, FmtArgMem.rawVal]
      constructor
      · rintro ⟨h, hv, hRest⟩
        obtain ⟨h1, h2⟩ := (ih _ _ _).1 hRest
        exact ⟨⟨h, hv, h1⟩, h2⟩
      · rintro ⟨⟨h, hv, h1⟩, h2⟩
        exact ⟨h, hv, (ih _ _ _).2 ⟨h1, h2⟩⟩
    | nullStr =>
      simp only [List.cons_append, VaFpSlotsMatch, vaFpFinalIdx, vaFpAdvance,
        vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx, FmtArgMem.rawVal]
      constructor
      · rintro ⟨h, hv, hRest⟩
        obtain ⟨h1, h2⟩ := (ih _ _ _).1 hRest
        exact ⟨⟨h, hv, h1⟩, h2⟩
      · rintro ⟨⟨h, hv, h1⟩, h2⟩
        exact ⟨h, hv, (ih _ _ _).2 ⟨h1, h2⟩⟩
    | f64 d =>
      simp only [List.cons_append, VaFpSlotsMatch, vaFpFinalIdx, vaFpAdvance,
        vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx]
      constructor
      · rintro ⟨h, hv, hRest⟩
        obtain ⟨h1, h2⟩ := (ih _ _ _).1 hRest
        exact ⟨⟨h, hv, h1⟩, h2⟩
      · rintro ⟨⟨h, hv, h1⟩, h2⟩
        exact ⟨h, hv, (ih _ _ _).2 ⟨h1, h2⟩⟩
    | f128 q =>
      simp only [List.cons_append, VaFpSlotsMatch, vaFpFinalIdx, vaFpAdvance,
        vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx]
      constructor
      · rintro ⟨h, hv, hRest⟩
        obtain ⟨h1, h2⟩ := (ih _ _ _).1 hRest
        exact ⟨⟨h, hv, h1⟩, h2⟩
      · rintro ⟨⟨h, hv, h1⟩, h2⟩
        exact ⟨h, hv, (ih _ _ _).2 ⟨h1, h2⟩⟩

/-- AAPCS64 Pass-2 (`f ≠ 0`) mixed integer + string + decimal-float formatting contract for
    `printf_core(f, fmt, ap, nl_arg, nl_type)` on FP-capable `VaFpCfg` / `VaFpOwn`. -/
@[expose] def zigPrintfCorePass2FpSpec (sc : SnStreamCfg) (vc : VaFpCfg)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) : AbiSpec where
  stackNeed := zigPrintfCoreStackNeed
  pre := fun rb =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb.x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ rb.x1 = fmtAddr ∧ rb.x2 = vc.apAddr ∧
      rb.x3 = nlArgAddr ∧ rb.x4 = nlTypeAddr ∧
      FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
      fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
    vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    let fin := vaFpFinalIdx vc grIdx0 vrIdx0 stkIdx0 mems
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true (acc ++ out) ∗
    vc.own fin.1 fin.2.1 fin.2.2 ∗ fmtArgsMem mems

#derive_abi_frames zigPrintfCorePass2FpSpec

end

/-! ## 2. Pure Float, Arg-Type, & Spatial Helpers -/

private theorem fmtFpDecBytes_neg_prec (y : BitVec 128) (w p fl t : BitVec 32)
    (hNeg : p.toInt < 0) :
    FmtFp.fmtFpDecBytes y w p fl t = FmtFp.fmtFpDecBytes y w 0xffffffff#32 fl t := by
  unfold FmtFp.fmtFpDecBytes
  have hNeg1 : (0xffffffff#32 : BitVec 32).toInt < 0 := by decide
  simp only [hNeg, hNeg1, decide_true, ↓reduceIte, Bool.true_or]

private theorem fmtDirectiveBytes_float_eq (flEff : FmtFlags) (wNat : Nat) (prec : Option Nat)
    (len : FmtLength) (conv : FmtConv) (valMem : FmtArgMem) (pVal : BitVec 32)
    (hFloat : conv.isDecFloat = true)
    (hPrec : (prec = none → pVal.msb = true) ∧
      (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31)) :
    fmtDirectiveBytes flEff wNat prec len conv valMem.toArg =
      FmtFp.fmtFpDecBytes valMem.toArg.asF128 (BitVec.ofNat 32 wNat) pVal
        (fmtNormFlags flEff).toMask (conv.toByte.zeroExtend 32) := by
  cases prec with
  | none =>
    have hMatch :
        fmtDirectiveBytes flEff wNat none len conv valMem.toArg =
          FmtFp.fmtFpDecBytes valMem.toArg.asF128 (BitVec.ofNat 32 wNat) 0xffffffff#32
            (fmtNormFlags flEff).toMask (conv.toByte.zeroExtend 32) := by
      cases conv <;>
        first | exact absurd hFloat (by decide) | (unfold fmtDirectiveBytes fmtNormFlags; dsimp only [])
    rw [hMatch]
    have hMsb : pVal.msb = true := hPrec.1 rfl
    have hNeg : pVal.toInt < 0 := by
      rw [BitVec.msb_eq_toInt] at hMsb; exact of_decide_eq_true hMsb
    exact (fmtFpDecBytes_neg_prec _ _ _ _ _ hNeg).symm
  | some pNat =>
    have hMatch :
        fmtDirectiveBytes flEff wNat (some pNat) len conv valMem.toArg =
          FmtFp.fmtFpDecBytes valMem.toArg.asF128 (BitVec.ofNat 32 wNat) (BitVec.ofNat 32 pNat)
            (fmtNormFlags flEff).toMask (conv.toByte.zeroExtend 32) := by
      cases conv <;>
        first | exact absurd hFloat (by decide) | (unfold fmtDirectiveBytes fmtNormFlags; dsimp only [])
    rw [hMatch, (hPrec.2 pNat rfl).1]

private theorem fmtNormFlags_noZero_mask (flEff : FmtFlags) :
    ((fmtNormFlags flEff).toMask &&& 0xfffeffff#32) = { flEff with zeroPad := false }.toMask := by
  cases flEff with
  | mk l a z p s => cases l <;> cases a <;> cases z <;> cases p <;> cases s <;> decide

private theorem coreParseArmTarget_float_eq (conv : FmtConv) (cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (cntRem : BitVec 64) (flEff : FmtFlags) (xp : Bool) (wNat : Nat)
    (pVal : BitVec 32) (hFloat : conv.isDecFloat = true) (hWLt : wNat < 2 ^ 31) :
    coreParseArmTarget conv cnt fAddr sPtr fp v8 cntRem flEff xp wNat pVal =
      (bFloatEntry,
       coreFloatEntryArgs cnt fAddr sPtr (fmtNormFlags flEff).toMask fp v8 xp
         (conv.toByte.zeroExtend 32) (BitVec.ofNat 32 wNat) pVal) := by
  have hW : (BitVec.ofNat 32 wNat).zeroExtend 64 = BitVec.ofNat 64 wNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hT : (conv.toByte.zeroExtend 32).zeroExtend 64 = conv.toByte.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have hLt := conv.toByte.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hFl := fmtNormFlags_noZero_mask flEff
  cases conv <;>
    first
    | exact absurd hFloat (by decide)
    | (simp only [coreParseArmTarget, coreFloatEntryArgs, bFloatEntry, hFl, hW, hT])

private theorem zigConvArgType_float_dbl (len : FmtLength) (conv : FmtConv)
    (hFloat : conv.isDecFloat = true) (hLen : len = .none ∨ len = .l) :
    zigConvArgType len conv = 25#8 := by
  rcases hLen with rfl | rfl <;>
    cases conv <;> first | exact absurd hFloat (by decide) | decide

private theorem zigConvArgType_float_ldbl (conv : FmtConv) (hFloat : conv.isDecFloat = true) :
    zigConvArgType .L conv = 26#8 := by
  cases conv <;> first | exact absurd hFloat (by decide) | decide

private theorem fmtArgsMem_focus (mems : List FmtArgMem) (m : FmtArgMem) (hm : m ∈ mems) :
    fmtArgsMem mems ⊢ m.mem ∗ (m.mem -∗ fmtArgsMem mems) := by
  induction mems with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.1 hm with rfl | hIn
    · unfold fmtArgsMem
      exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
    · unfold fmtArgsMem
      refine Entails.trans (sepConj_mono (Entails.refl _) (ih hIn)) ?_
      refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) ?_)
      exact sepImp_intro (by
        rw [sepConj_assoc]; exact sepConj_mono (Entails.refl _) (sepImp_mp _ _))

private theorem printfCoreFpRodataMem_to_base (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢ printfCoreRodataMem symAddr := by
  unfold printfCoreFpRodataMem
  refine pure_sepConj_elim_left fun _ => ?_
  exact Entails.trans (by sep_perm : _ ⊢ printfCoreRodataMem symAddr ∗ _) (sepConj_elim_left _ _)

private theorem printfCoreFpRodataMem_dup_base (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢
      printfCoreFpRodataMem symAddr ∗ printfCoreRodataMem symAddr := by
  refine Entails.trans (Entails.of_eq (pers_dup (printfCoreFpRodataMem symAddr))) ?_
  exact sepConj_mono (Entails.refl _) (printfCoreFpRodataMem_to_base symAddr)

private theorem printfCoreFpRodataMem_states (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢
      printfCoreFpRodataMem symAddr ∗ ptsTo (symAddr symStates) .discarded zigStatesAtom.bytes := by
  refine Entails.trans (printfCoreFpRodataMem_dup_base symAddr) (sepConj_mono (Entails.refl _) ?_)
  unfold printfCoreRodataMem
  exact Entails.trans (by sep_perm : _ ⊢ ptsTo (symAddr symStates) .discarded zigStatesAtom.bytes ∗ _)
    (sepConj_elim_left _ _)

private theorem close_slice_wand {A B P Q : SepProp}
    (h : (B ∗ P) ⊢ Q) : (A ∗ (A -∗ B) ∗ P) ⊢ Q := by
  refine Entails.trans (by sep_perm : (A ∗ (A -∗ B) ∗ P) ⊢ ((A -∗ B) ∗ A) ∗ P) ?_
  exact Entails.trans (sepConj_mono (sepImp_mp A B) (Entails.refl P)) h

private theorem coreInitV8_truncate64 :
    coreInitV8.truncate 64 = 0x41b0000000000000#64 := by
  decide

/-! ## 3. `CoreFpLoopState`, Entry, Exit, Zero-Length `__fwritex`, & `v8`-Preserving Literal Step -/

/-- Loop invariant spatial state at `bLoop` (`b1`) for FP-capable Pass 2. -/
private def CoreFpLoopState (symAddr : SymId → BitVec 64) (sc : SnStreamCfg) (vc : VaFpCfg)
    (ab : AllocaId → BitVec 64) (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (allFmtZ : List (BitVec 8)) (acc : List (BitVec 8)) (grIdx vrIdx stkIdx : Nat)
    (allMems : List FmtArgMem) : SepProp :=
  printfCoreFpRodataMem symAddr ∗
  CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
  ptsTo fmtAddr fmtDq allFmtZ ∗
  sc.fileOwn true acc ∗
  vc.own grIdx vrIdx stkIdx ∗
  fmtArgsMem allMems

private theorem core_fp_entry_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac}
    {allFmtZ acc : List (BitVec 8)} {grIdx vrIdx stkIdx : Nat} {allMems : List FmtArgMem}
    {F : SepProp}
    (hLoop :
      (CoreFpLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc
        grIdx vrIdx stkIdx allMems ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs 0 sc.fAddr fmtAddr 0 (ab 0 + 7856#64) coreInitV8)) :
    (allocaRes zigPrintfCore_l2.allocas ab ∗ printfCoreFpRodataMem symAddr ∗
     ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
     vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bEntry
      [Val.int .w64 sc.fAddr, Val.int .w64 fmtAddr, Val.int .w64 vc.apAddr,
       Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr] := by
  refine Entails.trans (by sep_perm : _ ⊢
      printfCoreFpRodataMem symAddr ∗
      (allocaRes zigPrintfCore_l2.allocas ab ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
       sc.fileOwn true acc ∗ vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine Entails.trans (sepConj_mono (printfCoreFpRodataMem_dup_base symAddr) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      printfCoreRodataMem symAddr ∗ allocaRes zigPrintfCore_l2.allocas ab ∗
      (printfCoreFpRodataMem symAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
       sc.fileOwn true acc ∗ vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_entry_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc) ?_
  unfold CoreFpLoopState at hLoop
  have hSym : (printfCoreFpEnvCtx symAddr sc vc).symAddr = symAddr := rfl
  rw [hSym]
  refine Entails.trans (by sep_perm : _ ⊢
      printfCoreRodataMem symAddr ∗
      ((printfCoreFpRodataMem symAddr ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
        ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
        vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems) ∗ F)) ?_
  exact Entails.trans (sepConj_elim_right _ _) hLoop

private theorem core_fp_exit_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {callerPost : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt l off grIdx vrIdx stkIdx : Nat} {allFmtZ acc : List (BitVec 8)}
    {allMems : List FmtArgMem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hNoOvf : cnt + l < 2 ^ 31)
    (hOff : off < allFmtZ.length)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hNul : allFmtZ[off]'hOff = 0#8)
    (hPost :
      (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
       vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F) ⊢
      callerPost [Val.int .w64 (BitVec.ofNat 64 (cnt + l))]) :
    (CoreFpLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc
      grIdx vrIdx stkIdx allMems ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab
      (fun rets => |==> (allocaRes zigPrintfCore_l2.allocas ab ∗ callerPost rets))
      bLoop (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) l fp v8) := by
  unfold CoreFpLoopState
  refine Entails.trans (by sep_perm : _ ⊢
      CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true acc ∗
       vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_exit_at_nul_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
    hNoOvf hOff hFmtLen hNul ?_
  simp only [hFNe, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
      CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
      (printfCoreFpRodataMem symAddr ∗
       (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
        vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F))) ?_
  refine Entails.trans (sepConj_mono (coreFrame_reclaim ab vc.apAddr nlArgAddr nlTypeAddr)
    (Entails.trans (sepConj_elim_right _ _) hPost)) ?_
  exact bupd_frame_r _ _

/-- `b11 → b12 → __fwritex(src, 0, f) → b14 → bParseEntry (b15)` on `CoreFpWpBlk`, preserving
    `v8'.truncate 64 = v8.truncate 64`. -/
private theorem core_fp_b11_zero_fwritex_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fp cntRem aPtr : BitVec 64} {v8 : BitVec 128}
    {cnt : Nat} {acc : List (BitVec 8)} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hB15 : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true acc ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bParseEntry
        (coreB15Args cnt sc.fAddr sPtr fp v8' cntRem aPtr)) :
    (sc.fileOwn true acc ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 11
      (coreB11Args cnt sc.fAddr sPtr fp v8 cntRem 0 aPtr) := by
  dsimp only [coreB11Args]
  prog_steps_block
  simp only [beq_iff_eq, hFNe, ↓reduceIte]
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true acc) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗ (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true acc) ∗ F) ?_
  prog_steps_block
  rw [show (BitVec.zeroExtend W.w64.bits ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) = false from rfl,
    ite_eq_right_iff.2 (fun h => by cases h)]
  refine close_slice_wand ?_
  -- `b13`: call `__fwritex(aPtr, 0, sc.fAddr)`
  have hZeroLen : ptsTo aPtr .discarded [] = emp := ptsTo_nil aPtr .discarded
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (sc.fileOwn true acc ∗ F)) ?_
  rw [← hZeroLen]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo aPtr .discarded [] ∗ sc.fileOwn true acc) ∗ F) ?_
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc aPtr .discarded true acc [])
  · exact ⟨rfl, by decide, rfl, by decide, by simp; exact Nat.le_of_lt aPtr.isLt⟩
  · intro rets
    rcases rets with _ | ⟨r0, _ | _⟩
    · dsimp only [coreFwritexV4Spec]; exact pure_sepConj_elim_left False.elim
    · cases r0 with
      | int w r0 =>
        cases w with
        | w64 =>
          dsimp only [coreFwritexV4Spec]
          simp only [List.append_nil]
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun _ => ?_
          rw [hZeroLen]
          refine Entails.trans (by sep_perm : _ ⊢ (emp ∗ emp) ∗ (sc.fileOwn true acc ∗ F)) ?_
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine wpOps_isaRaw_preserveLow64 rfl fun v8' hV8' => ?_
          prog_steps_block
          prog_steps_block
          exact hB15 v8' hV8'
        | _ => dsimp only [coreFwritexV4Spec]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [coreFwritexV4Spec]; exact pure_sepConj_elim_left False.elim
    · cases r0 with
      | int w _ => cases w <;> (dsimp only [coreFwritexV4Spec]; exact pure_sepConj_elim_left False.elim)
      | _ => dsimp only [coreFwritexV4Spec]; exact pure_sepConj_elim_left False.elim

/-! ## 4. Inline `*` Width (`b26 → b52`) & `.*` Precision (`b52 → b77`) on `VaFpOwn` -/

/-- `gr_offs` arithmetic helper for inline GPR `va_arg` (`1 ≤ d ≤ 8`). -/
private theorem vaFp_grOffs_gpr_props {d : Nat} (hLo : 1 ≤ d) (hHi : d ≤ 8) :
    let grOffs : BitVec 32 := -BitVec.ofNat 32 (8 * d)
    ((BitVec.signExtend 64 grOffs &&& 0x80000000#64) == 0#64) = false ∧
    (evalOvfPred OvfPred.addU W.w32 (BitVec.truncate 32 (BitVec.signExtend 64 grOffs)) 8#32 &&
      BitVec.truncate 32 (BitVec.signExtend 64 grOffs) + 8#32 != 0#32) = false ∧
    BitVec.truncate 32 (BitVec.signExtend 64 grOffs) = grOffs := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem vaFp_grSlot_addr_eq (grTop : BitVec 64) (gprLen grIdx : Nat)
    (hGpr : grIdx < gprLen) (hLen : gprLen ≤ 8) :
    grTop + BitVec.signExtend 64 (-BitVec.ofNat 32 (8 * (gprLen - grIdx))) =
      grTop - BitVec.ofNat 64 (8 * gprLen) + BitVec.ofNat 64 (8 * grIdx) := by
  have hd : gprLen - grIdx ≤ 8 ∧ 1 ≤ gprLen - grIdx := ⟨by omega, by omega⟩
  have hSe : BitVec.signExtend 64 (-BitVec.ofNat 32 (8 * (gprLen - grIdx))) =
      -BitVec.ofNat 64 (8 * (gprLen - grIdx)) := by
    have hk : gprLen - grIdx ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
    revert hk; generalize gprLen - grIdx = k; intro hk
    rcases (by simpa using hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hSe]
  have hSub : BitVec.ofNat 64 (8 * gprLen) =
      BitVec.ofNat 64 (8 * (gprLen - grIdx)) + BitVec.ofNat 64 (8 * grIdx) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [hSub]; bv_omega

private theorem bv32_zext64_and_signbit (x : BitVec 32) :
    ((BitVec.zeroExtend 64 x &&& 0x80000000#64) != 0#64) = x.msb := by
  have hEq : (BitVec.zeroExtend 64 x &&& 0x80000000#64) =
      if x.msb then 0x80000000#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, show (31 : Nat) < 64 by decide,
        decide_true, Bool.true_and, show (0x80000000#64 : BitVec 64).getLsbD 31 = true by decide,
        Bool.and_true]
      have hMsb : x.getLsbD 31 = x.msb := by
        rw [BitVec.msb, BitVec.getMsbD]; simp
      rw [hMsb]
      cases x.msb <;> decide
    · have h0 : (0x80000000#64 : BitVec 64).getLsbD i = false := by
        revert i hi h31; decide
      simp only [BitVec.getLsbD_and, h0, Bool.and_false]
      cases x.msb <;> simp [h0]
  rw [hEq]; cases x.msb <;> decide

/-- Inline `*` width parser (`b26 → b52`) on `VaFpOwn`: pops one 32-bit `int` from GPR or stack,
    handles negative width (`LEFT_ADJ`, `w = |wi|`), and preserves `v8` identically. -/
private theorem core_fp_parse_star_width_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off grIdx vrIdx stkIdx : Nat} {fl : FmtFlags} {allFmtZ : List (BitVec 8)}
    {wv : BitVec 64} {nextB : BitVec 8} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (_hNotIntMin : wv.truncate 32 ≠ 0x80000000#32)
    (hHas : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx)
    (hVal : vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx hHas = wv)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff1 : off + 1 < allFmtZ.length)
    (hNextB : allFmtZ[off + 1]'hOff1 = nextB)
    (hNotPos : isAsciiDigit nextB →
      ∃ hOff2 : off + 2 < allFmtZ.length, allFmtZ[off + 2]'hOff2 ≠ 0x24#8)
    (hB52 :
      let wi := (wv.truncate 32).toInt
      let fl1 := if wi < 0 then { fl with leftAdj := true } else fl
      let wNat := if wi < 0 then wi.natAbs else wi.toNat
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗
       vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
         (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 52
        (coreB52Args (printfCoreFpEnvCtx symAddr sc vc) cnt sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + 1)) fp v8 cntRem aPtr fl1.toMask wNat)) :
    (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
     ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 26
      (coreB26Args (printfCoreFpEnvCtx symAddr sc vc) cnt sc.fAddr fp v8 cntRem aPtr
        fl.toMask (fmtAddr + BitVec.ofNat 64 off) 0x2a#8) := by
  -- Step `b26` (`curB = '*'` → `b27`) and read `allFmtZ[off + 1]`
  dsimp only [coreB26Args]
  prog_steps_block
  simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (0x2a#8 : BitVec 8)) != 42#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo fmtAddr fmtDq allFmtZ ∗
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own grIdx vrIdx stkIdx ∗ F)) ?_
  refine with_fmt_byte hOff1 hFmtLen hNextB ?_
  have hAdd1 : fmtAddr + BitVec.ofNat 64 off + 1#64 = fmtAddr + BitVec.ofNat 64 (off + 1) :=
    bv64_add_off_add fmtAddr off 1
  -- Common continuation at `0x2e0` (block 39)
  have hAtL10n :
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 39
        [Val.int .w64 coreMagic10,
         Val.int .w64 (BitVec.ofNat 64 cnt),
         Val.int .w64 sc.fAddr,
         Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + 1)),
         Val.int .w64 fp,
         Val.v128 v8,
         Val.int .w64 cntRem,
         Val.int .w64 4294967295#64,
         Val.int .w64 aPtr,
         Val.int .w64 (fl.toMask.zeroExtend 64),
         Val.int .w64 10#64,
         Val.int .w64 214748364#64,
         Val.int .w64 ((printfCoreFpEnvCtx symAddr sc vc).symAddr symStates),
         Val.int .w64 58#64] := by
    -- Expose `apAddr` (`+256`) and `l10n = 0` (`+268`) from `CoreFrameStatic`
    unfold CoreFrameStatic
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
        vc.own grIdx vrIdx stkIdx ∗
        (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
    -- Step `b39`: check `l10n = 0` → `b40`, `fAddr ≠ 0`, then split GPR vs stack `va_arg`
    prog_steps_block
    prog_steps_block
    simp only [beq_iff_eq, hFNe, ↓reduceIte]
    -- Common continuation at `0x32c` (block 46): loads `wv.truncate 32` from `slotAddr`, restores
    -- `vc.own`, clears `l10n`, negates if `wi < 0`, and enters `b52`
    have hAt46 :
        ∀ (slotAddr : BitVec 64) (R : SepProp),
          ((ptsToU32 slotAddr vc.dq (wv.truncate 32) ∗ R) ⊢
            vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
              (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx)) →
          (ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
           ptsToU32 slotAddr vc.dq (wv.truncate 32) ∗ R ∗
           (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
            ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 46
            [Val.int .w64 coreMagic10,
             Val.int .w64 (BitVec.ofNat 64 cnt),
             Val.int .w64 sc.fAddr,
             Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + 1)),
             Val.int .w64 fp,
             Val.v128 v8,
             Val.int .w64 cntRem,
             Val.int .w64 4294967295#64,
             Val.int .w64 aPtr,
             Val.int .w64 (fl.toMask.zeroExtend 64),
             Val.int .w64 slotAddr,
             Val.int .w64 10#64,
             Val.int .w64 214748364#64,
             Val.int .w64 ((printfCoreFpEnvCtx symAddr sc vc).symAddr symStates),
             Val.int .w64 58#64] := by
      intro slotAddr R hRest
      prog_steps_block
      refine Entails.trans (by unfold CoreFrameStatic; sep_perm : _ ⊢
          (ptsToU32 slotAddr vc.dq (wv.truncate 32) ∗ R) ∗
          (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
      refine Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
          ptsTo fmtAddr fmtDq allFmtZ ∗
          vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
            (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ∗ F) ?_
      have hWiNeg : (wv.truncate 32).msb = true ↔ (wv.truncate 32).toInt < 0 := by
        rw [BitVec.msb_eq_toInt]; exact decide_eq_true_iff
      have hMsbBit := bv32_zext64_and_signbit (wv.truncate 32)
      by_cases hNeg : (wv.truncate 32).toInt < 0
      · have hMsbT : (wv.truncate 32).msb = true := hWiNeg.2 hNeg
        simp only [hMsbBit, hMsbT, ↓reduceIte]
        prog_steps_block
        have hFlOr : (fl.toMask ||| 0x2000#32) = ({ fl with leftAdj := true }.toMask) := by
          cases fl with
          | mk l a z p s => cases l <;> cases a <;> cases z <;> cases p <;> cases s <;> decide
        have hNegW : (BitVec.zeroExtend 64 (0#32 - wv.truncate 32)) =
            BitVec.ofNat 64 (wv.truncate 32).toInt.natAbs := by
          have hNeg32 : (0#32 - wv.truncate 32).toNat = (wv.truncate 32).toInt.natAbs := by
            have hCond := BitVec.toInt_eq_toNat_cond (wv.truncate 32)
            have hLt32 := (wv.truncate 32).isLt
            have hGe31 : (wv.truncate 32).toNat ≥ 2 ^ 31 := by
              have hM := hMsbT
              rw [BitVec.msb_eq_decide] at hM
              exact of_decide_eq_true hM
            have hSub : (0#32 - wv.truncate 32).toNat = 2 ^ 32 - (wv.truncate 32).toNat := by
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
              simpa [Nat.zero_mod, Nat.add_zero] using
                Nat.mod_eq_of_lt (show 2 ^ 32 - (wv.truncate 32).toNat < 2 ^ 32 by omega)
            rw [hSub, hCond]
            split <;> omega
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, hNeg32, BitVec.toNat_ofNat]
        have hB52' := hB52
        dsimp only [coreB52Args] at hB52'
        simp only [hNeg, ↓reduceIte] at hB52'
        rw [hFlOr, hNegW]
        exact hB52'
      · have hMsbF : (wv.truncate 32).msb = false := by
          cases hm : (wv.truncate 32).msb
          · rfl
          · exact absurd (hWiNeg.1 hm) hNeg
        simp only [hMsbBit, hMsbF, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hWPos : (wv.truncate 32).zeroExtend 64 =
            BitVec.ofNat 64 (wv.truncate 32).toInt.toNat := by
          have hCond := BitVec.toInt_eq_toNat_cond (wv.truncate 32)
          have hLt31 : 2 * (wv.truncate 32).toNat < 2 ^ 32 := by
            have hM := hMsbF
            rw [BitVec.msb_eq_decide] at hM
            have hNot : ¬ (wv.truncate 32).toNat ≥ 2 ^ 31 := by simpa using hM
            omega
          have hEq : (wv.truncate 32).toInt.toNat = (wv.truncate 32).toNat := by
            rw [hCond]; simp only [hLt31, ↓reduceIte, Int.toNat_natCast]
          rw [hEq]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hB52' := hB52
        dsimp only [coreB52Args] at hB52'
        simp only [hNeg, ↓reduceIte] at hB52'
        rw [hWPos]
        exact hB52'
    by_cases hGpr : grIdx < vc.gprSlots.length
    · have hWvEq : vc.gprSlots[grIdx] = wv := by
        simpa [vaFpIntVal, hGpr] using hVal
      refine Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _)
            (sepConj_mono
              (vaFpOwn_step_int32_gpr vc.apAddr vc.dq vc.grTop vc.vrTop vc.stackBase
                vc.gprSlots vc.vrSlots vc.stackSlots grIdx vrIdx stkIdx hGpr)
              (Entails.refl _)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜vc.gprSlots.length ≤ 8 ∧ 1 ≤ vc.gprSlots.length - grIdx ∧
            vc.gprSlots.length - grIdx ≤ 8⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hLen, hDLo, hDHi⟩ => ?_
      have ⟨hNegOff, hNoWrap, hTruncSe⟩ := vaFp_grOffs_gpr_props hDLo hDHi
      have hSlotEq := vaFp_grSlot_addr_eq vc.grTop vc.gprSlots.length grIdx hGpr hLen
      prog_steps_block
      simp only [hNegOff, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      simp only [hNoWrap, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hSlotEq, hTruncSe, hWvEq]
      have hEnc32 : ptsTo (vc.apAddr + 24#64) .full
          (Val.encodeLE MemW.w32 (Val.int W.w32 (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32))) =
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) := rfl
      rw [hEnc32]
      refine Entails.trans (by unfold VaFpCfg.own; sep_perm)
        (hAt46 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
          (ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
           ptsToU32 (vc.apAddr + 24#64) .full
             (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
           ((ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
             ptsToU32 (vc.apAddr + 24#64) .full
               (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
             ptsToU32 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
               vc.dq (wv.truncate 32)) -∗
            vc.own (grIdx + 1) vrIdx stkIdx)) ?_)
      rw [show vaFpNextIntGrIdx vc.gprSlots.length grIdx = grIdx + 1 by simp [vaFpNextIntGrIdx, hGpr],
        show vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx = stkIdx by simp [vaFpNextIntStkIdx, hGpr]]
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
            ptsToU32 (vc.apAddr + 24#64) .full
              (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
            ptsToU32 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
              vc.dq (wv.truncate 32)) -∗
           vc.own (grIdx + 1) vrIdx stkIdx) ∗
          (ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
           ptsToU32 (vc.apAddr + 24#64) .full
             (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
           ptsToU32 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
             vc.dq (wv.truncate 32))) ?_
      exact sepImp_mp _ _
    · have hStk : stkIdx < vc.stackSlots.length := hHas.resolve_left hGpr
      have hWvEq : vc.stackSlots[stkIdx] = wv := by
        simpa [vaFpIntVal, hGpr] using hVal
      refine Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _)
            (sepConj_mono
              (vaFpOwn_step_int32_stk vc.apAddr vc.dq vc.grTop vc.vrTop vc.stackBase
                vc.gprSlots vc.vrSlots vc.stackSlots grIdx vrIdx stkIdx hGpr hStk)
              (Entails.refl _)))) ?_
      prog_steps_block
      simp only [show (BitVec.signExtend 64 (0#32 : BitVec 32) &&& 0x80000000#64 == 0#64) = true by decide,
        ↓reduceIte]
      prog_steps_block
      rw [hWvEq]
      have hEnc64 : ptsTo vc.apAddr .full
          (Val.encodeLE MemW.w64 (Val.int W.w64 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64))) =
          ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) := rfl
      rw [hEnc64]
      refine Entails.trans (by unfold VaFpCfg.own; sep_perm)
        (hAt46 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx))
          (ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
           ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
           ((ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
             ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
             ptsToU32 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx)) vc.dq (wv.truncate 32)) -∗
            vc.own grIdx vrIdx (stkIdx + 1))) ?_)
      rw [show vaFpNextIntGrIdx vc.gprSlots.length grIdx = grIdx by simp [vaFpNextIntGrIdx, hGpr],
        show vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx = stkIdx + 1 by simp [vaFpNextIntStkIdx, hGpr]]
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
            ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
            ptsToU32 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx)) vc.dq (wv.truncate 32)) -∗
           vc.own grIdx vrIdx (stkIdx + 1)) ∗
          (ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
           ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
           ptsToU32 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx)) vc.dq (wv.truncate 32))) ?_
      exact sepImp_mp _ _
  -- Step `b27`: read `nextB` at `fmtAddr + off + 1` and branch on `isAsciiDigit nextB`
  rw [← hAdd1]
  prog_steps_block
  by_cases hDig : isAsciiDigit nextB
  · have hNotHi : (BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32)) = false := by
      have h := (isAsciiDigit_iff_sub_le9 nextB).1 hDig
      cases hEq : BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32) <;> simp_all
    simp only [hNotHi, Bool.false_eq_true, ↓reduceIte]
    refine close_fmt_byte ?_
    obtain ⟨hOff2, hNeDollar⟩ := hNotPos hDig
    refine with_fmt_byte hOff2 hFmtLen rfl ?_
    have hAdd2 : fmtAddr + BitVec.ofNat 64 off + 2#64 = fmtAddr + BitVec.ofNat 64 (off + 2) :=
      bv64_add_off_add fmtAddr off 2
    rw [← hAdd2]
    prog_steps_block
    have hNe36 : ((allFmtZ[off + 2]'hOff2).zeroExtend 32 != 36#32) = true := by
      rw [bne_iff_ne]; exact bv8_zext32_ne hNeDollar
    simp only [hNe36, ↓reduceIte]
    refine close_fmt_byte ?_
    rw [hAdd1]
    exact Entails.trans (by sep_perm) hAtL10n
  · have hHi : (BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32)) = true := by
      have h := mt (isAsciiDigit_iff_sub_le9 nextB).2 hDig
      cases hEq : BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32) <;> simp_all
    simp only [hHi, ↓reduceIte]
    refine close_fmt_byte ?_
    rw [hAdd1]
    exact Entails.trans (by sep_perm) hAtL10n

/-- Inline `.*` precision parser (`b52 → b77`) on `VaFpOwn`: pops one 32-bit `int` from GPR or
    stack, sets `xp = !(pv.truncate 32).msb`, `p = pv.truncate 32`, and preserves `v8`. -/
private theorem core_fp_parse_star_prec_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off w grIdx vrIdx stkIdx : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)}
    {pv : BitVec 64} {nextB : BitVec 8} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hHas : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx)
    (hVal : vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx hHas = pv)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff0 : off < allFmtZ.length)
    (hDot : allFmtZ[off]'hOff0 = 0x2e#8)
    (hOff1 : off + 1 < allFmtZ.length)
    (hStar : allFmtZ[off + 1]'hOff1 = 0x2a#8)
    (hOff2 : off + 2 < allFmtZ.length)
    (hNextB : allFmtZ[off + 2]'hOff2 = nextB)
    (hNotPos : isAsciiDigit nextB →
      ∃ hOff3 : off + 3 < allFmtZ.length, allFmtZ[off + 3]'hOff3 ≠ 0x24#8)
    (hB77 :
      let pVal := pv.truncate 32
      let xp := !pVal.msb
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗
       vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
         (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 77
        (coreB77Args (printfCoreFpEnvCtx symAddr sc vc) cnt sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + 2)) fp v8 cntRem aPtr fl xp w pVal)) :
    (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
     ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 52
      (coreB52Args (printfCoreFpEnvCtx symAddr sc vc) cnt sc.fAddr
        (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl w) := by
  dsimp only [coreB52Args]
  -- Read `'.'` at `off`
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo fmtAddr fmtDq allFmtZ ∗
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own grIdx vrIdx stkIdx ∗ F)) ?_
  refine with_fmt_byte hOff0 hFmtLen hDot ?_
  prog_steps_block
  rw [show (BitVec.zeroExtend 32 ([0x2e#8] : List (BitVec 8))[0] != 46#32) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine close_fmt_byte ?_
  -- Read `'*'` at `off + 1`
  refine with_fmt_byte hOff1 hFmtLen hStar ?_
  have hAdd1 : fmtAddr + BitVec.ofNat 64 off + 1#64 = fmtAddr + BitVec.ofNat 64 (off + 1) :=
    bv64_add_off_add fmtAddr off 1
  rw [← hAdd1]
  prog_steps_block
  rw [show (BitVec.zeroExtend 32 ([0x2a#8] : List (BitVec 8))[0] != 42#32) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine close_fmt_byte ?_
  -- Read `nextB` at `off + 2`
  refine with_fmt_byte hOff2 hFmtLen hNextB ?_
  have hAdd2 : fmtAddr + BitVec.ofNat 64 off + 2#64 = fmtAddr + BitVec.ofNat 64 (off + 2) :=
    bv64_add_off_add fmtAddr off 2
  have hAdd11 : fmtAddr + BitVec.ofNat 64 off + 1#64 + 1#64 = fmtAddr + BitVec.ofNat 64 (off + 2) := by
    rw [hAdd1]; exact bv64_add_off_add fmtAddr (off + 1) 1
  rw [← hAdd11]
  prog_steps_block
  -- Common continuation at `0x410` (block 63)
  have hAtPrecL10n :
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 63
        [Val.int .w64 coreMagic10,
         Val.int .w64 (BitVec.ofNat 64 cnt),
         Val.int .w64 sc.fAddr,
         Val.int .w64 fp,
         Val.v128 v8,
         Val.int .w64 cntRem,
         Val.int .w64 4294967295#64,
         Val.int .w64 aPtr,
         Val.int .w64 (fl.zeroExtend 64),
         Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + 2)),
         Val.int .w64 ((printfCoreFpEnvCtx symAddr sc vc).symAddr symStates),
         Val.int .w64 58#64,
         Val.int .w64 (BitVec.ofNat 64 w)] := by
    unfold CoreFrameStatic
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
        vc.own grIdx vrIdx stkIdx ∗
        (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
    prog_steps_block
    prog_steps_block
    simp only [beq_iff_eq, hFNe, ↓reduceIte]
    have hAt71 :
        ∀ (slotAddr : BitVec 64) (R : SepProp),
          ((ptsToU32 slotAddr vc.dq (pv.truncate 32) ∗ R) ⊢
            vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
              (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx)) →
          (ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
           ptsToU32 slotAddr vc.dq (pv.truncate 32) ∗ R ∗
           (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
            ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 71
            [Val.int .w64 coreMagic10,
             Val.int .w64 (BitVec.ofNat 64 cnt),
             Val.int .w64 sc.fAddr,
             Val.int .w64 fp,
             Val.v128 v8,
             Val.int .w64 cntRem,
             Val.int .w64 4294967295#64,
             Val.int .w64 aPtr,
             Val.int .w64 (fl.zeroExtend 64),
             Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + 2)),
             Val.int .w64 slotAddr,
             Val.int .w64 ((printfCoreFpEnvCtx symAddr sc vc).symAddr symStates),
             Val.int .w64 58#64,
             Val.int .w64 (BitVec.ofNat 64 w)] := by
      intro slotAddr R hRest
      prog_steps_block
      prog_steps_block
      prog_steps_block
      refine Entails.trans (by unfold CoreFrameStatic; sep_perm : _ ⊢
          (ptsToU32 slotAddr vc.dq (pv.truncate 32) ∗ R) ∗
          (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
      refine Entails.trans (sepConj_mono hRest (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
          ptsTo fmtAddr fmtDq allFmtZ ∗
          vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
            (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ∗ F) ?_
      have hXpEq : BitVec.zeroExtend 64 ((~~~pv.truncate 32) >>> 31) =
          if !(pv.truncate 32).msb then 1#64 else 0#64 := by
        let x := pv.truncate 32
        have h32 : (~~~x) >>> 31 = if !x.msb then 1#32 else 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h0 : i = 0
          · subst h0
            simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not, show (31 : Nat) < 32 by decide,
              decide_true, Bool.true_and]
            have hMsb : x.getLsbD 31 = x.msb := by rw [BitVec.msb, BitVec.getMsbD]; simp
            rw [hMsb]; cases x.msb <;> decide
          · have hGe : ¬ (31 + i < 32) := by omega
            simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not, hGe, decide_false, Bool.false_and]
            cases x.msb
            · have hZ : (1#32 : BitVec 32).getLsbD i = false := by revert i hi h0; decide
              simp [hZ]
            · simp
        change BitVec.zeroExtend 64 ((~~~x) >>> 31) = if !x.msb then 1#64 else 0#64
        rw [h32]; cases x.msb <;> decide
      have hB77' := hB77
      dsimp only [coreB77Args] at hB77'
      rw [hXpEq]
      exact hB77'
    by_cases hGpr : grIdx < vc.gprSlots.length
    · have hPvEq : vc.gprSlots[grIdx] = pv := by
        simpa [vaFpIntVal, hGpr] using hVal
      refine Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _)
            (sepConj_mono
              (vaFpOwn_step_int32_gpr vc.apAddr vc.dq vc.grTop vc.vrTop vc.stackBase
                vc.gprSlots vc.vrSlots vc.stackSlots grIdx vrIdx stkIdx hGpr)
              (Entails.refl _)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜vc.gprSlots.length ≤ 8 ∧ 1 ≤ vc.gprSlots.length - grIdx ∧
            vc.gprSlots.length - grIdx ≤ 8⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hLen, hDLo, hDHi⟩ => ?_
      have ⟨hNegOff, hNoWrap, hTruncSe⟩ := vaFp_grOffs_gpr_props hDLo hDHi
      have hSlotEq := vaFp_grSlot_addr_eq vc.grTop vc.gprSlots.length grIdx hGpr hLen
      prog_steps_block
      simp only [hNegOff, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      simp only [hNoWrap, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hSlotEq, hTruncSe, hPvEq]
      have hEnc32 : ptsTo (vc.apAddr + 24#64) .full
          (Val.encodeLE MemW.w32 (Val.int W.w32 (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32))) =
          ptsToU32 (vc.apAddr + 24#64) .full (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) := rfl
      rw [hEnc32]
      refine Entails.trans (by unfold VaFpCfg.own; sep_perm)
        (hAt71 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
          (ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
           ptsToU32 (vc.apAddr + 24#64) .full
             (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
           ((ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
             ptsToU32 (vc.apAddr + 24#64) .full
               (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
             ptsToU32 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
               vc.dq (pv.truncate 32)) -∗
            vc.own (grIdx + 1) vrIdx stkIdx)) ?_)
      rw [show vaFpNextIntGrIdx vc.gprSlots.length grIdx = grIdx + 1 by simp [vaFpNextIntGrIdx, hGpr],
        show vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx = stkIdx by simp [vaFpNextIntStkIdx, hGpr]]
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
            ptsToU32 (vc.apAddr + 24#64) .full
              (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
            ptsToU32 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
              vc.dq (pv.truncate 32)) -∗
           vc.own (grIdx + 1) vrIdx stkIdx) ∗
          (ptsToU64 (vc.apAddr + 8#64) .full vc.grTop ∗
           ptsToU32 (vc.apAddr + 24#64) .full
             (-BitVec.ofNat 32 (8 * (vc.gprSlots.length - grIdx)) + 8#32) ∗
           ptsToU32 (vc.grTop - BitVec.ofNat 64 (8 * vc.gprSlots.length) + BitVec.ofNat 64 (8 * grIdx))
             vc.dq (pv.truncate 32))) ?_
      exact sepImp_mp _ _
    · have hStk : stkIdx < vc.stackSlots.length := hHas.resolve_left hGpr
      have hPvEq : vc.stackSlots[stkIdx] = pv := by
        simpa [vaFpIntVal, hGpr] using hVal
      refine Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _)
            (sepConj_mono
              (vaFpOwn_step_int32_stk vc.apAddr vc.dq vc.grTop vc.vrTop vc.stackBase
                vc.gprSlots vc.vrSlots vc.stackSlots grIdx vrIdx stkIdx hGpr hStk)
              (Entails.refl _)))) ?_
      prog_steps_block
      simp only [show (BitVec.signExtend 64 (0#32 : BitVec 32) &&& 0x80000000#64 == 0#64) = true by decide,
        ↓reduceIte]
      prog_steps_block
      rw [hPvEq]
      have hEnc64 : ptsTo vc.apAddr .full
          (Val.encodeLE MemW.w64 (Val.int W.w64 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64))) =
          ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) := rfl
      rw [hEnc64]
      refine Entails.trans (by unfold VaFpCfg.own; sep_perm)
        (hAt71 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx))
          (ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
           ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
           ((ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
             ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
             ptsToU32 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx)) vc.dq (pv.truncate 32)) -∗
            vc.own grIdx vrIdx (stkIdx + 1))) ?_)
      rw [show vaFpNextIntGrIdx vc.gprSlots.length grIdx = grIdx by simp [vaFpNextIntGrIdx, hGpr],
        show vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx = stkIdx + 1 by simp [vaFpNextIntStkIdx, hGpr]]
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
            ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
            ptsToU32 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx)) vc.dq (pv.truncate 32)) -∗
           vc.own grIdx vrIdx (stkIdx + 1)) ∗
          (ptsToU32 (vc.apAddr + 24#64) .full 0#32 ∗
           ptsToU64 vc.apAddr .full (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx) + 8#64) ∗
           ptsToU32 (vc.stackBase + BitVec.ofNat 64 (8 * stkIdx)) vc.dq (pv.truncate 32))) ?_
      exact sepImp_mp _ _
  by_cases hDig : isAsciiDigit nextB
  · have hNotHi : (BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32)) = false := by
      have h := (isAsciiDigit_iff_sub_le9 nextB).1 hDig
      cases hEq : BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32) <;> simp_all
    simp only [hNotHi, Bool.false_eq_true, ↓reduceIte]
    refine close_fmt_byte ?_
    obtain ⟨hOff3, hNeDollar⟩ := hNotPos hDig
    refine with_fmt_byte hOff3 hFmtLen rfl ?_
    have hAdd3 : fmtAddr + BitVec.ofNat 64 off + 3#64 = fmtAddr + BitVec.ofNat 64 (off + 3) :=
      bv64_add_off_add fmtAddr off 3
    rw [← hAdd3]
    prog_steps_block
    have hNe36 : ((allFmtZ[off + 3]'hOff3).zeroExtend 32 != 36#32) = true := by
      rw [bne_iff_ne]; exact bv8_zext32_ne hNeDollar
    simp only [hNe36, ↓reduceIte]
    refine close_fmt_byte ?_
    rw [hAdd2]
    exact Entails.trans (by sep_perm) hAtPrecL10n
  · have hHi : (BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32)) = true := by
      have h := mt (isAsciiDigit_iff_sub_le9 nextB).2 hDig
      cases hEq : BitVec.ult 9#32 (nextB.zeroExtend 32 - 0x30#32) <;> simp_all
    simp only [hHi, ↓reduceIte]
    refine close_fmt_byte ?_
    rw [hAdd2]
    exact Entails.trans (by sep_perm) hAtPrecL10n

/-! ## 5. `b88 → bPopArg (89) → bDispatch (90)` on `VaFpOwn` (Int, Double, Long Double) -/

/-- `b88 → bPopArg (89)` common entry (`fAddr ≠ 0`). -/
private theorem core_fp_b88_to_bPopArg_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fp cntRem aPtr : BitVec 64} {v8 : BitVec 128}
    {st : BitVec 8} {cnt ps w : Nat} {fl p : BitVec 32} {xp : Bool} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hPop :
      F ⊢ CoreFpWpBlk onExit symAddr sc vc ab post bPopArg
        [Val.int .w64 (st.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 cnt),
         Val.int .w64 sc.fAddr,
         Val.int .w64 sPtr,
         Val.int .w64 fp,
         Val.v128 v8,
         Val.int .w64 cntRem,
         Val.int .w64 aPtr,
         Val.int .w64 (fl.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 ps),
         Val.int .w64 (if xp then 1#64 else 0#64),
         Val.int .w64 (BitVec.ofNat 64 w),
         Val.int .w64 (p.zeroExtend 64)]) :
    F ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 88
      (coreB88Args st cnt sc.fAddr sPtr fp v8 cntRem aPtr fl ps xp w p) := by
  dsimp only [coreB88Args]
  prog_steps_block
  simp only [beq_iff_eq, hFNe, ↓reduceIte]
  exact hPop

/-- `b88 → bPopArg → bDispatch` for integer/pointer/string/char (`9 ≤ st ≤ 24`) on `VaFpOwn`,
    preserving `v8'.truncate 64 = v8.truncate 64`. -/
private theorem core_fp_pop_arg_int_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fp cntRem aPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {st : BitVec 8} {cnt ps w grIdx vrIdx stkIdx : Nat} {fl p : BitVec 32} {xp : Bool}
    {val : BitVec 64} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hLo : 9 ≤ st.toNat) (hHi : st.toNat ≤ 24)
    (hHas : VaFpHasInt vc.gprSlots vc.stackSlots grIdx stkIdx)
    (hVal : vaFpIntVal vc.gprSlots vc.stackSlots grIdx stkIdx hHas = val)
    (hDispatch : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToU64 (ab 0 + 384#64) .full (popArgNarrow (st.zeroExtend 32) val) ∗
       vc.own (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
         (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bDispatch
        (coreDispatchArgs cnt sc.fAddr sPtr fp v8' cntRem aPtr fl ps xp w p)) :
    (CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 88
      (coreB88Args st cnt sc.fAddr sPtr fp v8 cntRem aPtr fl ps xp w p) := by
  refine core_fp_b88_to_bPopArg_ok hFNe ?_
  unfold CoreFrameLoop CoreFrameStatic
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
      (ptsToUninit (ab 0 + 384#64) 8 ∗ vc.own grIdx vrIdx stkIdx) ∗
      (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
       CoreFrameDead ab nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ F)) ?_
  prog_steps_block
  let param : PopArgFpIntParam vc :=
    { argAddr := ab 0 + 384#64, grIdx := grIdx, vrIdx := vrIdx, stkIdx := stkIdx,
      st := st.zeroExtend 32, hHas := hHas }
  prog_ext_call! (printfCoreFpEnvCtx_calls_popArgInt symAddr sc vc param)
  · dsimp only [param]
    have hStToNat : (st.zeroExtend 32).toNat = st.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, bv32_trunc_zext64_bv8 st, rfl, by omega, by omega⟩
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [corePopArgFpIntV4Spec, param]
      rw [hVal]
      refine wpOps_isaRaw_preserveLow64 rfl fun v8' hV8' => ?_
      prog_steps_block
      have hXp : BitVec.zeroExtend 64 (BitVec.truncate 32 (if xp = true then 1#64 else 0#64)) =
          if xp = true then 1#64 else 0#64 := by
        cases xp <;> decide
      have hD := hDispatch v8' hV8'
      dsimp only [coreDispatchArgs] at hD
      rw [hXp]
      exact Entails.trans (by unfold CoreFrameStatic; sep_perm) hD
    · dsimp only [corePopArgFpIntV4Spec]; exact pure_sepConj_elim_left False.elim

/-- `b88 → bPopArg → bDispatch` for `double` (`st = 25`) on `VaFpOwn`, producing
    `CoreFrameFloatEntry ... (f64ToF128 d)` and preserving `v8'.truncate 64 = v8.truncate 64`. -/
private theorem core_fp_pop_arg_dbl_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fp cntRem aPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {cnt ps w grIdx vrIdx stkIdx : Nat} {fl p : BitVec 32} {xp : Bool}
    {d : BitVec 64} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hHas : VaFpHasDbl vc.vrSlots vc.stackSlots vrIdx stkIdx)
    (hVal : vaFpDblVal vc.vrSlots vc.stackSlots vrIdx stkIdx hHas = d)
    (hDispatch : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (CoreFrameFloatEntry ab vc.apAddr nlArgAddr nlTypeAddr (f64ToF128 d) ∗
       vc.own grIdx (vaFpNextDblVrIdx vc.vrSlots.length vrIdx)
         (vaFpNextDblStkIdx vc.vrSlots.length vrIdx stkIdx) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bDispatch
        (coreDispatchArgs cnt sc.fAddr sPtr fp v8' cntRem aPtr fl ps xp w p)) :
    (CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 88
      (coreB88Args 25#8 cnt sc.fAddr sPtr fp v8 cntRem aPtr fl ps xp w p) := by
  refine core_fp_b88_to_bPopArg_ok hFNe ?_
  refine Entails.trans (sepConj_mono (coreFrameLoop_split_float_arg ab vc.apAddr nlArgAddr nlTypeAddr)
      (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
      (ptsToUninit (ab 0 + 384#64) 16 ∗ vc.own grIdx vrIdx stkIdx) ∗
      (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
       FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
       FloatFrameActiveNoArg ab ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ F)) ?_
  prog_steps_block
  let param : PopArgDblParam vc :=
    { argAddr := ab 0 + 384#64, grIdx := grIdx, vrIdx := vrIdx, stkIdx := stkIdx, hHas := hHas }
  prog_ext_call! (printfCoreFpEnvCtx_calls_popArgDbl symAddr sc vc param)
  intro rets
  rcases rets with _ | ⟨_, _⟩
  · dsimp only [corePopArgDblV4Spec, param]
    rw [hVal]
    refine wpOps_isaRaw_preserveLow64 rfl fun v8' hV8' => ?_
    prog_steps_block
    have hXp : BitVec.zeroExtend 64 (BitVec.truncate 32 (if xp = true then 1#64 else 0#64)) =
        if xp = true then 1#64 else 0#64 := by
      cases xp <;> decide
    have hD := hDispatch v8' hV8'
    dsimp only [coreDispatchArgs] at hD
    rw [hXp]
    exact Entails.trans (by unfold CoreFrameFloatEntry; sep_perm) hD
  · dsimp only [corePopArgDblV4Spec]; exact pure_sepConj_elim_left False.elim

/-- `b88 → bPopArg → bDispatch` for `long double` (`st = 26`) on `VaFpOwn`, producing
    `CoreFrameFloatEntry ... q` and preserving `v8'.truncate 64 = v8.truncate 64`. -/
private theorem core_fp_pop_arg_ldbl_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fp cntRem aPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {cnt ps w grIdx vrIdx stkIdx : Nat} {fl p : BitVec 32} {xp : Bool}
    {q : BitVec 128} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hHas : VaFpHasLdbl vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx)
    (hVal : vaFpLdblVal vc.stackBase vc.vrSlots vc.stackSlots vrIdx stkIdx hHas = q)
    (hDispatch : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (CoreFrameFloatEntry ab vc.apAddr nlArgAddr nlTypeAddr q ∗
       vc.own grIdx (vaFpNextLdblVrIdx vc.vrSlots.length vrIdx)
         (vaFpNextLdblStkIdx vc.vrSlots.length vrIdx stkIdx) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bDispatch
        (coreDispatchArgs cnt sc.fAddr sPtr fp v8' cntRem aPtr fl ps xp w p)) :
    (CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own grIdx vrIdx stkIdx ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 88
      (coreB88Args 26#8 cnt sc.fAddr sPtr fp v8 cntRem aPtr fl ps xp w p) := by
  refine core_fp_b88_to_bPopArg_ok hFNe ?_
  refine Entails.trans (sepConj_mono (coreFrameLoop_split_float_arg ab vc.apAddr nlArgAddr nlTypeAddr)
      (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
      (ptsToUninit (ab 0 + 384#64) 16 ∗ vc.own grIdx vrIdx stkIdx) ∗
      (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
       FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
       FloatFrameActiveNoArg ab ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗ F)) ?_
  prog_steps_block
  let param : PopArgLdblParam vc :=
    { argAddr := ab 0 + 384#64, grIdx := grIdx, vrIdx := vrIdx, stkIdx := stkIdx, hHas := hHas }
  prog_ext_call! (printfCoreFpEnvCtx_calls_popArgLdbl symAddr sc vc param)
  intro rets
  rcases rets with _ | ⟨_, _⟩
  · dsimp only [corePopArgLdblV4Spec, param]
    rw [hVal]
    refine wpOps_isaRaw_preserveLow64 rfl fun v8' hV8' => ?_
    prog_steps_block
    have hXp : BitVec.zeroExtend 64 (BitVec.truncate 32 (if xp = true then 1#64 else 0#64)) =
        if xp = true then 1#64 else 0#64 := by
      cases xp <;> decide
    have hD := hDispatch v8' hV8'
    dsimp only [coreDispatchArgs] at hD
    rw [hXp]
    exact Entails.trans (by unfold CoreFrameFloatEntry; sep_perm) hD
  · dsimp only [corePopArgLdblV4Spec]; exact pure_sepConj_elim_left False.elim

/-! ## 6. Mixed Integer + String + Float Spec Step, Loop Induction, & Top-Level `AbiCallOk` -/

/-- Extract `ptsTo` for `.rodata` atoms needed by integer/hex/ptr/char/str arms from
    `printfCoreFpRodataMem`, keeping `printfCoreFpRodataMem` intact. -/
private theorem printfCoreFpRodataMem_lStr (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      printfCoreFpRodataMem symAddr ∗ ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
  have hBase : printfCoreRodataMem symAddr ⊢
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
    unfold printfCoreRodataMem
    refine Entails.trans
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗ _)
        (sepConj_elim_left _ _)) ?_
    have hDup : ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ⊢
        ⌜(symAddr symLStr).toNat + zigLStrAtom.bytes.length ≤ USER_VA_LIMIT⌝ ∗
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes :=
      Entails.trans (by rw [← pers_dup]; exact Entails.refl _)
        (sepConj_mono (ptsTo_va_bound (by decide)) (Entails.refl _))
    refine Entails.trans hDup (pure_sepConj_elim_left fun hVa => ?_)
    have h10 : (symAddr symLStr).toNat + 10 ≤ 2 ^ 64 := by
      have : zigLStrAtom.bytes.length = 10 := by decide
      unfold USER_VA_LIMIT at hVa; omega
    exact pure_sepConj_intro_left h10 (Entails.refl _)
  exact Entails.trans (printfCoreFpRodataMem_dup_base symAddr)
    (Entails.trans (sepConj_mono (Entails.refl _) hBase) (by sep_perm))

private theorem printfCoreFpRodataMem_xdigits_lStr (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      printfCoreFpRodataMem symAddr ∗
      ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
  have hBase : printfCoreRodataMem symAddr ⊢
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
    unfold printfCoreRodataMem
    refine Entails.trans
      (Entails.trans
        (by sep_perm : _ ⊢
          (ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
           ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes) ∗ _)
        (sepConj_elim_left _ _)) ?_
    have hDup : ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ⊢
        ⌜(symAddr symLStr).toNat + zigLStrAtom.bytes.length ≤ USER_VA_LIMIT⌝ ∗
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes :=
      Entails.trans (by rw [← pers_dup]; exact Entails.refl _)
        (sepConj_mono (ptsTo_va_bound (by decide)) (Entails.refl _))
    refine Entails.trans (sepConj_mono hDup (Entails.refl _)) ?_
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
    refine pure_sepConj_elim_left fun hVa => ?_
    have h10 : (symAddr symLStr).toNat + 10 ≤ 2 ^ 64 := by
      have : zigLStrAtom.bytes.length = 10 := by decide
      unfold USER_VA_LIMIT at hVa; omega
    exact pure_sepConj_intro_left h10 (by sep_perm)
  exact Entails.trans (printfCoreFpRodataMem_dup_base symAddr)
    (Entails.trans (sepConj_mono (Entails.refl _) hBase) (by sep_perm))

private theorem printfCoreFpRodataMem_nullStr (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢
      printfCoreFpRodataMem symAddr ∗
      ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) := by
  refine Entails.trans (printfCoreFpRodataMem_dup_base symAddr) (sepConj_mono (Entails.refl _) ?_)
  exact printfCoreRodataMem_nullStr symAddr

/-- Helper: `peelLitPctRun (.spec s :: rest) = ([], 0, .spec s :: rest)` when `s.conv ≠ .percent`. -/
private theorem peelLitPctRun_spec_nonPct (s : FmtSpec) (rest : List FmtItem)
    (hNotPct : s.conv ≠ .percent) :
    peelLitPctRun (.spec s :: rest) = ([], 0, .spec s :: rest) := by
  unfold peelLitPctRun peelLeadingLits peelLeadingPcts
  simp [hNotPct]

/-- Helper: `s.toBytes` length and decomposition when `s.conv ≠ .percent`. -/
private theorem fmtSpec_toBytes_eq (s : FmtSpec) (hNotPct : s.conv ≠ .percent) :
    s.toBytes =
      [0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte] := by
  unfold FmtSpec.toBytes
  cases hc : s.conv <;> first | exact absurd hc hNotPct | rfl

/-- Helper: `FmtSpec.argCount` unfolded when `s.conv ≠ .percent`. -/
private theorem fmtSpec_argCount_nonPct (s : FmtSpec) (hNotPct : s.conv ≠ .percent) :
    s.argCount =
      (match s.width with | .star => 1 | _ => 0) +
      (match s.prec with | .star => 1 | _ => 0) + 1 := by
  unfold FmtSpec.argCount
  cases hc : s.conv <;> first | exact absurd hc hNotPct | rfl

/-- Helper: `fmtItemsFmtBytesZ (.spec s :: rest) = s.toBytes ++ fmtItemsFmtBytesZ rest`. -/
private theorem fmtItemsFmtBytesZ_spec (s : FmtSpec) (rest : List FmtItem) :
    fmtItemsFmtBytesZ (.spec s :: rest) = s.toBytes ++ fmtItemsFmtBytesZ rest := by
  simp [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, List.append_assoc]

/-- Helper: `allFmtZ.drop (off + pref.length) = suff` from `allFmtZ.drop off = pref ++ suff`. -/
private theorem fmtConvValValid_ne_f64 {conv : FmtConv} {prec : Option Nat} {d : BitVec 64}
    (h : FmtConvValValid conv prec (.f64 d)) : False := by
  cases conv <;> exact h

private theorem fmtConvValValid_ne_f128 {conv : FmtConv} {prec : Option Nat} {q : BitVec 128}
    (h : FmtConvValValid conv prec (.f128 q)) : False := by
  cases conv <;> exact h

private theorem list_drop_add_of_drop_append {α : Type} {xs pref suff : List α} {off : Nat}
    (hDrop : xs.drop off = pref ++ suff) :
    xs.drop (off + pref.length) = suff := by
  rw [← List.drop_drop, hDrop, List.drop_left]

/-- Helper: `wNat < 2^31` for `*` width when `wv.truncate 32 ≠ 0x80000000#32`. -/
private theorem starWidth_lt_2p31 (wv : BitVec 64) (hNotMin : wv.truncate 32 ≠ 0x80000000#32) :
    let wi := (wv.truncate 32).toInt
    (if wi < 0 then wi.natAbs else wi.toNat) < 2 ^ 31 := by
  dsimp only
  have hCond := BitVec.toInt_eq_toNat_cond (wv.truncate 32)
  have hLt32 := (wv.truncate 32).isLt
  have hNe : (wv.truncate 32).toNat ≠ 2 ^ 31 := fun h =>
    hNotMin (BitVec.eq_of_toNat_eq (by simpa using h))
  rw [hCond]
  split
  · split <;> omega
  · split <;> omega

/-- Helper: `pVal` precision properties for `.*` precision. -/
private theorem starPrec_props (pv : BitVec 64) :
    let pVal := pv.truncate 32
    let prec : Option Nat := if pVal.msb then none else some pVal.toNat
    let xp := !pVal.msb
    xp = prec.isSome ∧
    (match prec with
     | none => xp = false ∧ pVal.msb = true
     | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) ∧
    (prec = if pVal.msb then none else some pVal.toNat) ∧
    (prec = if pVal.toInt < 0 then none else some pVal.toInt.toNat) := by
  dsimp only
  have hMsbIff : (pv.truncate 32).msb = true ↔ (pv.truncate 32).toInt < 0 := by
    rw [BitVec.msb_eq_toInt]; exact decide_eq_true_iff
  have hCond := BitVec.toInt_eq_toNat_cond (pv.truncate 32)
  cases hm : (pv.truncate 32).msb
  · have hNotNeg : ¬ (pv.truncate 32).toInt < 0 := fun h => by
      have := hMsbIff.2 h; rw [hm] at this; cases this
    have hLt31 : (pv.truncate 32).toNat < 2 ^ 31 := by
      rw [BitVec.msb_eq_decide] at hm
      have : ¬ (pv.truncate 32).toNat ≥ 2 ^ 31 := by simpa using hm
      omega
    have hToIntNat : (pv.truncate 32).toInt.toNat = (pv.truncate 32).toNat := by
      rw [hCond]
      split
      · omega
      · omega
    have hOfNat : pv.truncate 32 = BitVec.ofNat 32 (pv.truncate 32).toNat :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat])
    refine ⟨rfl, ⟨rfl, hLt31, hOfNat⟩, rfl, ?_⟩
    show some (pv.truncate 32).toNat = if (pv.truncate 32).toInt < 0 then none else some (pv.truncate 32).toInt.toNat
    split
    · exact absurd ‹_› hNotNeg
    · exact congrArg some hToIntNat.symm
  · have hNeg : (pv.truncate 32).toInt < 0 := hMsbIff.1 hm
    refine ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
    show none = if (pv.truncate 32).toInt < 0 then none else some (pv.truncate 32).toInt.toNat
    split
    · rfl
    · exact absurd hNeg ‹_›

/-- Dispatch from `bDispatch` (`b90`) through any non-float conversion arm (`.d`, `.i`, `.u`, `.x`,
    `.X`, `.p`, `.o`, `.c`, `.s`) on `CoreFpWpBlk`, lifting `ZigCore{Int,HexOct,CharStr}` via
    `coreFpWpBlk_of_coreWpBlk_empty` and preserving `v8'.truncate 64 = v8.truncate 64`. -/
private theorem core_fp_dispatch_nonfloat_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt offEnd wNat grIdx vrIdx stkIdx : Nat} {flEff : FmtFlags} {xp : Bool} {pVal : BitVec 32}
    {prec : Option Nat} {allFmtZ acc : List (BitVec 8)} {allMems : List FmtArgMem}
    {s : FmtSpec} {valMem : FmtArgMem} {F : SepProp}
    (hLStr1 : symAddr symLStr1 = symAddr symLStr + 1#64)
    (hNotPct : s.conv ≠ .percent)
    (hNotFloat : s.conv.isDecFloat = false)
    (hSyn : FmtSpecSyntaxValid s)
    (hPrec : match prec with
      | none => xp = false ∧ pVal.msb = true
      | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat)
    (hVal : FmtConvValValid s.conv prec valMem)
    (hMemIn : valMem ∈ allMems)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff : offEnd < allFmtZ.length)
    (hConvByte : allFmtZ[offEnd]'hOff = s.conv.toByte)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hNoOvf : cnt + (fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg).length < 2 ^ 31)
    (hNextLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let out := fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg
      (CoreFpLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
        (acc ++ out) grIdx vrIdx stkIdx allMems ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) out.length fp v8')) :
    (printfCoreFpRodataMem symAddr ∗
     CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToU64 (ab 0 + 384#64) .full
       (popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal) ∗
     ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
     vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bDispatch
      (coreDispatchArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) fp v8 cntRem aPtr
        flEff.toMask s.length.stateIdx xp wNat pVal) := by
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
      (printfCoreFpRodataMem symAddr ∗ CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToU64 (ab 0 + 384#64) .full
         (popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal) ∗
       vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_dispatch_to_arm_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
    hNotPct hSyn hFmtLen hOff hConvByte ?_
  dsimp only
  -- Common pure properties
  have hFlNorm : (fmtNormFlags flEff).leftAdj = true → (fmtNormFlags flEff).zeroPad = false := by
    unfold fmtNormFlags; split <;> intro h <;> simp_all
  have hXpEq : xp = prec.isSome := by
    cases prec with
    | none => simp [hPrec.1]
    | some _ => simp [hPrec.1]
  have hPrecPair : (prec = none → pVal.msb = true) ∧
      (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31) := by
    cases prec with
    | none => exact ⟨fun _ => hPrec.2, (fun _ h => by cases h)⟩
    | some pNat => exact ⟨(fun h => by cases h), (fun pNat' h => by cases h; exact ⟨hPrec.2.2, hPrec.2.1⟩)⟩
  have hPrecIf : prec = if pVal.msb then none else some pVal.toNat := by
    cases prec with
    | none => simp [hPrec.2]
    | some pNat =>
      have ⟨_, hLt, hEq⟩ := hPrec
      have hMsbF : pVal.msb = false := by
        rw [hEq, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false (by omega)
      have hToNat : pVal.toNat = pNat := by
        rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [hMsbF, hToNat]
  have hNarrow := popArgNarrow_spec_eq s hNotPct hSyn prec valMem hVal
  have hDirNorm : fmtDirectiveBytes (fmtNormFlags flEff) wNat prec s.length s.conv valMem.toArg =
      fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg :=
    fmtDirectiveBytes_normFlags flEff wNat prec s.length s.conv valMem.toArg
  -- Extract `(ab 0).toNat + 7840 ≤ 2^64` from `CoreFrameStatic`
  unfold CoreFrameStatic
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hAb0, hAb1⟩ => ?_
  -- Case split on the 9 non-float conversions
  cases hc : s.conv with
  | percent => exact absurd hc hNotPct
  | e | E | f | F | g | G => rw [hc] at hNotFloat; exact absurd hNotFloat (by decide)
  | d | i =>
    rw [hc] at hNarrow hDirNorm hNoOvf hNextLoop
    have hConvDI : s.conv = .d ∨ s.conv = .i := by
      rw [hc]; first | exact Or.inl rfl | exact Or.inr rfl
    rw [hc] at hConvDI
    dsimp only [coreParseArmTarget]
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗ _) ?_
    refine Entails.trans (sepConj_mono (printfCoreFpRodataMem_lStr symAddr) (Entails.refl _)) ?_
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
    refine pure_sepConj_elim_left fun hLStr10 => ?_
    have hLStr3 : (symAddr symLStr).toNat + 3 ≤ 2 ^ 64 := by omega
    rw [hNarrow]
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
        sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToU64 (ab 0 + 384#64) .full (s.length.narrowSigned valMem.toArg.asInt64) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
         vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
    refine core_arm_int_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      hConvDI rfl hFlNorm hPrec hLStr1 hLStr3 hAb0 hCntLt hCntRem hWLt
      (by rw [hDirNorm]; exact hNoOvf) ?_
    intro v8' hV8'
    dsimp only
    rw [hDirNorm]
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)
  | u =>
    rw [hc] at hNarrow hDirNorm hNoOvf hNextLoop
    dsimp only [coreParseArmTarget]
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToU64 (ab 0 + 384#64) .full
          (popArgNarrow ((zigConvArgType s.length .u).zeroExtend 32) valMem.rawVal) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
         vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
    refine core_arm_uint_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      hNarrow hFlNorm hPrec hAb0 hCntLt hCntRem hWLt
      (by rw [hDirNorm]; exact hNoOvf) ?_
    intro v8' hV8'
    dsimp only
    rw [hDirNorm]
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)
  | x | X =>
    rw [hc] at hNarrow hDirNorm hNoOvf hNextLoop
    dsimp only [coreParseArmTarget]
    refine Entails.trans (by sep_perm : _ ⊢ printfCoreFpRodataMem symAddr ∗ _) ?_
    refine Entails.trans (sepConj_mono (printfCoreFpRodataMem_xdigits_lStr symAddr) (Entails.refl _)) ?_
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
    refine pure_sepConj_elim_left fun hLStr10 => ?_
    rw [hNarrow]
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToU64 (ab 0 + 384#64) .full (s.length.narrowUnsigned valMem.toArg.asInt64) ∗
        ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
        (printfCoreFpRodataMem symAddr ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
         vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
    refine core_arm_hex_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      (by first | exact Or.inl rfl | exact Or.inr rfl)
      hFlNorm hXpEq hPrecPair hAb0 hLStr10 hCntLt hCntRem hWLt
      (by rw [hDirNorm]; exact hNoOvf) ?_
    intro v8' hV8'
    rw [hDirNorm]
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)
  | p =>
    rw [hc] at hNarrow hDirNorm hNoOvf hNextLoop
    dsimp only [coreParseArmTarget]
    refine Entails.trans (by sep_perm : _ ⊢ printfCoreFpRodataMem symAddr ∗ _) ?_
    refine Entails.trans (sepConj_mono (printfCoreFpRodataMem_xdigits_lStr symAddr) (Entails.refl _)) ?_
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
    refine pure_sepConj_elim_left fun hLStr10 => ?_
    rw [hNarrow]
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToU64 (ab 0 + 384#64) .full valMem.toArg.asInt64 ∗
        ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
        (printfCoreFpRodataMem symAddr ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
         vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
    refine core_arm_ptr_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      (len := s.length) hFlNorm hXpEq hPrecPair hAb0 hLStr10 hCntLt hCntRem hWLt
      (by rw [hDirNorm]; exact hNoOvf) ?_
    intro v8' hV8'
    rw [hDirNorm]
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)
  | o =>
    rw [hc] at hNarrow hDirNorm hNoOvf hNextLoop
    dsimp only [coreParseArmTarget]
    rw [hNarrow]
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToU64 (ab 0 + 384#64) .full (s.length.narrowUnsigned valMem.toArg.asInt64) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
         vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
    refine core_arm_oct_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      hFlNorm hXpEq hPrecPair hAb0 hCntLt hCntRem hWLt
      (by rw [hDirNorm]; exact hNoOvf) ?_
    intro v8' hV8'
    rw [hDirNorm]
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)
  | c =>
    rw [hc] at hNarrow hNoOvf hNextLoop
    dsimp only [coreParseArmTarget]
    obtain ⟨x, rfl, hNarEq⟩ := hNarrow
    have hTrunc8 : ((x.truncate 32).signExtend 64).truncate 8 = x.truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
        hi, show i < 64 by omega, show i < 32 by omega, decide_true, Bool.true_and, ite_true]
    have hCharEq : fmtDirectiveBytes flEff wNat prec s.length .c (.int ((x.truncate 32).signExtend 64)) =
        fmtDirectiveBytes flEff wNat prec s.length .c (FmtArgMem.int x).toArg := by
      simp only [fmtDirectiveBytes, FmtArgMem.toArg, FmtArg.asInt64, hTrunc8]
    rw [hNarEq]
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
        ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToU64 (ab 0 + 384#64) .full ((x.truncate 32).signExtend 64) ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
         vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
    refine core_arm_char_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      (prec := prec) (len := s.length)
      hAb0 hCntLt hCntRem hWLt (by rw [hCharEq]; exact hNoOvf) ?_
    intro v8' hV8'
    dsimp only
    rw [hCharEq]
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)
  | s =>
    rw [hc] at hVal hNarrow hNoOvf hNextLoop
    dsimp only [coreParseArmTarget]
    rw [hNarrow]
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗ fmtArgsMem allMems ∗ _) ?_
    refine Entails.trans (sepConj_mono (printfCoreFpRodataMem_nullStr symAddr)
      (sepConj_mono (fmtArgsMem_focus allMems valMem hMemIn) (Entails.refl _))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗
        sc.fileOwn true acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
        ptsToU64 (ab 0 + 384#64) .full valMem.rawVal ∗ valMem.mem ∗
        ((valMem.mem -∗ fmtArgsMem allMems) ∗
         printfCoreFpRodataMem symAddr ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own grIdx vrIdx stkIdx ∗ F)) ?_
    refine core_arm_str_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc)
      (printfCoreFpEnvCtx_calls_pad symAddr sc vc)
      (printfCoreFpEnvCtx_calls_strnlen symAddr sc vc)
      (len := s.length) hPrecIf hVal hCntLt hCntRem hWLt hNoOvf ?_
    intro v8' hV8'
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢
        valMem.mem ∗ (valMem.mem -∗ fmtArgsMem allMems) ∗ _) ?_
    refine close_slice_wand ?_
    refine Entails.trans ?_ (hNextLoop v8' hV8')
    unfold CoreFpLoopState CoreFrameLoop CoreFrameStatic
    exact Entails.trans (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (by sep_perm)

/-- One complete conversion directive step (`.spec s :: rest`, `s.conv ≠ .percent`) from `bLoop`
    back to `bLoop` on `CoreFpWpBlk`, covering all 15 conversions (int/uint/hex/ptr/oct/char/str
    AND decimal float `e`/`E`/`f`/`F`/`g`/`G` with `double` & `long double`), all 5 flags,
    fixed & `*` width, and fixed & `.*` precision, preserving `v8'.truncate 64 = 0x41b0000000000000#64`. -/
private theorem core_fp_spec_step_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off grIdx vrIdx stkIdx : Nat} {allFmtZ acc : List (BitVec 8)}
    {allMems curMems : List FmtArgMem} {s : FmtSpec} {rest : List FmtItem} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hLStr1 : symAddr symLStr1 = symAddr symLStr + 1#64)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hFNe : sc.fAddr ≠ 0#64)
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtItemsSyntaxValid (.spec s :: rest))
    (hMemValid : FmtSpecFpMemValid s curMems)
    (hSubMems : ∀ m ∈ curMems, m ∈ allMems)
    (hVaMatch : VaFpSlotsMatch vc grIdx vrIdx stkIdx curMems)
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ (.spec s :: rest))
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1.length < 2 ^ 31)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64)
    (hNextLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = 0x41b0000000000000#64 →
      let out := (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1
      let fin := vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)
      (CoreFpLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
        (acc ++ out) fin.1 fin.2.1 fin.2.2 allMems ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs (cnt + lPrev) sc.fAddr
          (fmtAddr + BitVec.ofNat 64 (off + s.toBytes.length))
          out.length (ab 0 + 7856#64) v8')) :
    (CoreFpLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
      acc grIdx vrIdx stkIdx allMems ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bLoop
      (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev (ab 0 + 7856#64) v8) := by
  have hSynS : FmtSpecSyntaxValid s := hSyn (.spec s) (by simp)
  have hFmtLen : allFmtZ.length ≤ 2 ^ 64 := by omega
  have hRun : peelLitPctRun (.spec s :: rest) = ([], 0, .spec s :: rest) :=
    peelLitPctRun_spec_nonPct s rest hNotPct
  -- 1. `bLoop → b11` (`l = 0`)
  unfold CoreFpLoopState
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo fmtAddr fmtDq allFmtZ ∗
      (printfCoreFpRodataMem symAddr ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
       sc.fileOwn true acc ∗ vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_scan_peelLitPctRun_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
    hRun hSyn hDrop (Or.inr (by simp)) hNoOvf1 (by simpa using hNoOvf1) hFmtLen ?_
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
  -- 2. `b11 → b12 → __fwritex(0) → b14 → b15`
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn true acc ∗
      (ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreFpRodataMem symAddr ∗
       CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
       vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_fp_b11_zero_fwritex_ok hFNe ?_
  intro v8_1 hV8_1
  have hV8_1' : v8_1.truncate 64 = 0x41b0000000000000#64 := hV8_1.trans hV8
  -- Byte-slice arithmetic for `s.toBytes`
  have hSBytes := fmtSpec_toBytes_eq s hNotPct
  have hDropFull : allFmtZ.drop off =
      [0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte] ++ fmtItemsFmtBytesZ rest := by
    rw [hDrop, fmtItemsFmtBytesZ_spec, hSBytes]
  have hRestPos : 0 < (fmtItemsFmtBytesZ rest).length := by
    simp [fmtItemsFmtBytesZ]
  have hTotalLen :
      off + 1 + s.flags.toBytes.length + s.width.toBytes.length + s.prec.toBytes.length +
        s.length.toBytes.length + 1 < allFmtZ.length := by
    have hL := congrArg List.length hDropFull
    simp only [List.length_drop, List.length_append, List.length_singleton] at hL
    omega
  have hSToBytesLen : s.toBytes.length =
      1 + s.flags.toBytes.length + s.width.toBytes.length + s.prec.toBytes.length +
        s.length.toBytes.length + 1 := by
    rw [hSBytes]; simp only [List.length_append, List.length_singleton]
  -- 3. `b15 → b20`
  let tail1 := s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
    s.length.toBytes ++ [s.conv.toByte]
  have hTail1Pos : 0 < tail1.length := by
    simp only [tail1, List.length_append, List.length_singleton]; omega
  have hDrop1 : allFmtZ.drop off = [0x25#8] ++ tail1 ++ fmtItemsFmtBytesZ rest := by
    simpa [tail1, List.append_assoc] using hDropFull
  have hOff1 : off + 1 < allFmtZ.length := by omega
  let c1 := allFmtZ[off + 1]'hOff1
  have hC1Eq : c1 = tail1[0]'hTail1Pos :=
    fmtSlice_getElem_at hDrop1 hTail1Pos (by simp)
  have hNotPos1 : isAsciiDigit c1 → ∃ h2 : off + 2 < allFmtZ.length, allFmtZ[off + 2]'h2 ≠ 0x24#8 := by
    intro hDig
    refine ⟨by omega, ?_⟩
    by_cases h2In : 1 < tail1.length
    · have hEq2 : allFmtZ[off + 2]'(by omega) = tail1[1]'h2In :=
        fmtSlice_getElem_at hDrop1 h2In (by simp)
      rw [hEq2]
      have hMemS : tail1[1]'h2In ∈ s.toBytes := by
        rw [hSBytes]
        have hIn : tail1[1]'h2In ∈ tail1 := List.getElem_mem h2In
        have hEqS : [0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
            s.length.toBytes ++ [s.conv.toByte] = [0x25#8] ++ tail1 := by
          simp only [tail1, List.append_assoc]
        rw [hEqS]
        exact List.mem_append_right [0x25#8] hIn
      exact fmtSpec_toBytes_ne_dollar s hNotPct _ hMemS
    · -- `tail1.length = 1` means `tail1 = [s.conv.toByte]`, contradicting `isAsciiDigit c1`
      exfalso
      have hT1 : tail1 = [s.conv.toByte] := by
        have hF0 : s.flags.toBytes.length = 0 := by simp [tail1] at h2In; omega
        have hW0 : s.width.toBytes.length = 0 := by simp [tail1] at h2In; omega
        have hP0 : s.prec.toBytes.length = 0 := by simp [tail1] at h2In; omega
        have hL0 : s.length.toBytes.length = 0 := by simp [tail1] at h2In; omega
        simp [tail1, List.eq_nil_of_length_eq_zero hF0, List.eq_nil_of_length_eq_zero hW0,
          List.eq_nil_of_length_eq_zero hP0, List.eq_nil_of_length_eq_zero hL0]
      have hC1Conv : c1 = s.conv.toByte := by rw [hC1Eq]; simp [hT1]
      have : ¬ isAsciiDigit s.conv.toByte := by
        cases hc : s.conv <;> first | exact absurd hc hNotPct | (unfold isAsciiDigit FmtConv.toByte; decide)
      rw [hC1Conv] at hDig; exact this hDig
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo fmtAddr fmtDq allFmtZ ∗
      (sc.fileOwn true acc ∗ printfCoreFpRodataMem symAddr ∗
       CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
       vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
  refine core_b15_to_b20_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
    hFmtLen hOff1 rfl hNotPos1 ?_
  -- 4. `b20 → b26` (flags)
  let offF := off + 1
  let offW := offF + s.flags.toBytes.length
  let afterFlags := s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
  have hAfterFlagsPos : 0 < afterFlags.length := by
    simp only [afterFlags, List.length_append, List.length_singleton]; omega
  have hDropF : allFmtZ.drop offF = s.flags.toBytes ++ afterFlags ++ fmtItemsFmtBytesZ rest := by
    have hD := list_drop_add_of_drop_append (pref := [0x25#8]) (by simpa [List.append_assoc] using hDropFull)
    simpa [offF, afterFlags, List.append_assoc] using hD
  have hDropF0 : allFmtZ.drop offF = [] ++ s.flags.toBytes ++ (afterFlags ++ fmtItemsFmtBytesZ rest) := by
    simpa [List.append_assoc] using hDropF
  have hFlagRange : offF + s.flags.toBytes.length < allFmtZ.length := by omega
  let stopF := afterFlags[0]'hAfterFlagsPos
  have hStopFEq : allFmtZ[offF + s.flags.toBytes.length]'hFlagRange = stopF :=
    fmtSlice_getElem_at hDropF hAfterFlagsPos (by simp)
  have hStopFProps : ¬ isSpecFlagByte stopF ∧ stopF ≠ 0x27#8 := by
    cases hAF : afterFlags with
    | nil => simp [hAF] at hAfterFlagsPos
    | cons b tl =>
      have hEq : stopF = b := by simp [stopF, hAF]
      rw [hEq]
      exact fmtSpec_after_flags_not_flag s hNotPct hSynS b tl (by simpa [afterFlags] using hAF)
  have hFirstF : match s.flags.toBytes with | [] => c1 = stopF | b :: _ => c1 = b := by
    cases hFl : s.flags.toBytes with
    | nil =>
      rw [hC1Eq]
      have hT : tail1 = afterFlags := by simp [tail1, afterFlags, hFl, List.append_assoc]
      simp [stopF, hT]
    | cons b tl =>
      rw [hC1Eq]
      have hT : tail1 = b :: (tl ++ afterFlags) := by simp [tail1, afterFlags, hFl, List.append_assoc]
      simp [hT]
  refine core_parse_flags_b20_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
    hFmtLen hStopFProps hFlagRange
    (fun i hi => fmtSlice_getElem_at hDropF0 hi (by simp [offF]))
    hStopFEq hFirstF ?_
  -- Prepare common continuation at `b52` after width parsing
  let offP := offW + s.width.toBytes.length
  let afterWidth := s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
  have hAfterWidthPos : 0 < afterWidth.length := by
    simp only [afterWidth, List.length_append, List.length_singleton]; omega
  let stopW := afterWidth[0]'hAfterWidthPos
  have hDropW : allFmtZ.drop offW = s.width.toBytes ++ afterWidth ++ fmtItemsFmtBytesZ rest := by
    have hD := list_drop_add_of_drop_append (pref := s.flags.toBytes) (by simpa [List.append_assoc] using hDropF)
    simpa [offW, afterFlags, afterWidth, List.append_assoc] using hD
  have hDropW0 : allFmtZ.drop offW = [] ++ s.width.toBytes ++ (afterWidth ++ fmtItemsFmtBytesZ rest) := by
    simpa [List.append_assoc] using hDropW
  have hStopWProps : ¬ isAsciiDigit stopW ∧ stopW ≠ 0x2a#8 := by
    cases hAW : afterWidth with
    | nil => simp [hAW] at hAfterWidthPos
    | cons b tl =>
      have hEq : stopW = b := by simp [stopW, hAW]
      rw [hEq]
      exact fmtSpec_after_width_props s hNotPct b tl (by simpa [afterWidth] using hAW)
  -- Continuation from `b52` onward (parametric in width-resolved `flEff`, `wNat`, `(gr1, vr1, stk1)`, `mems1`)
  have hFromB52 :
      ∀ (flEff : FmtFlags) (wNat gr1 vr1 stk1 : Nat) (mems1 : List FmtArgMem),
        wNat < 2 ^ 31 →
        FmtSpecFpPrecMemValid s mems1 →
        (∀ m ∈ mems1, m ∈ curMems) →
        VaFpSlotsMatch vc gr1 vr1 stk1 mems1 →
        (∀ (prec : Option Nat) (valMem : FmtArgMem),
          (match s.prec, mems1 with
           | .star, .int pv :: valMem' :: _ =>
             prec = (if (pv.truncate 32).toInt < 0 then none else some (pv.truncate 32).toInt.toNat) ∧
             valMem = valMem'
           | .none, valMem' :: _ => prec = none ∧ valMem = valMem'
           | .fixed p, valMem' :: _ => prec = some p ∧ valMem = valMem'
           | _, _ => False) →
          (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
            fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg) →
        vaFpFinalIdx vc gr1 vr1 stk1
          (mems1.take ((match s.prec with | .star => 1 | _ => 0) + 1)) =
          vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount) →
        (ptsTo fmtAddr fmtDq allFmtZ ∗
         sc.fileOwn true acc ∗ printfCoreFpRodataMem symAddr ∗
         CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
         vc.own gr1 vr1 stk1 ∗ fmtArgsMem allMems ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 52
          (coreB52Args (printfCoreFpEnvCtx symAddr sc vc) (cnt + lPrev) sc.fAddr
            (fmtAddr + BitVec.ofNat 64 offP) (ab 0 + 7856#64) v8_1
            (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (fmtAddr + BitVec.ofNat 64 off)
            flEff.toMask wNat) := by
    intro flEff wNat gr1 vr1 stk1 mems1 hWLt hPrecMem hSub1 hVa1 hOutEq hFinEq
    let offL := offP + s.prec.toBytes.length
    let afterPrec := s.length.toBytes ++ [s.conv.toByte]
    have hAfterPrecPos : 0 < afterPrec.length := by
      simp only [afterPrec, List.length_append, List.length_singleton]; omega
    let stopP := afterPrec[0]'hAfterPrecPos
    have hDropP : allFmtZ.drop offP = s.prec.toBytes ++ afterPrec ++ fmtItemsFmtBytesZ rest := by
      have hD := list_drop_add_of_drop_append (pref := s.width.toBytes) (by simpa [List.append_assoc] using hDropW)
      simpa [offP, afterWidth, afterPrec, List.append_assoc] using hD
    have hDropP0 : allFmtZ.drop offP = [] ++ s.prec.toBytes ++ (afterPrec ++ fmtItemsFmtBytesZ rest) := by
      simpa [List.append_assoc] using hDropP
    have hDropL : allFmtZ.drop offL = s.length.toBytes ++ [s.conv.toByte] ++ fmtItemsFmtBytesZ rest := by
      have hD := list_drop_add_of_drop_append (pref := s.prec.toBytes) (by simpa [List.append_assoc] using hDropP)
      simpa [offL, afterPrec, List.append_assoc] using hD
    have hDropL0 : allFmtZ.drop offL = [] ++ s.length.toBytes ++ ([s.conv.toByte] ++ fmtItemsFmtBytesZ rest) := by
      simpa [List.append_assoc] using hDropL
    have hStopPProps : ¬ isAsciiDigit stopP ∧ stopP ≠ 0x2e#8 ∧ stopP ≠ 0x2a#8 := by
      cases hAP : afterPrec with
      | nil => simp [hAP] at hAfterPrecPos
      | cons b tl =>
        have hEq : stopP = b := by simp [stopP, hAP]
        rw [hEq]
        exact fmtSpec_after_prec_props s hNotPct b tl (by simpa [afterPrec] using hAP)
    -- Continuation from `b77` onward (parametric in prec-resolved `prec`, `xp`, `pVal`, `valMem`, `(gr2, vr2, stk2)`)
    have hFromB77 :
        ∀ (prec : Option Nat) (xp : Bool) (pVal : BitVec 32) (valMem : FmtArgMem)
          (gr2 vr2 stk2 : Nat) (memsTail : List FmtArgMem),
          (match prec with
           | none => xp = false ∧ pVal.msb = true
           | some pNat => xp = true ∧ pNat < 2 ^ 31 ∧ pVal = BitVec.ofNat 32 pNat) →
          FmtConvFpValValid s.length s.conv prec valMem →
          valMem ∈ allMems →
          VaFpSlotsMatch vc gr2 vr2 stk2 (valMem :: memsTail) →
          (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
            fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg →
          vaFpFinalIdx vc gr2 vr2 stk2 [valMem] =
            vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount) →
          (ptsTo fmtAddr fmtDq allFmtZ ∗
           sc.fileOwn true acc ∗ printfCoreFpRodataMem symAddr ∗
           CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
           vc.own gr2 vr2 stk2 ∗ fmtArgsMem allMems ∗ F) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 77
            (coreB77Args (printfCoreFpEnvCtx symAddr sc vc) (cnt + lPrev) sc.fAddr
              (fmtAddr + BitVec.ofNat 64 offL) (ab 0 + 7856#64) v8_1
              (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (fmtAddr + BitVec.ofNat 64 off)
              flEff.toMask xp wNat pVal) := by
      intro prec xp pVal valMem gr2 vr2 stk2 memsTail hPrecP hConvVal hValIn hVa2 hOutEq2 hFinEq2
      -- 6. `b77 → b88` (`states[]`)
      refine Entails.trans (by sep_perm : _ ⊢ printfCoreFpRodataMem symAddr ∗ _) ?_
      refine Entails.trans (sepConj_mono (printfCoreFpRodataMem_states symAddr) (Entails.refl _)) ?_
      have hSymStates : (printfCoreFpEnvCtx symAddr sc vc).symAddr symStates = symAddr symStates := rfl
      refine Entails.trans (by rw [hSymStates]; sep_perm : _ ⊢
          ptsTo fmtAddr fmtDq allFmtZ ∗
          ptsTo ((printfCoreFpEnvCtx symAddr sc vc).symAddr symStates) .discarded zigStatesAtom.bytes ∗
          (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true acc ∗
           CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
           vc.own gr2 vr2 stk2 ∗ fmtArgsMem allMems ∗ F)) ?_
      have hLenRange : offL + s.length.toBytes.length < allFmtZ.length := by omega
      have hConvAt : allFmtZ[offL + s.length.toBytes.length]'hLenRange = s.conv.toByte :=
        fmtSlice_getElem_at hDropL (by simp : 0 < ([s.conv.toByte] : List (BitVec 8)).length) (by simp)
      refine core_parse_states_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
        hNotPct hSynS hFmtLen hLenRange
        (fun i hi => fmtSlice_getElem_at hDropL0 hi (by simp))
        hConvAt ?_
      -- Drop redundant `ptsTo symStates`
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo ((printfCoreFpEnvCtx symAddr sc vc).symAddr symStates) .discarded zigStatesAtom.bytes ∗ _) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      let offEnd := offL + s.length.toBytes.length
      have hEndAdd : offEnd + 1 = off + s.toBytes.length := by
        dsimp only [offEnd, offL, offP, offW, offF]; omega
      -- 7. Branch on `s.conv.isDecFloat`: float vs non-float!
      cases hIsF : s.conv.isDecFloat
      · -- Non-float (`%d`, `%i`, `%u`, `%x`, `%X`, `%p`, `%o`, `%c`, `%s`)
        have hValInt : FmtConvValValid s.conv prec valMem := by
          simpa [FmtConvFpValValid, hIsF] using hConvVal
        have ⟨hStLo, hStHi⟩ := zigConvArgType_int_bounds s hNotPct hSynS hIsF
        have hNotFloatVal : ∀ (d : BitVec 64), valMem ≠ .f64 d := fun d hEq =>
          fmtConvValValid_ne_f64 (hEq ▸ hValInt)
        have hNotLdblVal : ∀ (q : BitVec 128), valMem ≠ .f128 q := fun q hEq =>
          fmtConvValValid_ne_f128 (hEq ▸ hValInt)
        have hIntSlot :
            ∃ hHas : VaFpHasInt vc.gprSlots vc.stackSlots gr2 stk2,
              vaFpIntVal vc.gprSlots vc.stackSlots gr2 stk2 hHas = valMem.rawVal ∧
              (vaFpNextIntGrIdx vc.gprSlots.length gr2, vr2,
                vaFpNextIntStkIdx vc.gprSlots.length gr2 stk2) =
                vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount) := by
          cases hm : valMem with
          | int v =>
            rw [hm] at hVa2 hFinEq2
            obtain ⟨hHas, hEq, _⟩ := (vaFpSlotsMatch_cons_int vc gr2 vr2 stk2 v memsTail).1 hVa2
            exact ⟨hHas, hEq, by simpa [vaFpFinalIdx, vaFpAdvance, vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx] using hFinEq2⟩
          | str ptr dq bs tail =>
            rw [hm] at hVa2 hFinEq2
            obtain ⟨hHas, hEq, _⟩ := (vaFpSlotsMatch_cons_str vc gr2 vr2 stk2 ptr dq bs tail memsTail).1 hVa2
            exact ⟨hHas, hEq, by simpa [vaFpFinalIdx, vaFpAdvance, vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx] using hFinEq2⟩
          | nullStr =>
            rw [hm] at hVa2 hFinEq2
            obtain ⟨hHas, hEq, _⟩ := (vaFpSlotsMatch_cons_nullStr vc gr2 vr2 stk2 memsTail).1 hVa2
            exact ⟨hHas, hEq, by simpa [vaFpFinalIdx, vaFpAdvance, vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx] using hFinEq2⟩
          | f64 d => exact absurd hm (hNotFloatVal d)
          | f128 q => exact absurd hm (hNotLdblVal q)
        obtain ⟨hHas, hRawEq, hFinStep⟩ := hIntSlot
        refine Entails.trans (by sep_perm : _ ⊢
            CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own gr2 vr2 stk2 ∗
            (ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreFpRodataMem symAddr ∗
             sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
        refine core_fp_pop_arg_int_ok hFNe hStLo hStHi hHas hRawEq ?_
        intro v8_2 hV8_2
        have hV8_2' : v8_2.truncate 64 = 0x41b0000000000000#64 := hV8_2.trans hV8_1'
        refine Entails.trans ?_
          (core_fp_dispatch_nonfloat_ok (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
            (fmtDq := fmtDq) (grIdx := vaFpNextIntGrIdx vc.gprSlots.length gr2)
            (vrIdx := vr2) (stkIdx := vaFpNextIntStkIdx vc.gprSlots.length gr2 stk2)
            (acc := acc) (F := F) hLStr1 hNotPct hIsF hSynS hPrecP hValInt hValIn
            hFmtLen hLenRange hConvAt hNoOvf1 rfl hWLt (by rw [← hOutEq2]; exact hNoOvf2) ?_)
        · sep_perm
        intro v8_3 hV8_3
        dsimp only
        have hV8_3' : v8_3.truncate 64 = 0x41b0000000000000#64 := hV8_3.trans hV8_2'
        have hFin1 : vaFpNextIntGrIdx vc.gprSlots.length gr2 =
            (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).1 :=
          congrArg Prod.fst hFinStep
        have hFin2 : vr2 = (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.1 :=
          congrArg (fun x => x.2.1) hFinStep
        have hFin3 : vaFpNextIntStkIdx vc.gprSlots.length gr2 stk2 =
            (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.2 :=
          congrArg (fun x => x.2.2) hFinStep
        rw [← hOutEq2, hEndAdd, hFin1, hFin2, hFin3]
        exact hNextLoop v8_3 hV8_3'
      · -- Decimal float (`%e`, `%E`, `%f`, `%F`, `%g`, `%G`)
        unfold FmtConvFpValValid at hConvVal
        simp only [hIsF, ↓reduceIte] at hConvVal
        obtain ⟨hPrecLe1000, hFloatMatch⟩ := hConvVal
        have hPLe : pVal.toInt ≤ 1000 := by
          cases prec with
          | none =>
            have hMsb : pVal.msb = true := hPrecP.2
            have hNeg : pVal.toInt < 0 := by rw [BitVec.msb_eq_toInt] at hMsb; exact of_decide_eq_true hMsb
            omega
          | some pNat =>
            have ⟨_, hLt, hEq⟩ := hPrecP
            have hP1000 : pNat ≤ 1000 := hPrecLe1000
            have hToInt : pVal.toInt = (pNat : Int) := by
              rw [hEq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              split <;> omega
            omega
        have hNoEovf : ¬ (pVal.toInt < 0 ∧ xp = true) := by
          cases prec with
          | none => simp [hPrecP.1]
          | some pNat =>
            have ⟨_, hLt, hEq⟩ := hPrecP
            have hToInt : pVal.toInt = (pNat : Int) := by
              rw [hEq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              split <;> omega
            omega
        have hPrecPair : (prec = none → pVal.msb = true) ∧
            (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31) := by
          cases prec with
          | none => exact ⟨fun _ => hPrecP.2, (fun _ h => by cases h)⟩
          | some pNat => exact ⟨(fun h => by cases h), (fun pNat' h => by cases h; exact ⟨hPrecP.2.2, hPrecP.2.1⟩)⟩
        have hW32Lt : (BitVec.ofNat 32 wNat).toNat < 2 ^ 31 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hWLt
        have hDirEq : (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 =
            FmtFp.fmtFpDecBytes valMem.toArg.asF128 (BitVec.ofNat 32 wNat) pVal
              (fmtNormFlags flEff).toMask (s.conv.toByte.zeroExtend 32) := by
          rw [hOutEq2]
          exact fmtDirectiveBytes_float_eq flEff wNat prec s.length s.conv valMem pVal hIsF hPrecPair
        -- Helper closing `bDispatch → bFloatEntry → bLoop` given `CoreFrameFloatEntry ... valMem.toArg.asF128`
        have hFloatDispatch :
            ∀ (v8_2 : BitVec 128) (gr3 vr3 stk3 : Nat),
              v8_2.truncate 64 = 0x41b0000000000000#64 →
              (gr3, vr3, stk3) = vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount) →
              (CoreFrameFloatEntry ab vc.apAddr nlArgAddr nlTypeAddr valMem.toArg.asF128 ∗
               vc.own gr3 vr3 stk3 ∗
               ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreFpRodataMem symAddr ∗
               sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F) ⊢
              CoreFpWpBlk onExit symAddr sc vc ab post bDispatch
                (coreDispatchArgs (cnt + lPrev) sc.fAddr
                  (fmtAddr + BitVec.ofNat 64 (offEnd + 1)) (ab 0 + 7856#64) v8_2
                  (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (fmtAddr + BitVec.ofNat 64 off)
                  flEff.toMask s.length.stateIdx xp wNat pVal) := by
          intro v8_2 gr3 vr3 stk3 hV8_2' hFin3
          refine Entails.trans (by sep_perm : _ ⊢
              ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
              (CoreFrameFloatEntry ab vc.apAddr nlArgAddr nlTypeAddr valMem.toArg.asF128 ∗
               vc.own gr3 vr3 stk3 ∗ printfCoreFpRodataMem symAddr ∗ fmtArgsMem allMems ∗ F)) ?_
          refine core_dispatch_to_arm_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
            hNotPct hSynS hFmtLen hLenRange hConvAt ?_
          dsimp only
          rw [coreParseArmTarget_float_eq s.conv _ _ _ _ _ _ _ _ _ _ hIsF hWLt]
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
              printfCoreFpRodataMem symAddr ∗ sc.fileOwn true acc ∗
              CoreFrameFloatEntry ab vc.apAddr nlArgAddr nlTypeAddr valMem.toArg.asF128 ∗
              (ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own gr3 vr3 stk3 ∗ fmtArgsMem allMems ∗ F)) ?_
          have hFlNormMask :
              ((fmtNormFlags flEff).toMask &&& FmtFp.flLeftAdj) ≠ 0#32 →
              ((fmtNormFlags flEff).toMask &&& FmtFp.flZeroPad) = 0#32 := by
            cases flEff with
            | mk l a z p sp =>
              cases l <;> cases a <;> cases z <;> cases p <;> cases sp <;> decide
          refine core_arm_float_ok hAb hV8_2' (FmtConv.isDecFloatConv_toByte hIsF) hW32Lt hPLe
            hFlNormMask hNoEovf ?_
          intro v8_3 hV8_3'
          dsimp only
          rw [← hDirEq, hEndAdd]
          have hG : gr3 = (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).1 :=
            congrArg Prod.fst hFin3
          have hV : vr3 = (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.1 :=
            congrArg (fun x => x.2.1) hFin3
          have hS : stk3 = (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.2 :=
            congrArg (fun x => x.2.2) hFin3
          rw [hG, hV, hS]
          refine Entails.trans (by unfold CoreFpLoopState; sep_perm) (hNextLoop v8_3 hV8_3')
        -- Split `double` (`.none`/`.l`) vs `long double` (`.L`)
        cases hLen : s.length with
        | none | l =>
          rw [hLen] at hFloatMatch hFloatDispatch
          cases hVm : valMem with
          | f64 d =>
            rw [hVm] at hVa2 hFinEq2 hFloatDispatch
            have hSt25 : zigConvArgType s.length s.conv = 25#8 :=
              zigConvArgType_float_dbl s.length s.conv hIsF (by rw [hLen]; first | exact Or.inl rfl | exact Or.inr rfl)
            rw [hLen] at hSt25
            obtain ⟨hHas, hDEq, _⟩ := (vaFpSlotsMatch_cons_f64 vc gr2 vr2 stk2 d memsTail).1 hVa2
            rw [hSt25]
            refine Entails.trans (by sep_perm : _ ⊢
                CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own gr2 vr2 stk2 ∗
                (ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreFpRodataMem symAddr ∗
                 sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
            refine core_fp_pop_arg_dbl_ok hFNe hHas hDEq ?_
            intro v8_2 hV8_2
            have hFinStep :
                (gr2, vaFpNextDblVrIdx vc.vrSlots.length vr2,
                  vaFpNextDblStkIdx vc.vrSlots.length vr2 stk2) =
                vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount) := by
              simpa [vaFpFinalIdx, vaFpAdvance, vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx] using hFinEq2
            have hOffEndEq : offL + s.length.toBytes.length = offEnd := rfl
            rw [hLen] at hOffEndEq
            rw [hOffEndEq]
            exact Entails.trans (by sep_perm)
              (hFloatDispatch v8_2 _ _ _ (hV8_2.trans hV8_1') hFinStep)
          | _ => rw [hVm] at hFloatMatch; exact False.elim hFloatMatch
        | L =>
          rw [hLen] at hFloatMatch hFloatDispatch
          cases hVm : valMem with
          | f128 q =>
            rw [hVm] at hVa2 hFinEq2 hFloatDispatch
            have hSt26 : zigConvArgType .L s.conv = 26#8 := zigConvArgType_float_ldbl s.conv hIsF
            obtain ⟨hHas, hQEq, _⟩ := (vaFpSlotsMatch_cons_f128 vc gr2 vr2 stk2 q memsTail).1 hVa2
            rw [hSt26]
            refine Entails.trans (by sep_perm : _ ⊢
                CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗ vc.own gr2 vr2 stk2 ∗
                (ptsTo fmtAddr fmtDq allFmtZ ∗ printfCoreFpRodataMem symAddr ∗
                 sc.fileOwn true acc ∗ fmtArgsMem allMems ∗ F)) ?_
            refine core_fp_pop_arg_ldbl_ok hFNe hHas hQEq ?_
            intro v8_2 hV8_2
            have hFinStep :
                (gr2, vaFpNextLdblVrIdx vc.vrSlots.length vr2,
                  vaFpNextLdblStkIdx vc.vrSlots.length vr2 stk2) =
                vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount) := by
              simpa [vaFpFinalIdx, vaFpAdvance, vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx] using hFinEq2
            have hOffEndEq : offL + s.length.toBytes.length = offEnd := rfl
            rw [hLen] at hOffEndEq
            rw [hOffEndEq]
            exact Entails.trans (by sep_perm)
              (hFloatDispatch v8_2 _ _ _ (hV8_2.trans hV8_1') hFinStep)
          | _ => rw [hVm] at hFloatMatch; exact False.elim hFloatMatch
        | hh | h | ll | z | j | t =>
          rw [hLen] at hFloatMatch; exact False.elim hFloatMatch
    -- 5. Precision parsing (`b52 → b77`): fixed/none vs `.*`
    cases hSp : s.prec with
    | none =>
      unfold FmtSpecFpPrecMemValid at hPrecMem
      rw [hSp] at hPrecMem hFinEq hOutEq
      cases hM1 : mems1 with
      | nil => rw [hM1] at hPrecMem; exact False.elim hPrecMem
      | cons valMem msTail =>
        rw [hM1] at hPrecMem hVa1 hFinEq hOutEq hSub1
        have hPRange : offP + FmtPrec.none.toBytes.length < allFmtZ.length := by
          have : s.prec.toBytes.length = FmtPrec.none.toBytes.length := by rw [hSp]
          omega
        have hStopPEq : allFmtZ[offP + FmtPrec.none.toBytes.length]'hPRange = stopP :=
          fmtSlice_getElem_at (by rw [hSp] at hDropP; exact hDropP) hAfterPrecPos (by simp)
        refine core_parse_fixed_prec_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
          (prec := .none) (by intro h; cases h) trivial hFmtLen
          ⟨hStopPProps.1, hStopPProps.2.1⟩ hPRange
          (fun i hi => fmtSlice_getElem_at (by rw [hSp] at hDropP0; exact hDropP0) hi (by simp [offP]))
          hStopPEq ?_
        have hOffLEq : offP + FmtPrec.none.toBytes.length = offL := by simp [offL, hSp]
        rw [hOffLEq]
        exact hFromB77 none false 0xffffffff#32 valMem gr1 vr1 stk1 msTail
          ⟨rfl, by decide⟩ hPrecMem (hSubMems valMem (hSub1 valMem (by simp))) hVa1
          (hOutEq none valMem ⟨rfl, rfl⟩) (by simpa using hFinEq)
    | fixed pNat =>
      unfold FmtSpecFpPrecMemValid at hPrecMem
      rw [hSp] at hPrecMem hFinEq hOutEq
      cases hM1 : mems1 with
      | nil => rw [hM1] at hPrecMem; exact False.elim hPrecMem
      | cons valMem msTail =>
        rw [hM1] at hPrecMem hVa1 hFinEq hOutEq hSub1
        have hPLt : pNat < 2 ^ 31 := by
          unfold FmtSpecSyntaxValid at hSynS
          cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSp] at hSynS; exact hSynS.2.2)
        have hPRange : offP + (FmtPrec.fixed pNat).toBytes.length < allFmtZ.length := by
          have : s.prec.toBytes.length = (FmtPrec.fixed pNat).toBytes.length := by rw [hSp]
          omega
        have hStopPEq : allFmtZ[offP + (FmtPrec.fixed pNat).toBytes.length]'hPRange = stopP :=
          fmtSlice_getElem_at (by rw [hSp] at hDropP; exact hDropP) hAfterPrecPos (by simp)
        refine core_parse_fixed_prec_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
          (prec := .fixed pNat) (by intro h; cases h) hPLt hFmtLen
          ⟨hStopPProps.1, hStopPProps.2.1⟩ hPRange
          (fun i hi => fmtSlice_getElem_at (by rw [hSp] at hDropP0; exact hDropP0) hi (by simp [offP]))
          hStopPEq ?_
        have hOffLEq : offP + (FmtPrec.fixed pNat).toBytes.length = offL := by simp [offL, hSp]
        rw [hOffLEq]
        exact hFromB77 (some pNat) true (BitVec.ofNat 32 pNat) valMem gr1 vr1 stk1 msTail
          ⟨rfl, hPLt, rfl⟩ hPrecMem (hSubMems valMem (hSub1 valMem (by simp))) hVa1
          (hOutEq (some pNat) valMem ⟨rfl, rfl⟩) (by simpa using hFinEq)
    | star =>
      unfold FmtSpecFpPrecMemValid at hPrecMem
      rw [hSp] at hPrecMem hFinEq hOutEq
      cases hM1 : mems1 with
      | nil => rw [hM1] at hPrecMem; exact False.elim hPrecMem
      | cons mP ms1 =>
        cases mP with
        | int pv =>
          cases hMs1 : ms1 with
          | nil => rw [hM1, hMs1] at hPrecMem; exact False.elim hPrecMem
          | cons valMem msTail =>
            rw [hM1, hMs1] at hPrecMem hVa1 hFinEq hOutEq hSub1
            obtain ⟨hHasP, hPvEq, hVa2⟩ :=
              (vaFpSlotsMatch_cons_int vc gr1 vr1 stk1 pv (valMem :: msTail)).1 hVa1
            have hPBytes : s.prec.toBytes = [0x2e#8, 0x2a#8] := by rw [hSp]; rfl
            have hPLen : s.prec.toBytes.length = 2 := by rw [hPBytes]; rfl
            have hOffP0 : offP < allFmtZ.length := by omega
            have hOffP1 : offP + 1 < allFmtZ.length := by omega
            have hOffP2 : offP + 2 < allFmtZ.length := by omega
            have hDot : allFmtZ[offP]'hOffP0 = 0x2e#8 :=
              fmtSlice_getElem_at (by rw [hPBytes] at hDropP0; exact hDropP0)
                (by decide : 0 < ([0x2e#8, 0x2a#8] : List (BitVec 8)).length)
                (by simp : offP = offP + ([] : List (BitVec 8)).length + 0)
            have hStar : allFmtZ[offP + 1]'hOffP1 = 0x2a#8 :=
              fmtSlice_getElem_at (by rw [hPBytes] at hDropP0; exact hDropP0)
                (by decide : 1 < ([0x2e#8, 0x2a#8] : List (BitVec 8)).length)
                (by simp : offP + 1 = offP + ([] : List (BitVec 8)).length + 1)
            have hNextP : allFmtZ[offP + 2]'hOffP2 = stopP :=
              fmtSlice_getElem_at hDropP hAfterPrecPos (by simp [hPBytes])
            have hNotPosP : isAsciiDigit stopP →
                ∃ h3 : offP + 3 < allFmtZ.length, allFmtZ[offP + 3]'h3 ≠ 0x24#8 :=
              fun hD => absurd hD hStopPProps.1
            unfold CoreFrameLoop
            refine Entails.trans (by sep_perm : _ ⊢
                CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
                ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own gr1 vr1 stk1 ∗
                (sc.fileOwn true acc ∗ printfCoreFpRodataMem symAddr ∗
                 ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
                 ptsToUninit (ab 0 + 384#64) 8 ∗ fmtArgsMem allMems ∗ F)) ?_
            refine core_fp_parse_star_prec_ok hFNe hHasP hPvEq hFmtLen
              hOffP0 hDot hOffP1 hStar hOffP2 hNextP hNotPosP ?_
            dsimp only
            have hOffLEq : offP + 2 = offL := by simp [offL, hPBytes]
            rw [hOffLEq]
            have ⟨_, hPrecMatch, _, hPrecToInt⟩ := starPrec_props pv
            let precOpt := if (pv.truncate 32).msb then none else some (pv.truncate 32).toNat
            refine Entails.trans (by unfold CoreFrameLoop; sep_perm)
              (hFromB77 precOpt (!(pv.truncate 32).msb) (pv.truncate 32) valMem
                (vaFpNextIntGrIdx vc.gprSlots.length gr1) vr1
                (vaFpNextIntStkIdx vc.gprSlots.length gr1 stk1) msTail
                hPrecMatch hPrecMem (hSubMems valMem (hSub1 valMem (by simp))) hVa2
                (hOutEq precOpt valMem ⟨hPrecToInt, rfl⟩)
                (by simpa [vaFpFinalIdx, vaFpAdvance, vaFpNextGrIdx, vaFpNextVrIdx, vaFpNextStkIdx] using hFinEq))
        | str _ _ _ _ | nullStr | f64 _ | f128 _ =>
          rw [hM1] at hPrecMem; exact False.elim hPrecMem
  -- 4b. Width parsing (`b26 → b52`): fixed/none vs `*`
  have hBeqPct : (s.conv == .percent) = false := beq_false_of_ne hNotPct
  cases hSw : s.width with
  | none =>
    have hWBytes : s.width.toBytes = [] := by rw [hSw]; rfl
    have hWRange : offW + FmtWidth.none.toBytes.length < allFmtZ.length := by
      have : s.width.toBytes.length = FmtWidth.none.toBytes.length := by rw [hSw]
      omega
    have hStopWEq : allFmtZ[offW + FmtWidth.none.toBytes.length]'hWRange = stopW :=
      fmtSlice_getElem_at (by rw [hSw] at hDropW; exact hDropW) hAfterWidthPos (by simp)
    have hFirstW : match FmtWidth.none.toBytes with | [] => stopF = stopW | b :: _ => stopF = b := by
      show stopF = stopW
      simp only [stopF, stopW, afterFlags, afterWidth, hWBytes, List.nil_append]
    refine core_parse_fixed_width_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (width := .none) (by intro h; cases h) trivial hFmtLen hStopWProps hWRange
      (fun i hi => fmtSlice_getElem_at (by rw [hSw] at hDropW0; exact hDropW0) hi (by simp [offW, offF]))
      hStopWEq hFirstW ?_
    have hOffPEq : off + 1 + s.flags.toBytes.length + FmtWidth.none.toBytes.length = offP := by
      simp [offP, offW, offF, hSw]
    rw [hOffPEq]
    have hPrecMem : FmtSpecFpPrecMemValid s curMems := by
      unfold FmtSpecFpMemValid at hMemValid
      cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSw] at hMemValid; exact hMemValid)
    refine hFromB52 s.flags 0 grIdx vrIdx stkIdx curMems (by decide) hPrecMem
      (fun _ hm => hm) hVaMatch ?_ ?_
    · intro prec valMem hMatch
      unfold fmtSpecConsume
      simp only [hBeqPct, Bool.false_eq_true, ↓reduceIte, hSw]
      cases hSp : s.prec <;> rw [hSp] at hMatch
      · cases hCm : curMems with
        | nil => rw [hCm] at hMatch; exact False.elim hMatch
        | cons v0 vt =>
          rw [hCm] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
      · cases hCm : curMems with
        | nil => rw [hCm] at hMatch; exact False.elim hMatch
        | cons v0 vt =>
          rw [hCm] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
      · cases hCm : curMems with
        | nil => rw [hCm] at hMatch; exact False.elim hMatch
        | cons mP ms1 =>
          cases mP with
          | int pv =>
            cases hMs1 : ms1 with
            | nil => rw [hCm, hMs1] at hMatch; exact False.elim hMatch
            | cons v0 vt =>
              rw [hCm, hMs1] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch
              simp only [List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg, FmtArg.asInt64]
              split <;> simp_all
          | _ => rw [hCm] at hMatch; exact False.elim hMatch
    · have hArg := fmtSpec_argCount_nonPct s hNotPct
      rw [hSw] at hArg; simp [hArg]
  | fixed wNat =>
    have hWLt : wNat < 2 ^ 31 := by
      unfold FmtSpecSyntaxValid at hSynS
      cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSw] at hSynS; exact hSynS.2.1)
    have hWRange : offW + (FmtWidth.fixed wNat).toBytes.length < allFmtZ.length := by
      have : s.width.toBytes.length = (FmtWidth.fixed wNat).toBytes.length := by rw [hSw]
      omega
    have hStopWEq : allFmtZ[offW + (FmtWidth.fixed wNat).toBytes.length]'hWRange = stopW :=
      fmtSlice_getElem_at (by rw [hSw] at hDropW; exact hDropW) hAfterWidthPos (by simp)
    have hFirstW : match (FmtWidth.fixed wNat).toBytes with | [] => stopF = stopW | b :: _ => stopF = b := by
      cases hWb : (FmtWidth.fixed wNat).toBytes with
      | nil => simp only [stopF, stopW, afterFlags, afterWidth, hSw, hWb, List.nil_append]
      | cons b tl =>
        simp only [stopF, afterFlags, hSw, hWb, List.cons_append, List.getElem_cons_zero]
    refine core_parse_fixed_width_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
      (width := .fixed wNat) (by intro h; cases h) hWLt hFmtLen hStopWProps hWRange
      (fun i hi => fmtSlice_getElem_at (by rw [hSw] at hDropW0; exact hDropW0) hi (by simp [offW, offF]))
      hStopWEq hFirstW ?_
    have hOffPEq : off + 1 + s.flags.toBytes.length + (FmtWidth.fixed wNat).toBytes.length = offP := by
      simp [offP, offW, offF, hSw]
    rw [hOffPEq]
    have hPrecMem : FmtSpecFpPrecMemValid s curMems := by
      unfold FmtSpecFpMemValid at hMemValid
      cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSw] at hMemValid; exact hMemValid)
    refine hFromB52 s.flags wNat grIdx vrIdx stkIdx curMems hWLt hPrecMem
      (fun _ hm => hm) hVaMatch ?_ ?_
    · intro prec valMem hMatch
      unfold fmtSpecConsume
      simp only [hBeqPct, Bool.false_eq_true, ↓reduceIte, hSw]
      cases hSp : s.prec <;> rw [hSp] at hMatch
      · cases hCm : curMems with
        | nil => rw [hCm] at hMatch; exact False.elim hMatch
        | cons v0 vt =>
          rw [hCm] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
      · cases hCm : curMems with
        | nil => rw [hCm] at hMatch; exact False.elim hMatch
        | cons v0 vt =>
          rw [hCm] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
      · cases hCm : curMems with
        | nil => rw [hCm] at hMatch; exact False.elim hMatch
        | cons mP ms1 =>
          cases mP with
          | int pv =>
            cases hMs1 : ms1 with
            | nil => rw [hCm, hMs1] at hMatch; exact False.elim hMatch
            | cons v0 vt =>
              rw [hCm, hMs1] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch
              simp only [List.map_cons, List.headD_cons, List.tail_cons, FmtArgMem.toArg, FmtArg.asInt64]
              split <;> simp_all
          | _ => rw [hCm] at hMatch; exact False.elim hMatch
    · have hArg := fmtSpec_argCount_nonPct s hNotPct
      rw [hSw] at hArg; simp [hArg]
  | star =>
    unfold FmtSpecFpMemValid at hMemValid
    cases hCm : curMems with
    | nil =>
      rw [hCm] at hMemValid
      cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSw] at hMemValid; exact False.elim hMemValid)
    | cons mW mems1 =>
      cases mW with
      | int wv =>
        rw [hCm] at hMemValid hVaMatch
        have ⟨hNotMin, hPrecMem⟩ : wv.truncate 32 ≠ 0x80000000#32 ∧ FmtSpecFpPrecMemValid s mems1 := by
          cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSw] at hMemValid; exact hMemValid)
        obtain ⟨hHasW, hWvEq, hVa1⟩ := (vaFpSlotsMatch_cons_int vc grIdx vrIdx stkIdx wv mems1).1 hVaMatch
        have hWBytes : s.width.toBytes = [0x2a#8] := by rw [hSw]; rfl
        have hStopFStar : stopF = 0x2a#8 := by
          simp [stopF, afterFlags, hWBytes]
        have hOffW1 : offW + 1 < allFmtZ.length := by omega
        have hNextW : allFmtZ[offW + 1]'hOffW1 = stopW :=
          fmtSlice_getElem_at hDropW hAfterWidthPos (by simp [hWBytes])
        have hNotPosW : isAsciiDigit stopW →
            ∃ h2 : offW + 2 < allFmtZ.length, allFmtZ[offW + 2]'h2 ≠ 0x24#8 :=
          fun hD => absurd hD hStopWProps.1
        rw [hStopFStar]
        unfold CoreFrameLoop
        refine Entails.trans (by sep_perm : _ ⊢
            CoreFrameStatic ab vc.apAddr nlArgAddr nlTypeAddr ∗
            ptsTo fmtAddr fmtDq allFmtZ ∗ vc.own grIdx vrIdx stkIdx ∗
            (sc.fileOwn true acc ∗ printfCoreFpRodataMem symAddr ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗ fmtArgsMem allMems ∗ F)) ?_
        refine core_fp_parse_star_width_ok hFNe hNotMin hHasW hWvEq hFmtLen
          hOffW1 hNextW hNotPosW ?_
        dsimp only
        have hOffPEq : offW + 1 = offP := by simp [offP, hWBytes]
        rw [hOffPEq]
        let wi := (wv.truncate 32).toInt
        let fl1 := if wi < 0 then { s.flags with leftAdj := true } else s.flags
        let wNat := if wi < 0 then wi.natAbs else wi.toNat
        refine Entails.trans (by unfold CoreFrameLoop; sep_perm)
          (hFromB52 fl1 wNat
            (vaFpNextIntGrIdx vc.gprSlots.length grIdx) vrIdx
            (vaFpNextIntStkIdx vc.gprSlots.length grIdx stkIdx) mems1
            (starWidth_lt_2p31 wv hNotMin) hPrecMem
            (fun m hm => by rw [hCm]; exact List.mem_cons_of_mem _ hm) hVa1 ?_ ?_)
        · intro prec valMem hMatch
          unfold fmtSpecConsume
          have hWvArg : (FmtArgMem.int wv).toArg.asInt64 = wv := rfl
          simp only [hBeqPct, Bool.false_eq_true, ↓reduceIte, hSw, hCm, List.map_cons,
            List.headD_cons, List.tail_cons, hWvArg]
          by_cases hNegW : (wv.truncate 32).toInt < 0
          · simp only [hNegW, ↓reduceIte, fl1, wNat, wi]
            cases hSp : s.prec <;> rw [hSp] at hMatch
            · cases hM1 : mems1 with
              | nil => rw [hM1] at hMatch; exact False.elim hMatch
              | cons v0 vt =>
                rw [hM1] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
            · cases hM1 : mems1 with
              | nil => rw [hM1] at hMatch; exact False.elim hMatch
              | cons v0 vt =>
                rw [hM1] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
            · cases hM1 : mems1 with
              | nil => rw [hM1] at hMatch; exact False.elim hMatch
              | cons mP ms2 =>
                cases mP with
                | int pv =>
                  cases hMs2 : ms2 with
                  | nil => rw [hM1, hMs2] at hMatch; exact False.elim hMatch
                  | cons v0 vt =>
                    rw [hM1, hMs2] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch
                    have hPvArg : (FmtArgMem.int pv).toArg.asInt64 = pv := rfl
                    simp only [List.map_cons, List.headD_cons, List.tail_cons, hPvArg]
                    split <;> simp_all
                | _ => rw [hM1] at hMatch; exact False.elim hMatch
          · simp only [hNegW, ↓reduceIte, fl1, wNat, wi]
            cases hSp : s.prec <;> rw [hSp] at hMatch
            · cases hM1 : mems1 with
              | nil => rw [hM1] at hMatch; exact False.elim hMatch
              | cons v0 vt =>
                rw [hM1] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
            · cases hM1 : mems1 with
              | nil => rw [hM1] at hMatch; exact False.elim hMatch
              | cons v0 vt =>
                rw [hM1] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch; simp
            · cases hM1 : mems1 with
              | nil => rw [hM1] at hMatch; exact False.elim hMatch
              | cons mP ms2 =>
                cases mP with
                | int pv =>
                  cases hMs2 : ms2 with
                  | nil => rw [hM1, hMs2] at hMatch; exact False.elim hMatch
                  | cons v0 vt =>
                    rw [hM1, hMs2] at hMatch; obtain ⟨rfl, rfl⟩ := hMatch
                    have hPvArg : (FmtArgMem.int pv).toArg.asInt64 = pv := rfl
                    simp only [List.map_cons, List.headD_cons, List.tail_cons, hPvArg]
                    split <;> simp_all
                | _ => rw [hM1] at hMatch; exact False.elim hMatch
        · have hArg := fmtSpec_argCount_nonPct s hNotPct
          rw [hSw] at hArg
          have hArg' : s.argCount = ((match s.prec with | .star => 1 | _ => 0) + 1) + 1 := by
            cases hSp : s.prec <;> simp [hArg, hSp]
          rw [hCm, hArg', List.take_succ_cons]
          rfl
      | str _ _ _ _ | nullStr | f64 _ | f128 _ =>
        rw [hCm] at hMemValid
        cases hc : s.conv <;> first | exact absurd hc hNotPct | (rw [hc, hSw] at hMemValid; exact False.elim hMemValid)

/-- Full Pass-2 main-loop induction over arbitrary mixed integer + string + char + decimal-float
    `items` from `bLoop` to function exit, reclaiming `allocaRes`. -/
private theorem core_fp_loop_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {callerPost : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac}
    {allFmtZ : List (BitVec 8)} {allMems : List FmtArgMem} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hLStr1 : symAddr symLStr1 = symAddr symLStr + 1#64)
    (hFNe : sc.fAddr ≠ 0#64)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64) :
    ∀ (n : Nat) (items : List FmtItem) (curMems : List FmtArgMem)
      (cnt lPrev off grIdx vrIdx stkIdx : Nat) (acc : List (BitVec 8)) (v8 : BitVec 128),
      items.length ≤ n →
      v8.truncate 64 = 0x41b0000000000000#64 →
      FmtItemsSyntaxValid items →
      FmtItemsFpMemValid items curMems →
      curMems.length = fmtItemsArgCount items →
      (∀ m ∈ curMems, m ∈ allMems) →
      VaFpSlotsMatch vc grIdx vrIdx stkIdx curMems →
      allFmtZ.drop off = fmtItemsFmtBytesZ items →
      cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length < 2 ^ 31 →
      (let out := fmtItemsBytes items (curMems.map FmtArgMem.toArg)
       let fin := vaFpFinalIdx vc grIdx vrIdx stkIdx curMems
       (ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true (acc ++ out) ∗
        vc.own fin.1 fin.2.1 fin.2.2 ∗ fmtArgsMem allMems ∗ F) ⊢
       callerPost [Val.int .w64 (BitVec.ofNat 64 (cnt + lPrev + out.length))]) →
      (CoreFpLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
        acc grIdx vrIdx stkIdx allMems ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab
        (fun rets => |==> (allocaRes zigPrintfCore_l2.allocas ab ∗ callerPost rets))
        bLoop (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev (ab 0 + 7856#64) v8)
| n, items, curMems, cnt, lPrev, off, grIdx, vrIdx, stkIdx, acc, v8,
  hLenLe, hV8, hSyn, hMemV, hMemsLen, hSubMems, hVaMatch, hDrop, hNoOvf, hPost => by
  have hFmtLen : allFmtZ.length ≤ 2 ^ 64 := by omega
  cases hRun : peelLitPctRun items with
  | mk litBs p =>
    cases p with
    | mk pctCount rest =>
      have hProps := peelLitPctRun_props items hSyn
      rw [hRun] at hProps
      dsimp only at hProps
      obtain ⟨hLitValid, hFmtEq, hBytesEq, hArgEq, hSynRest, _, hRestLtFn, hZeroShape, _⟩ := hProps
      have hMemVRestFn : FmtItemsFpMemValid rest curMems := by
        have hAux : ∀ (xs : List FmtItem) (ms : List FmtArgMem),
            FmtItemsFpMemValid xs ms → FmtItemsFpMemValid (peelLitPctRun xs).2.2 ms := by
          intro xs ms hM
          have hL : ∀ ys, FmtItemsFpMemValid ys ms → FmtItemsFpMemValid (peelLeadingLits ys).2 ms := by
            intro ys hMy; induction ys with
            | nil => exact hMy
            | cons y ys' ihy =>
              cases y with
              | lit _ => exact ihy hMy
              | spec _ => exact hMy
          have hP : ∀ ys, FmtItemsFpMemValid ys ms → FmtItemsFpMemValid (peelLeadingPcts ys).2 ms := by
            intro ys hMy; induction ys with
            | nil => exact hMy
            | cons y ys' ihy =>
              cases y with
              | lit bs' =>
                cases bs' with
                | nil => exact ihy hMy
                | cons _ _ => exact hMy
              | spec s' =>
                by_cases hp : s'.conv = .percent
                · simp only [peelLeadingPcts, hp, ↓reduceIte]
                  have hArg0 : s'.argCount = 0 := by simp [FmtSpec.argCount, hp]
                  simp only [FmtItemsFpMemValid, hArg0, List.drop_zero] at hMy
                  exact ihy hMy.2
                · simp only [peelLeadingPcts, hp, ↓reduceIte]; exact hMy
          exact hP _ (hL _ hM)
        have hR := hAux items curMems hMemV
        rw [hRun] at hR; exact hR
      by_cases hPos : 0 < litBs.length + pctCount
      · -- Non-empty literal / `%%` run
        have hOutEq : fmtItemsBytes items (curMems.map FmtArgMem.toArg) =
            (litBs ++ List.replicate pctCount 0x25#8) ++
              fmtItemsBytes rest (curMems.map FmtArgMem.toArg) := by
          rw [hBytesEq (curMems.map FmtArgMem.toArg), List.append_assoc]
        have hChunkLen : (litBs ++ List.replicate pctCount 0x25#8).length = litBs.length + pctCount := by
          simp
        have hNoOvf1 : cnt + lPrev < 2 ^ 31 := by omega
        have hNoOvf2 : cnt + lPrev + (litBs.length + pctCount) < 2 ^ 31 := by
          rw [hOutEq, List.length_append, hChunkLen] at hNoOvf; omega
        unfold CoreFpLoopState
        refine Entails.trans (by sep_perm : _ ⊢
            ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
            (printfCoreFpRodataMem symAddr ∗ CoreFrameLoop ab vc.apAddr nlArgAddr nlTypeAddr ∗
             vc.own grIdx vrIdx stkIdx ∗ fmtArgsMem allMems ∗ F)) ?_
        refine core_lit_run_step_any_ok (ext := printfCoreFpEnvCtx symAddr sc vc)
          hFNe (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc _ _ _ _ _)
          hRun hSyn hDrop hPos hNoOvf1 hNoOvf2 hFmtVa ?_
        intro v8' hV8'
        have hV8'' : v8'.truncate 64 = 0x41b0000000000000#64 := hV8'.trans hV8
        have hRestLt : rest.length < items.length := hRestLtFn hPos
        have hDropRest : allFmtZ.drop (off + litBs.length + 2 * pctCount) = fmtItemsFmtBytesZ rest := by
          have hD := list_drop_add_of_drop_append (pref := litBs ++ List.replicate (2 * pctCount) 0x25#8)
            (by rw [hDrop, hFmtEq, List.append_assoc])
          simpa [Nat.add_assoc] using hD
        cases n with
        | zero => omega
        | succ n' =>
          refine Entails.trans ?_
            (core_fp_loop_ok (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
              (fmtDq := fmtDq) (F := F) hAb hLStr1 hFNe hFmtVa n' rest curMems
              (cnt + lPrev) (litBs.length + pctCount) (off + litBs.length + 2 * pctCount)
              grIdx vrIdx stkIdx (acc ++ (litBs ++ List.replicate pctCount 0x25#8)) v8'
              (by omega) hV8'' hSynRest hMemVRestFn (by rw [← hArgEq]; exact hMemsLen)
              hSubMems hVaMatch hDropRest
              (by rw [hOutEq, List.length_append, hChunkLen] at hNoOvf; omega) ?_)
          · unfold CoreFpLoopState; sep_perm
          · dsimp only at hPost ⊢
            have hAccEq : acc ++ fmtItemsBytes items (curMems.map FmtArgMem.toArg) =
                (acc ++ (litBs ++ List.replicate pctCount 0x25#8)) ++
                  fmtItemsBytes rest (curMems.map FmtArgMem.toArg) := by
              rw [hOutEq, ← List.append_assoc]
            have hLenEq : cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length =
                cnt + lPrev + (litBs.length + pctCount) +
                  (fmtItemsBytes rest (curMems.map FmtArgMem.toArg)).length := by
              rw [hOutEq, List.length_append, hChunkLen]; omega
            rw [hAccEq, hLenEq] at hPost
            exact hPost
      · -- `litBs = []` and `pctCount = 0`
        have hZero : litBs.length + pctCount = 0 := by omega
        have hShape := hZeroShape hZero
        have hLit0 : litBs = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hPct0 : pctCount = 0 := by omega
        subst hLit0; subst hPct0
        have hDropRest : allFmtZ.drop off = fmtItemsFmtBytesZ rest := by
          simpa using hDrop.trans hFmtEq
        have hOutEq : fmtItemsBytes items (curMems.map FmtArgMem.toArg) =
            fmtItemsBytes rest (curMems.map FmtArgMem.toArg) := by
          simpa using hBytesEq (curMems.map FmtArgMem.toArg)
        rcases hShape with hRest | ⟨s, rest', hRest, hNotPct⟩
        · have hOffLt : off < allFmtZ.length := by
            have hL := congrArg List.length hDropRest
            simp [hRest, fmtItemsFmtBytesZ, fmtItemsFmtBytes] at hL
            omega
          have hNul : allFmtZ[off]'hOffLt = 0#8 := by
            have hEq := fmtSlice_getElem_at (pref := []) (mid := [0#8]) (suff := [])
              (by simpa [hRest, fmtItemsFmtBytesZ, fmtItemsFmtBytes] using hDropRest)
              (by decide : 0 < ([0#8] : List (BitVec 8)).length)
              (by simp : off = off + ([] : List (BitVec 8)).length + 0)
            exact hEq
          have hMemsNil : curMems = [] := List.eq_nil_of_length_eq_zero (by
            rw [hMemsLen, hArgEq, hRest]; rfl)
          subst hMemsNil
          have hOutNil : fmtItemsBytes items ([] : List FmtArg) = [] := by
            simpa [hRest, fmtItemsBytes] using hOutEq
          refine core_fp_exit_ok hFNe (by omega) hOffLt hFmtLen hNul ?_
          dsimp only at hPost
          simp only [List.map_nil, hOutNil, List.append_nil, List.length_nil, Nat.add_zero,
            vaFpFinalIdx_nil] at hPost
          exact hPost
        · have hMemVRest : FmtItemsFpMemValid (.spec s :: rest') curMems := by
            rw [← hRest]; exact hMemVRestFn
          have ⟨hMemS, hMemRest'⟩ := hMemVRest
          have hSynSpecRest : FmtItemsSyntaxValid (.spec s :: rest') := by rw [← hRest]; exact hSynRest
          have hOutSpec : fmtItemsBytes items (curMems.map FmtArgMem.toArg) =
              (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 ++
                fmtItemsBytes rest' ((curMems.drop s.argCount).map FmtArgMem.toArg) := by
            rw [hOutEq, hRest, fmtItemsBytes_spec, List.map_drop]
          have hNoOvf1 : cnt + lPrev < 2 ^ 31 := by omega
          have hNoOvf2 : cnt + lPrev + (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1.length < 2 ^ 31 := by
            rw [hOutSpec, List.length_append] at hNoOvf; omega
          refine core_fp_spec_step_ok hAb hLStr1 hV8 hFNe hNotPct hSynSpecRest hMemS hSubMems
            hVaMatch (by rw [← hRest]; exact hDropRest) hNoOvf1 hNoOvf2 hFmtVa ?_
          intro v8' hV8'
          dsimp only
          have hSplit : curMems = curMems.take s.argCount ++ curMems.drop s.argCount :=
            (List.take_append_drop s.argCount curMems).symm
          have hVaApp := (vaFpSlotsMatch_append vc grIdx vrIdx stkIdx
            (curMems.take s.argCount) (curMems.drop s.argCount)).1 (hSplit ▸ hVaMatch)
          have hFinApp :
              vaFpFinalIdx vc grIdx vrIdx stkIdx curMems =
                let fin := vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)
                vaFpFinalIdx vc fin.1 fin.2.1 fin.2.2 (curMems.drop s.argCount) := by
            have h := vaFpFinalIdx_append vc grIdx vrIdx stkIdx
              (curMems.take s.argCount) (curMems.drop s.argCount)
            rwa [← hSplit] at h
          have hRest'Lt : rest'.length < items.length := by
            have hLe : rest.length ≤ items.length := by
              have hPeelL : ∀ xs, (peelLeadingLits xs).2.length ≤ xs.length := by
                intro xs; induction xs with
                | nil => simp [peelLeadingLits]
                | cons y ys ihy => cases y with | lit _ => simp [peelLeadingLits]; omega | spec _ => simp [peelLeadingLits]
              have hPeelP : ∀ xs, (peelLeadingPcts xs).2.length ≤ xs.length := by
                intro xs; induction xs with
                | nil => simp [peelLeadingPcts]
                | cons y ys ihy =>
                  cases y with
                  | lit bs' => cases bs' with | nil => simp [peelLeadingPcts]; omega | cons _ _ => simp [peelLeadingPcts]
                  | spec s' => by_cases hp : s'.conv = .percent <;> (simp [peelLeadingPcts, hp]; try omega)
              have hR : rest = (peelLeadingPcts (peelLeadingLits items).2).2 := by
                have := congrArg (fun x => x.2.2) hRun; simpa [peelLitPctRun] using this.symm
              rw [hR]; exact Nat.le_trans (hPeelP _) (hPeelL _)
            rw [hRest] at hLe; simp at hLe; omega
          have hDropAfter : allFmtZ.drop (off + s.toBytes.length) = fmtItemsFmtBytesZ rest' := by
            have hD := list_drop_add_of_drop_append (pref := s.toBytes)
              (by rw [hDropRest, hRest, fmtItemsFmtBytesZ_spec])
            exact hD
          have hSynRest' : FmtItemsSyntaxValid rest' :=
            fun it hit => hSynSpecRest it (List.mem_cons_of_mem _ hit)
          have hDropLen : (curMems.drop s.argCount).length = fmtItemsArgCount rest' := by
            rw [List.length_drop, hMemsLen, hArgEq, hRest]
            simp [fmtItemsArgCount, FmtItem.argCount]
          cases n with
          | zero => omega
          | succ n' =>
            refine core_fp_loop_ok hAb hLStr1 hFNe hFmtVa n' rest' (curMems.drop s.argCount)
              (cnt + lPrev) (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1.length
              (off + s.toBytes.length)
              (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).1
              (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.1
              (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.2
              (acc ++ (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1) v8'
              (by omega) hV8' hSynRest' hMemRest' hDropLen
              (fun m hm => hSubMems m (List.mem_of_mem_drop hm))
              hVaApp.2 hDropAfter
              (by rw [hOutSpec, List.length_append] at hNoOvf; omega) ?_
            dsimp only at hPost ⊢
            have hFinApp' :
                vaFpFinalIdx vc grIdx vrIdx stkIdx curMems =
                  vaFpFinalIdx vc
                    (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).1
                    (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.1
                    (vaFpFinalIdx vc grIdx vrIdx stkIdx (curMems.take s.argCount)).2.2
                    (curMems.drop s.argCount) := hFinApp
            have hAccEq : acc ++ fmtItemsBytes items (curMems.map FmtArgMem.toArg) =
                (acc ++ (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1) ++
                  fmtItemsBytes rest' ((curMems.drop s.argCount).map FmtArgMem.toArg) := by
              rw [hOutSpec, ← List.append_assoc]
            have hLenEq : cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length =
                cnt + lPrev + (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1.length +
                  (fmtItemsBytes rest' ((curMems.drop s.argCount).map FmtArgMem.toArg)).length := by
              rw [hOutSpec, List.length_append]; omega
            rw [hFinApp', hAccEq, hLenEq] at hPost
            exact hPost

/-- Raw Pass-2 mixed integer + string + decimal-float `AbiCallOk` proof for Zig 0.17.1 / musl 1.2.5
    `printf_core` (`zigPrintfCoreAtom`), parameterized directly on `printfCoreFpRodataMem`. -/
public theorem zig_printf_core_pass2_fp_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hRodata : ctx ⊢ printfCoreFpRodataMem (printfCoreSymAddr pl))
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none)
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hCallees : PrintfCoreFpCallees onExit ctx (printfCoreSymAddr pl) sc vc)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtomId) ctx
      (zigPrintfCorePass2FpSpec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq
        grIdx0 vrIdx0 stkIdx0 items mems acc) .sysv := by
  let ext := printfCoreFpEnvCtx (printfCoreSymAddr pl) sc vc
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [a0, a1, a2, a3, a4] =>
          match a0, a1, a2, a3, a4 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4 =>
            let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
            ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ x1 = fmtAddr ∧ x2 = vc.apAddr ∧
              x3 = nlArgAddr ∧ x4 = nlTypeAddr ∧
              FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
              fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
            ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
            vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems
          | _, _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
          let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
          let fin := vaFpFinalIdx vc grIdx0 vrIdx0 stkIdx0 mems
          ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true (acc ++ out) ∗
          vc.own fin.1 fin.2.1 fin.2.2 ∗ fmtArgsMem mems
        | _ => ⌜False⌝ }
  have hLinked := arm64ProgLinked_printfCoreFp hCode hTab hVen hCallees
  have hCc : ext.callConvs.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := rfl
  have hSig : callConvToCallSig? (aapcs64CallConv 5 1 0 0 false) (printfCoreFpStackOf symPrintfCore) .sysv =
      some (CallSig.c 5 1 zigPrintfCoreStackNeed .sysv) := rfl
  have hFalse : ∀ {Q : SepProp}, (ctx ∗ ⌜False⌝) ⊢ Q := fun {_} =>
    Entails.trans (by sep_perm : (ctx ∗ ⌜False⌝) ⊢ ⌜False⌝ ∗ ctx) (pure_sepConj_elim_left False.elim)
  have hRaw := abiCallOk_of_wpProgCall_ctx (tp := 0#64) (spec := v4Spec) hLinked hCc hSig fun args => by
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩
    all_goals try (change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse)
    cases a0 with
    | int w0 x0 =>
      cases w0 <;> try (change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse)
      cases a1 with
      | int w1 x1 =>
        cases w1 <;> try (change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse)
        cases a2 with
        | int w2 x2 =>
          cases w2 <;> try (change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse)
          cases a3 with
          | int w3 x3 =>
            cases w3 <;> try (change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse)
            cases a4 with
            | int w4 x4 =>
              cases w4 <;> try (change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse)
              dsimp only [v4Spec]
              refine Entails.trans (by sep_perm : _ ⊢
                  ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ x1 = fmtAddr ∧ x2 = vc.apAddr ∧
                    x3 = nlArgAddr ∧ x4 = nlTypeAddr ∧
                    FmtItemsFpValid items mems ∧ VaFpSlotsMatch vc grIdx0 vrIdx0 stkIdx0 mems ∧
                    fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
                    (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length < 2 ^ 31⌝ ∗
                  (ctx ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
                   vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems)) ?_
              refine pure_sepConj_elim_left fun ⟨hx0, hFNe, hx1, hx2, hx3, hx4, hValid, hVa, hFmtVa, hOutLt⟩ => ?_
              rw [hx0, hx1, hx2, hx3, hx4]
              refine wpProgCall_enter (A := arm64V4Arch) (P := printfCoreProg) (sym := symPrintfCore) (cc := 0) rfl rfl fun ab hAb => ?_
              dsimp only [midAllocaRes_arm64_eq]
              rw [midAllocaRes_arm64_eq]
              refine Entails.trans (sepConj_mono (sepConj_mono hRodata (Entails.refl _)) (Entails.refl _)) ?_
              refine Entails.trans (by sep_perm : _ ⊢
                  allocaRes zigPrintfCore_l2.allocas ab ∗
                  printfCoreFpRodataMem (printfCoreSymAddr pl) ∗
                  ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
                  vc.own grIdx0 vrIdx0 stkIdx0 ∗ fmtArgsMem mems ∗ emp) ?_
              refine core_fp_entry_ok ?_
              have hDrop0 : (fmtItemsFmtBytesZ items).drop 0 = fmtItemsFmtBytesZ items := rfl
              have hAdd0 : fmtAddr + BitVec.ofNat 64 0 = fmtAddr := by simp
              have hLoop := core_fp_loop_ok (onExit := onExit) (symAddr := printfCoreSymAddr pl)
                (sc := sc) (vc := vc) (ab := ab)
                (callerPost := fun rets => v4Spec.post [Val.int .w64 sc.fAddr, Val.int .w64 fmtAddr,
                  Val.int .w64 vc.apAddr, Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr] rets)
                (fmtAddr := fmtAddr) (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
                (fmtDq := fmtDq) (allFmtZ := fmtItemsFmtBytesZ items) (allMems := mems) (F := emp)
                hAb rfl hFNe hFmtVa items.length items mems 0 0 0 grIdx0 vrIdx0 stkIdx0 acc coreInitV8
                (Nat.le_refl _) coreInitV8_truncate64 hValid.1 hValid.2.1 hValid.2.2.1
                (fun _ hm => hm) hVa hDrop0 (by simpa using hOutLt) ?_
              · rw [hAdd0] at hLoop
                exact hLoop
              · dsimp only [v4Spec]
                simp only [Nat.zero_add]
                refine pure_sepConj_intro_left trivial ?_
                sep_perm
            | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse
          | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse
        | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse
      | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse
    | _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact hFalse
  exact hRaw

/-- End-to-end Pass-2 mixed integer + string + char + decimal-float `AbiCallOk` theorem for
    Zig 0.17.1 / musl 1.2.5 `printf_core` (`zigPrintfCoreAtom`). -/
public theorem zig_printf_core_pass2_fp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none)
    (hRo : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hCallees : PrintfCoreFpCallees onExit ctx (printfCoreSymAddr pl) sc vc)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtomId) ctx
      (zigPrintfCorePass2FpSpec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq
        grIdx0 vrIdx0 stkIdx0 items mems acc) .sysv := by
  have hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl :=
    Entails.trans hRo (zigSnprintfCtx_printfCoreTab pl)
  have hRodata : ctx ⊢ printfCoreFpRodataMem (printfCoreSymAddr pl) := by
    have hDup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.refl _
    exact Entails.trans hDup
      (Entails.trans (sepConj_mono hRo hFloatRo) (printfCoreFpRodataMem_of_ctx pl))
  exact zig_printf_core_pass2_fp_raw_ok hCode hTab hRodata hVen sc vc hCallees
    fmtAddr nlArgAddr nlTypeAddr fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc

end VerifiedLibraries.Musl.Snprintf.Zig
