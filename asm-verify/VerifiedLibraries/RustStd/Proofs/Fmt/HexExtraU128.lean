/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.HexFmt
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtNumParam
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
public import VerifiedLibraries.RustStd.Proofs.Fmt.HexExtra
public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Fmt.U128LowerHexDecomp
import VerifiedLibraries.RustStd.Generated.Fmt.U128UpperHexDecomp

/-!
# Concrete `core::fmt::num` Hexadecimal Formatters (`u128`)

Placement-generic ProofLib V5 (`MidProg`) specifications for:
- `<u128 as core::fmt::LowerHex>::fmt` (`_RNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmt`)
- `<u128 as core::fmt::UpperHex>::fmt` (`_RNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmt`)

Each formatter exports both a parametric `AbiCallOk` theorem over `padIntegralParamSpec`
and a closed `@[fn_spec]` theorem discharging `Formatter::pad_integral` via
`pad_integral_any_prefix_sym_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Fmt.U128LowerHexDecomp
open VerifiedLibraries.RustStd.Generated.Fmt.U128UpperHexDecomp

/-! ## Public `AbiSpec` Definitions (Parametric & Unpadded) -/

public section

/-- Parametric AAPCS64 contract for `<u128 as core::fmt::{LowerHex,UpperHex}>::fmt`. -/
@[expose] def fmtHex128ParamSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 128) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 48 + padStack
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
    ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 8 = retBool⌝ ∗
    ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt

#derive_abi_frames fmtHex128ParamSpec

/-- Unpadded non-alternate AAPCS64 contract for `<u128 as core::fmt::LowerHex>::fmt`. -/
@[expose] def lowerHexU128Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 48 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatLowerHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames lowerHexU128Spec

/-- Unpadded non-alternate AAPCS64 contract for `<u128 as core::fmt::UpperHex>::fmt`. -/
@[expose] def upperHexU128Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 48 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames upperHexU128Spec

end

/-! ## Private V5 Helpers for 128-bit Hex Nibble Loop -/

private abbrev hex128PadPre (fmtPtr prefixAddr : BitVec 64) (digits : List (BitVec 8))
    (preFmt : SepProp) (d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 })
    (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [fmtPtr, 1#64, prefixAddr, 2#64, d.1, BitVec.ofNat 64 digits.length]⌝ ∗
  ptsTo d.1 .full digits ∗ preFmt

private abbrev hex128PadPost (digits : List (BitVec 8)) (postFmt : BitVec 64 → SepProp)
    (d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 })
    (_ : List (BitVec 64)) (rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] => ptsTo d.1 .full digits ∗ postFmt r0
  | _ => ⌜False⌝

private def hex128SymAddr (pl : LinkPlacement) (lutId entryId : AtomId) : SymId → BitVec 64
  | 0 => pl.atomAddr lutId
  | 1 => pl.atomAddr hexExtraPrefixAtomId
  | 2 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"
  | _ => pl.atomAddr entryId

private def hex128StackOf (padStack : Nat) : SymId → Nat
  | 2 => padStack
  | _ => 48 + padStack

private def hex128Ext (pl : LinkPlacement) (lutId entryId : AtomId)
    (fmtPtr : BitVec 64) (digits : List (BitVec 8))
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (hex128SymAddr pl lutId entryId) u128LowerHexFmt_ccTable).withCallFam 2 1
    (fun d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 } =>
      mkV4GprSpec 1 6 1
        (hex128PadPre fmtPtr (pl.atomAddr hexExtraPrefixAtomId) digits preFmt d)
        (hex128PadPost digits postFmt d))

private theorem hex128ExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lutId entryId : AtomId) (padStack : Nat) (fmtPtr : BitVec 64)
    (digits : List (BitVec 8)) (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hPad : ∀ d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1 digits preFmt postFmt)) :
    Arm64ExtSound onExit ctx (hex128Ext pl lutId entryId fmtPtr digits preFmt postFmt)
      (hex128StackOf padStack) .sysv := by
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 1) (nArgs := 6) (nRets := 1)
    (arm64ExtSound_empty (hex128SymAddr pl lutId entryId) u128LowerHexFmt_ccTable (hex128StackOf padStack))
    rfl (fun _ => Nat.le_refl _) ?_ ?_ (fun d => hPad d)
  · intro d rb
    dsimp only [hex128PadPre, padIntegralFlexSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 htl; injection htl with h1 htl; injection htl with h2 htl
    injection htl with h3 htl; injection htl with h4 htl; injection htl with h5 _
    refine pure_sepConj_intro_left ⟨h0, ?_, h2, ?_, h4, h5⟩ (Entails.refl _)
    · rw [h1]; rfl
    · rw [h3]; rfl
  · intro d rb rb'
    dsimp only [hex128PadPost, padIntegralFlexSpec, aapcs64GprVals]
    exact Entails.refl _

private theorem elim_matchGprList1_u128 {f : List (BitVec 64) → SepProp} {F Q : SepProp}
    {rets : List Val}
    (h : ∀ r0 : BitVec 64, rets = [Val.int .w64 r0] → (f [r0] ∗ F) ⊢ Q) :
    (matchGprList 1 rets f ∗ F) ⊢ Q := by
  cases rets with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v tl =>
    cases v with
    | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
    | int w r0 =>
      cases w with
      | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
      | w64 =>
        cases tl with
        | cons _ _ => exact pure_sepConj_elim_left False.elim
        | nil => exact h r0 rfl

private theorem encodeLE_decodeLE_take1_drop_u128 (bs : List (BitVec 8)) {i : Nat}
    (hi : i < bs.length) :
    Val.encodeLE .w8 (Val.decodeLE .w8 ((bs.drop i).take 1)) = [bs.getD i 0#8] := by
  have h1 : (bs.drop i).take 1 = [bs[i]] := by rw [List.drop_eq_getElem_cons hi]; rfl
  have h2 : bs.getD i 0#8 = bs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [h1, h2]; rfl

private theorem u128_nibble_and15 (lo hi : BitVec 64) :
    lo &&& 15#64 = BitVec.ofNat 64 ((u128OfPair lo hi).toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [u128OfPair_toNat]
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h15 : 15 % 2 ^ 64 = 2 ^ 4 - 1 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem u128OfPair_getLsbD (lo hi : BitVec 64) (i : Nat) :
    (u128OfPair lo hi).getLsbD i = if i < 64 then lo.getLsbD i else hi.getLsbD (i - 64) := by
  unfold u128OfPair
  rw [BitVec.getLsbD_append]

private theorem u128_extr4_eq (lo hi : BitVec 64) :
    u128OfPair ((lo >>> 4) ||| (hi <<< 60)) (hi >>> 4) = (u128OfPair lo hi) >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi128
  simp only [BitVec.getLsbD_ushiftRight, u128OfPair_getLsbD]
  by_cases h1 : i < 60
  · have h2 : i < 64 := by omega
    have h4 : 4 + i < 64 := by omega
    simp [h1, h2, h4]
  · by_cases h2 : i < 64
    · have h3 : ¬(4 + i < 64) := by omega
      have h5 : i - 60 = 4 + i - 64 := by omega
      have h6 : 4 + i - 64 < 64 := by omega
      simp [h1, h2, h3, h5, BitVec.getLsbD_of_ge lo (4 + i) (by omega), h6]
    · have h3 : ¬(4 + i < 64) := by omega
      have h4 : 4 + (i - 64) = 4 + i - 64 := by omega
      simp [h2, h3, h4]

private theorem u128_extr4_toNat (lo hi : BitVec 64) :
    (u128OfPair ((lo >>> 4) ||| (hi <<< 60)) (hi >>> 4)).toNat =
      (u128OfPair lo hi).toNat / 16 := by
  rw [u128_extr4_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem u128_or_eq_zero_iff (a b : BitVec 64) :
    a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (·.getLsbD i) h
      simp at hi ⊢; exact hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (·.getLsbD i) h
      simp at hi ⊢; exact hi.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem u128_ge16_of_or_ne {lo hi : BitVec 64}
    (hNe : (((lo >>> 4) ||| (hi <<< 60)) ||| (hi >>> 4) != 0#64) = true) :
    16 ≤ (u128OfPair lo hi).toNat := by
  by_cases hlt : (u128OfPair lo hi).toNat < 16
  · have hDiv0 : (u128OfPair ((lo >>> 4) ||| (hi <<< 60)) (hi >>> 4)).toNat = 0 := by
      rw [u128_extr4_toNat]; omega
    have hPair0 : u128OfPair ((lo >>> 4) ||| (hi <<< 60)) (hi >>> 4) = 0#128 :=
      BitVec.eq_of_toNat_eq (by simpa using hDiv0)
    have ⟨hLo0, hHi0⟩ := (u128OfPair_eq_zero_iff _ _).mp hPair0
    have hOr0 : ((lo >>> 4) ||| (hi <<< 60)) ||| (hi >>> 4) = 0#64 := by rw [hLo0, hHi0]; rfl
    exact False.elim (by simp [hOr0] at hNe)
  · omega

private theorem u128_lt16_of_or_eq {lo hi : BitVec 64}
    (hEq0 : ¬(((lo >>> 4) ||| (hi <<< 60)) ||| (hi >>> 4) != 0#64) = true) :
    (u128OfPair lo hi).toNat < 16 := by
  have hOr0 : ((lo >>> 4) ||| (hi <<< 60)) ||| (hi >>> 4) = 0#64 := by
    by_cases h : ((lo >>> 4) ||| (hi <<< 60)) ||| (hi >>> 4) = 0#64
    · exact h
    · exact False.elim (hEq0 (by simp [h]))
  have ⟨hLo0, hHi0⟩ := (u128_or_eq_zero_iff _ _).mp hOr0
  have hPair0 : u128OfPair ((lo >>> 4) ||| (hi <<< 60)) (hi >>> 4) = 0#128 :=
    (u128OfPair_eq_zero_iff _ _).mpr ⟨hLo0, hHi0⟩
  have hDiv0 : (u128OfPair lo hi).toNat / 16 = 0 := by
    rw [← u128_extr4_toNat, hPair0]; rfl
  omega

private theorem hexU128_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryId : AtomId) (lutAtom : ObjDataAtom) (lut : List (BitVec 8))
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hlut : ctx ⊢ RODataAtomLoaded lutAtom pl)
    (hnorel : lutAtom.relocs = []) (hsz : lutAtom.size = 16)
    (hbytes : lutAtom.bytes = lut) (hlen : lut.length = 16)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatHexNat lut v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatHexNat lut v.toNat) preFmt postFmt))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (hex128Ext pl lutAtom.id entryId fmtPtr
        (formatHexNat lut v.toNat) preFmt postFmt).symAddr →
      envCtx.callConvs = u128LowerHexFmt_ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
          (sp : V4CallSpec SepProp),
        u128LowerHexFmt_ccTable.lookup cId = some c →
        callConvToCallSig? c (hex128StackOf padStack s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (hex128SymAddr pl lutAtom.id entryId s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr entryId) ctx envCtx
        u128LowerHexFmt_cc (48 + padStack) .sysv
        (FrameChunksAbLayout u128LowerHexFmt_hints.frameSize u128LowerHexFmt_hints.chunks)
        u128LowerHexFmt_l2) :
    AbiCallOk onExit (pl.atomAddr entryId) ctx
      { stackNeed := 48 + padStack
        pre := fun rb =>
          ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt
        post := fun _ rb' =>
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt rb'.x0 } := by
  let digits := formatHexNat lut v.toNat
  let ext := hex128Ext pl lutAtom.id entryId fmtPtr digits preFmt postFmt
  let stackOf := hex128StackOf padStack
  let mf : MidFn :=
    { fn := u128LowerHexFmt_l2, cc := 0,
      abPred := FrameChunksAbLayout u128LowerHexFmt_hints.frameSize u128LowerHexFmt_hints.chunks }
  let P := MidProg.add MidProg.empty 3 mf
  have hExtS : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    hex128ExtSound _ _ padStack fmtPtr digits preFmt postFmt hpad
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtS) rfl fun envCtx hSym _ hCC hCalls =>
      hLower envCtx hSym hCC fun s cId c sig sp hLk hSig hCall => hCalls s cId c sig sp hLk hSig hCall
  have hLutPts := roData_hex_lut_ptsTo hlut hnorel hsz hbytes hlen
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 3) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [valPtr, fmtPtr]⌝ ∗
      ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt)
    (fun _ rs => match rs with
      | [r0] => ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt r0
      | _ => ⌜False⌝)
    (fun rb => by
      dsimp only [aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => pure_sepConj_intro_left (by simp [h0, h1]) (Entails.refl _))
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs _
  rw [sepConj_comm ctx, sepConj_assoc]
  refine pure_sepConj_elim_left fun hxs => ?_; subst hxs
  refine Entails.trans (sepConj_mono_right _ hLutPts) ?_
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [32]
  prog_enter; prog_steps_block
  rw [sepConj_comm _ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb32 => ?_
  let lutAddr := pl.atomAddr lutAtom.id
  have hDigLen : digits.length ≤ 32 := formatHexNat_length_le lut (k := 32) (by omega) (by omega)
  let loopInv : Nat → List Val → SepProp := fun n args =>
    ∃ₛ lo : BitVec 64, ∃ₛ hi : BitVec 64, ∃ₛ acc : List (BitVec 8),
      ⌜(u128OfPair lo hi).toNat = n ∧ formatHexNat lut (u128OfPair lo hi).toNat ++ acc = digits ∧
        args = [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 acc.length),
                Val.int .w64 hi, Val.int .w64 (ab 0),
                Val.int .w64 lutAddr, Val.int .w64 lo]⌝ ∗
      ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt ∗
      ptsTo lutAddr .discarded lut ∗
      ptsToUninit (ab 0) (32 - acc.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (32 - acc.length)) .full acc
  have hLoop : ∀ (n : Nat) (args : List Val), loopInv n args ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } u128LowerHexFmt_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep u128LowerHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with
            | [r0] => ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt r0
            | _ => ⌜False⌝))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep u128LowerHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with
            | [r0] => ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt r0
            | _ => ⌜False⌝))
        (fun o _ => onExit o) 1 args := by
    refine wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
      1 loopInv fun n args ih => ?_
    dsimp only [loopInv]
    refine sepExists_elim fun lo => sepExists_elim fun hi => sepExists_elim fun acc => ?_
    refine pure_sepConj_elim_left fun ⟨hCurN, hInv, hArgs⟩ => ?_; subst hArgs
    have hCurPos := formatHexNat_length_pos lut (u128OfPair lo hi).toNat
    have hAccLt : acc.length + 1 ≤ 32 := by
      have := congrArg List.length hInv; simp only [List.length_append] at this; omega
    have hSplit : ptsToUninit (ab 0) (32 - acc.length) ⊢
        ptsToUninit (ab 0) (32 - (acc.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (32 - (acc.length + 1))) 1 := by
      have hsum : (32 - (acc.length + 1)) + 1 = 32 - acc.length := by omega
      have h := ptsToUninit_split (ab 0) (32 - (acc.length + 1)) 1 (by omega)
      rw [hsum] at h; rw [h]; exact Entails.refl _
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ hSplit))))) ?_
    prog_enter; prog_steps_block
    rw [u128_nibble_and15 lo hi]
    prog_load; prog_steps_block
    rw [encodeLE_decodeLE_take1_drop_u128 lut (i := (u128OfPair lo hi).toNat % 16) (by omega)]
    let dig : BitVec 8 := lut.getD ((u128OfPair lo hi).toNat % 16) 0#8
    have hMergeAcc :
        (ptsTo (ab 0 + BitVec.ofNat 64 (32 - (acc.length + 1))) .full [dig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (32 - acc.length)) .full acc) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (32 - (acc.length + 1))) .full (dig :: acc) := by
      have hNext : ab 0 + BitVec.ofNat 64 (32 - (acc.length + 1)) + BitVec.ofNat 64 [dig].length =
          ab 0 + BitVec.ofNat 64 (32 - acc.length) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; bv_omega
      rw [← hNext, ← ptsTo_append (by simp; omega)]; exact Entails.refl _
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hMergeAcc) ?_)
    split
    · rename_i hNe
      have hGe16 := u128_ge16_of_or_ne hNe
      have hLtN : (u128OfPair ((lo >>> 4) ||| (hi <<< 60)) (hi >>> 4)).toNat < n := by
        rw [u128_extr4_toNat]; omega
      refine Entails.trans ?_ (ih _ _ hLtN)
      dsimp only [loopInv]
      refine Entails.trans ?_ (sepExists_intro _ ((lo >>> 4) ||| (hi <<< 60)))
      refine Entails.trans ?_ (sepExists_intro _ (hi >>> 4))
      refine Entails.trans ?_ (sepExists_intro _ (dig :: acc))
      refine pure_sepConj_intro_left ⟨rfl, ?_, ?_⟩ (by sep_perm)
      · rw [formatHexNat_ge16 lut hGe16, List.append_assoc] at hInv
        simpa [u128_extr4_toNat, dig] using hInv
      · simp only [List.length_cons]; congr 2; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    · rename_i hEq0
      have hLt16 := u128_lt16_of_or_eq hEq0
      have hFinDigs : dig :: acc = digits := by
        rw [formatHexNat_lt16 lut hLt16] at hInv
        simpa [dig, Nat.mod_eq_of_lt hLt16] using hInv
      have hLenEq : acc.length + 1 = digits.length := by simpa using congrArg List.length hFinDigs
      rw [hFinDigs]; prog_enter; prog_steps_block
      let d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 } :=
        ⟨ab 0 + BitVec.ofNat 64 (32 - digits.length), by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
      prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ d)
        with (ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
          ptsTo lutAddr .discarded lut ∗ ptsToUninit (ab 0) (32 - digits.length))
      · dsimp only [mkV4GprSpec, hex128PadPre, matchGprList, d, ext, hex128Ext,
          Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hex128SymAddr, progArch, midArch, arm64V4Arch]
        refine Entails.trans (by rw [← hLenEq]; sep_perm :
          _ ⊢ (ptsTo (ab 0 + BitVec.ofNat 64 (32 - digits.length)) .full digits ∗ preFmt) ∗
              (ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
               ptsTo lutAddr .discarded lut ∗ ptsToUninit (ab 0) (32 - digits.length))) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
        simp only [List.cons.injEq, and_true, true_and]
        refine ⟨?_, by rw [← hLenEq]; apply BitVec.eq_of_toNat_eq; bv_omega⟩
        rw [← hLenEq, BitVec.add_assoc]
        congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
      · intro rets
        dsimp only [mkV4GprSpec, matchGprList]
        refine elim_matchGprList1_u128 fun r0 hRets => ?_; subst hRets
        dsimp only [hex128PadPost]; prog_steps_block; dsimp only [matchGprList]
        have hAlloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep u128LowerHexFmt_l2.allocas ab =
            (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
        rw [hAlloca]
        have hReclaim32 :
            (ptsTo d.1 .full digits ∗ ptsToUninit (ab 0) (32 - digits.length)) ⊢
            |==> ptsToUninit (ab 0) 32 := by
          refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ digits)) ?_
          refine Entails.trans (bupd_frame_r _ _) ?_
          refine bupd_mono ?_
          rw [sepConj_comm]
          have hM := ptsToUninit_remerge_eq (base := ab 0) (addr2 := d.1)
            (m := 32 - digits.length) (n := digits.length) (outCap := 32)
            (by omega) rfl (by omega)
          rw [hM]; exact Entails.refl _
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo d.1 .full digits ∗ ptsToUninit (ab 0) (32 - digits.length)) ∗
              ptsTo lutAddr .discarded lut ∗
              (ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt r0)) ?_
        refine Entails.trans (sepConj_mono_left _ hReclaim32) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine bupd_mono ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left hAb32 (by sep_perm))
  refine Entails.trans ?_ (hLoop v.toNat _)
  dsimp only [loopInv]
  refine Entails.trans ?_ (sepExists_intro _ (u128Lo v))
  refine Entails.trans ?_ (sepExists_intro _ (u128Hi v))
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine pure_sepConj_intro_left ?_ (by simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]; sep_perm)
  refine ⟨by rw [u128OfPair_lo_hi], by rw [u128OfPair_lo_hi]; simp [digits], ?_⟩
  dsimp only [progArch, midArch, arm64V4Arch, ext, hex128Ext,
    Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hex128SymAddr, lutAddr]
  simp [List.length_nil]

/-! ## Public Exports: `<u128 as core::fmt::LowerHex>::fmt` -/

private theorem u128LowerHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatLowerHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatLowerHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom.id) ctx
      { stackNeed := 48 + padStack
        pre := fun rb =>
          ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt
        post := fun _ rb' =>
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt rb'.x0 } := by
  refine hexU128_flex_ok rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom.id
    core_fmt_hex_extra_cst16_off80Atom lowerHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_lower_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine u128LowerHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [u128LowerHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hex128StackOf] using hSig) hCall
    simpa [hex128SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [u128LowerHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hex128Ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hex128SymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

private theorem u128_conseq_param {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx preFmt postFmt : SepProp} {padStack : Nat} {valPtr fmtPtr : BitVec 64} {vdq : Dfrac}
    {v : BitVec 128} {retBool : BitVec 8}
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := 48 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt
        post := fun _ rb' =>
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
          ⌜rb'.x0.truncate 8 = retBool⌝ ∗ postFmt }) :
    AbiCallOk onExit entry ctx
      (fmtHex128ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) :=
  AbiCallOk.conseq (spec :=
    { stackNeed := 48 + padStack
      pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
        ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt
      post := fun _ rb' =>
        ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
        ⌜rb'.x0.truncate 8 = retBool⌝ ∗ postFmt })
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => by dsimp only [fmtHex128ParamSpec]; sep_perm) hok

private theorem u128_conseq_unpadded {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (valPtr fmtPtr dataPtr : BitVec 64) (vdq fdq : Dfrac) (v : BitVec 128)
    (flags : BitVec 32) (prec : BitVec 16) (digits : List (BitVec 8)) (s : σ)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := 48 + Nat.max 160 vt.stackNeed
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
          (⌜fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)
        post := fun _ rb' =>
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
          (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s digits s' failed ∧
                rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed) }) :
    AbiCallOk onExit entry ctx
      { stackNeed := 48 + Nat.max 160 vt.stackNeed
        pre := fun rb =>
          ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
            fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false
        post := fun _ rb' =>
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s digits s' failed ∧
              rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed } := by
  refine AbiCallOk.conseq (spec :=
    { stackNeed := 48 + Nat.max 160 vt.stackNeed
      pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
        ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
        (⌜fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false)
      post := fun _ rb' =>
        ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗
        (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s digits s' failed ∧
              rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed) })
    (Nat.le_refl _) ?_ (fun _ _ => by dsimp only; sep_perm) hok
  intro rb
  dsimp only
  refine pure_sepConj_elim_left fun ⟨h0, h1, hf8, hf24, hfl1, hfl2⟩ => ?_
  refine pure_sepConj_intro_left ⟨h0, h1⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hf8, hf24, hfl1, hfl2⟩ (Entails.refl _)))

public theorem lower_hex_u128_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmt") ctx
      (fmtHex128ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact u128_conseq_param (u128LowerHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmt"]
public theorem lower_hex_u128_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsK_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8LowerHex3fmt") ctx
      (lowerHexU128Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact u128_conseq_unpadded vt valPtr fmtPtr dataPtr vdq fdq v flags prec (formatLowerHexNat v.toNat) s
    (u128LowerHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatLowerHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

/-! ## Public Exports: `<u128 as core::fmt::UpperHex>::fmt` -/

private theorem u128UpperHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatUpperHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom.id) ctx
      { stackNeed := 48 + padStack
        pre := fun rb =>
          ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ preFmt
        post := fun _ rb' =>
          ptsToU64 valPtr vdq (u128Lo v) ∗ ptsToU64 (valPtr + 8#64) vdq (u128Hi v) ∗ postFmt rb'.x0 } := by
  refine hexU128_flex_ok rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom.id
    core_fmt_hex_extra_cst16_offf0Atom upperHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_upper_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine u128UpperHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [u128UpperHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hex128StackOf] using hSig) hCall
    simpa [hex128SymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [u128UpperHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hex128Ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hex128SymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

public theorem upper_hex_u128_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatUpperHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmt") ctx
      (fmtHex128ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact u128_conseq_param (u128UpperHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmt"]
public theorem upper_hex_u128_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 128)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsM_NtNtCs2kXltWtc1W_4core3fmt3numoNtB7_8UpperHex3fmt") ctx
      (upperHexU128Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact u128_conseq_unpadded vt valPtr fmtPtr dataPtr vdq fdq v flags prec (formatUpperHexNat v.toNat) s
    (u128UpperHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatUpperHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

end VerifiedLibraries.RustStd
