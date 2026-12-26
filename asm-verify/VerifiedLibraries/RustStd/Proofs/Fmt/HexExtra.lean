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
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Fmt.U8UpperHexDecomp
import VerifiedLibraries.RustStd.Generated.Fmt.I16LowerHexDecomp
import VerifiedLibraries.RustStd.Generated.Fmt.I16UpperHexDecomp
import VerifiedLibraries.RustStd.Generated.Fmt.U16UpperHexDecomp
import VerifiedLibraries.RustStd.Generated.Fmt.I32LowerHexDecomp
import VerifiedLibraries.RustStd.Generated.Fmt.I32UpperHexDecomp

/-!
# Concrete `core::fmt::num` Hexadecimal Formatters (`u8`, `i16`, `u16`, `i32`)

Placement-generic ProofLib V5 (`MidProg`) specifications for:
- `<u8  as core::fmt::UpperHex>::fmt` (`_RNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmt`)
- `<i16 as core::fmt::LowerHex>::fmt` (`_RNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmt`)
- `<i16 as core::fmt::UpperHex>::fmt` (`_RNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmt`)
- `<u16 as core::fmt::UpperHex>::fmt` (`_RNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmt`)
- `<i32 as core::fmt::LowerHex>::fmt` (`_RNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmt`)
- `<i32 as core::fmt::UpperHex>::fmt` (`_RNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmt`)

Each formatter exports both a parametric `AbiCallOk` theorem over `padIntegralParamSpec`
and a closed `@[fn_spec]` theorem discharging `Formatter::pad_integral` via
`pad_integral_any_prefix_sym_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Fmt.U8UpperHexDecomp
open VerifiedLibraries.RustStd.Generated.Fmt.I16LowerHexDecomp
open VerifiedLibraries.RustStd.Generated.Fmt.I16UpperHexDecomp
open VerifiedLibraries.RustStd.Generated.Fmt.U16UpperHexDecomp
open VerifiedLibraries.RustStd.Generated.Fmt.I32LowerHexDecomp
open VerifiedLibraries.RustStd.Generated.Fmt.I32UpperHexDecomp

/-! ## Shared Pure Hexadecimal Lemmas -/

public theorem formatHexNat_lt16 (lut : List (BitVec 8)) {n : Nat} (h : n < 16) :
    formatHexNat lut n = [lut.getD n 0#8] := by
  unfold formatHexNat
  split
  · subst_vars; rfl
  · cases n with
    | zero => contradiction
    | succ k =>
      have hdiv : (k + 1) / 16 = 0 := Nat.div_eq_of_lt h
      have hmod : (k + 1) % 16 = k + 1 := Nat.mod_eq_of_lt h
      rw [formatHexNatAux, hdiv, hmod, formatHexNatAux]; rfl

public theorem formatHexNat_ge16 (lut : List (BitVec 8)) {n : Nat} (h : 16 ≤ n) :
    formatHexNat lut n = formatHexNat lut (n / 16) ++ [lut.getD (n % 16) 0#8] := by
  have hne : n ≠ 0 := by omega
  have hdiv : n / 16 ≠ 0 := by omega
  unfold formatHexNat
  simp only [hne, hdiv, ↓reduceIte]
  cases n with
  | zero => contradiction
  | succ k => rw [formatHexNatAux]

public theorem formatHexNat_length_pos (lut : List (BitVec 8)) (n : Nat) :
    1 ≤ (formatHexNat lut n).length := by
  by_cases h : n < 16
  · rw [formatHexNat_lt16 lut h]; simp
  · rw [formatHexNat_ge16 lut (by omega)]; simp

public theorem formatHexNat_length_le (lut : List (BitVec 8)) :
    ∀ {k n : Nat}, n < 16 ^ k → 1 ≤ k → (formatHexNat lut n).length ≤ k
  | 0, _, _, hk => by omega
  | 1, n, hn, _ => by
    rw [formatHexNat_lt16 lut (by simpa using hn)]; simp
  | k + 2, n, hn, _ => by
    by_cases h : n < 16
    · rw [formatHexNat_lt16 lut h]; simp
    · rw [formatHexNat_ge16 lut (by omega), List.length_append]
      have hsub : n / 16 < 16 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [Nat.pow_succ] using hn
      have ih := formatHexNat_length_le lut hsub (by omega)
      simp; omega

/-! ## Shared ROData & `pad_integral` V5 Helpers -/

public abbrev hexExtraLowerLutAtom : ObjDataAtom := core_fmt_hex_extra_cst16_off80Atom
public abbrev hexExtraUpperLutAtom : ObjDataAtom := core_fmt_hex_extra_cst16_offf0Atom
public abbrev hexExtraPrefixAtomId : AtomId :=
  core_fmt_hex_extra_lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId

public theorem hex_extra_lower_lut_bytes :
    core_fmt_hex_extra_cst16_off80Atom.bytes = lowerHexLut := by decide

public theorem hex_extra_upper_lut_bytes :
    core_fmt_hex_extra_cst16_offf0Atom.bytes = upperHexLut := by decide

public theorem roData_hex_lut_ptsTo {pl : LinkPlacement} {ctx : SepProp}
    {atom : ObjDataAtom} {lut : List (BitVec 8)}
    (hlut : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [])
    (hsz : atom.size = 16)
    (hbytes : atom.bytes = lut)
    (hlen : lut.length = 16) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded lut := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl) (off := 0) (len := 16)
    hnorel (by rw [hbytes, hlen, hsz]) (by omega)
  have heq : (atom.bytes.drop 0).take 16 = lut := by
    rw [List.drop_zero, hbytes, List.take_of_length_le (by omega)]
  have h0 : pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id := by bv_omega
  rw [heq, h0] at h
  exact Entails.trans hlut h

/-- Flexible `pad_integral` `AbiSpec` parameterized by `(preFmt, postFmt : BitVec 64 → SepProp)`
    and `digitsPtr`, unifying `padIntegralParamSpec` and `padIntegralAnyPrefixSpec`. -/
@[expose] public def padIntegralFlexSpec (padStack : Nat) (fmtPtr prefixAddr digitsPtr : BitVec 64)
    (digits : List (BitVec 8)) (preFmt : SepProp) (postFmt : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := padStack
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x2 = prefixAddr ∧
      rb.x3.truncate 32 = 2#32 ∧ rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length⌝ ∗
    ptsTo digitsPtr .full digits ∗ preFmt
  post := fun _ rb' =>
    ptsTo digitsPtr .full digits ∗ postFmt rb'.x0

#derive_abi_frames padIntegralFlexSpec

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec target : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor)
    (P : MachineRegs → Prop)
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, target.pre rb ⊢ ⌜P rb⌝ ∗ spec.pre rb)
    (hpost : ∀ rb rb', P rb → spec.post rb rb' ⊢ target.post rb rb') :
    AbiCallOk onExit entry ctx target flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hf := Reaches.frame (R := ⌜P rb⌝) (hok rb cap hsp (Nat.le_trans hneed hcap))
  refine Reaches.conseq ?_ ?_ hf
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
    sep_perm
  · intro pc'
    refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono_right _ ?_
    rw [sepConj_comm _ (⌜P rb⌝)]
    refine pure_sepConj_elim_left fun hP => ?_
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hP)))

public theorem padIntegralFlex_of_param {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {padStack : Nat} {fmtPtr prefixAddr : BitVec 64} {digits : List (BitVec 8)}
    {preFmt : SepProp} {retBool : BitVec 8} {postFmt : SepProp}
    (hpad : AbiCallOk onExit entry ctx
      (padIntegralParamSpec padStack fmtPtr prefixAddr digits preFmt retBool postFmt)) :
    ∀ d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 },
      AbiCallOk onExit entry ctx
        (padIntegralFlexSpec padStack fmtPtr prefixAddr d.1 digits preFmt
          (fun r0 => ⌜r0.truncate 8 = retBool⌝ ∗ postFmt)) := by
  intro d
  refine abiCallOk_conseq_pure hpad (fun rb => rb.x4 = d.1) (Nat.le_refl _) ?_ ?_
  · intro rb
    dsimp only [padIntegralFlexSpec, padIntegralParamSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5⟩ => ?_
    refine pure_sepConj_intro_left h4 ?_
    rw [h4]
    exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, h5⟩ (Entails.refl _)
  · intro rb rb' h4
    dsimp only [padIntegralFlexSpec, padIntegralParamSpec]
    rw [h4]; sep_perm

public theorem padIntegralFlex_of_anyPrefix {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr prefixAddr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digits : List (BitVec 8)) (s : σ)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ∀ d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec (Nat.max 160 vt.stackNeed) fmtPtr prefixAddr d.1 digits
          (⌜fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)
          (fun r0 =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s digits s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed)) := by
  intro d
  have hpad := pad_integral_any_prefix_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    d.1 .full digits s hsym_pad hcode_pad hcode_wp hven_wp
  refine AbiCallOk.conseq (spec := padIntegralAnyPrefixSpec vt fmtPtr dataPtr fdq flags prec
    d.1 .full digits s) (Nat.le_refl _) ?_ ?_ hpad
  · intro rb
    dsimp only [padIntegralFlexSpec, padIntegralAnyPrefixSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, _, _, h4, h5⟩ => ?_
    rw [sepConj_comm (ptsTo d.1 .full digits), sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hf8, hf24, hfl1, hfl2⟩ => ?_
    refine pure_sepConj_intro_left ⟨h0, h1, h4, h5, hf8, hf24, d.2, hfl1, hfl2⟩ ?_
    sep_perm
  · intro rb rb'
    dsimp only [padIntegralFlexSpec, padIntegralAnyPrefixSpec]
    sep_perm

/-! ## Shared V5 External Environment & Scratch-Buffer Helpers -/

private abbrev hexPadPre (fmtPtr prefixAddr : BitVec 64) (digits : List (BitVec 8))
    (preFmt : SepProp) (d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 })
    (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [fmtPtr, 1#64, prefixAddr, 2#64, d.1, BitVec.ofNat 64 digits.length]⌝ ∗
  ptsTo d.1 .full digits ∗ preFmt

private abbrev hexPadPost (digits : List (BitVec 8)) (postFmt : BitVec 64 → SepProp)
    (d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 })
    (_ : List (BitVec 64)) (rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] => ptsTo d.1 .full digits ∗ postFmt r0
  | _ => ⌜False⌝

private def hexSymAddr (pl : LinkPlacement) (lutId entryId : AtomId) : SymId → BitVec 64
  | 0 => pl.atomAddr lutId
  | 1 => pl.atomAddr hexExtraPrefixAtomId
  | 2 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"
  | _ => pl.atomAddr entryId

private def hexStackOf (frameSize padStack : Nat) : SymId → Nat
  | 2 => padStack
  | _ => frameSize + padStack

private def hexExt (pl : LinkPlacement) (lutId entryId : AtomId)
    (ccTable : CallConvTable Arm64Loc) (fmtPtr : BitVec 64)
    (digits : List (BitVec 8)) (preFmt : SepProp) (postFmt : BitVec 64 → SepProp) :
    Arm64EnvCtx :=
  (Arm64EnvCtx.empty (hexSymAddr pl lutId entryId) ccTable).withCallFam 2 1
    (fun d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 } =>
      mkV4GprSpec 1 6 1
        (hexPadPre fmtPtr (pl.atomAddr hexExtraPrefixAtomId) digits preFmt d)
        (hexPadPost digits postFmt d))

private theorem hexExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lutId entryId : AtomId) (ccTable : CallConvTable Arm64Loc)
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 1 0 0 false))
    (frameSize padStack : Nat) (fmtPtr : BitVec 64)
    (digits : List (BitVec 8)) (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hPad : ∀ d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1 digits preFmt postFmt)) :
    Arm64ExtSound onExit ctx (hexExt pl lutId entryId ccTable fmtPtr digits preFmt postFmt)
      (hexStackOf frameSize padStack) .sysv := by
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 1) (nArgs := 6) (nRets := 1)
    (arm64ExtSound_empty (hexSymAddr pl lutId entryId) ccTable (hexStackOf frameSize padStack))
    hCc1 (fun _ => Nat.le_refl _) ?_ ?_ (fun d => hPad d)
  · intro d rb
    dsimp only [hexPadPre, padIntegralFlexSpec, aapcs64GprVals]
    refine pure_sepConj_elim_left fun hxs => ?_
    injection hxs with h0 htl; injection htl with h1 htl; injection htl with h2 htl
    injection htl with h3 htl; injection htl with h4 htl; injection htl with h5 _
    refine pure_sepConj_intro_left ⟨h0, ?_, h2, ?_, h4, h5⟩ (Entails.refl _)
    · rw [h1]; rfl
    · rw [h3]; rfl
  · intro d rb rb'
    dsimp only [hexPadPost, padIntegralFlexSpec, aapcs64GprVals]
    exact Entails.refl _

private theorem elim_matchGprList1 {f : List (BitVec 64) → SepProp} {F Q : SepProp}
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

private theorem encodeLE_decodeLE_take1_drop (bs : List (BitVec 8)) {i : Nat} (hi : i < bs.length) :
    Val.encodeLE .w8 (Val.decodeLE .w8 ((bs.drop i).take 1)) = [bs.getD i 0#8] := by
  have h1 : (bs.drop i).take 1 = [bs[i]] := by rw [List.drop_eq_getElem_cons hi]; rfl
  have h2 : bs.getD i 0#8 = bs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [h1, h2]; rfl

private theorem zext64_and15 (cur : BitVec 32) :
    BitVec.zeroExtend 64 cur &&& 15#64 = BitVec.ofNat 64 (cur.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h15 : 15 % 2 ^ 64 = 2 ^ 4 - 1 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem cur32_ge16_of_ne {cur : BitVec 32} (hNe : (cur >>> 4 != 0#32) = true) :
    16 ≤ cur.toNat := by
  by_cases hlt : cur.toNat < 16
  · have h0 : cur >>> 4 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]; omega
    exact False.elim (by simp [h0] at hNe)
  · omega

private theorem cur32_lt16_of_eq {cur : BitVec 32} (hEq0 : ¬(cur >>> 4 != 0#32) = true) :
    cur.toNat < 16 := by
  have h0 : (cur >>> 4).toNat = 0 := by
    by_cases hne : cur >>> 4 = 0#32
    · simpa using congrArg BitVec.toNat hne
    · exact False.elim (hEq0 (by simp [hne]))
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0; omega

private theorem hex_split_uninit_step (base : BitVec 64) {bufSz k : Nat}
    (hk : k + 1 ≤ bufSz) (h64 : bufSz ≤ 2 ^ 64) :
    ptsToUninit base (bufSz - k) ⊢
      ptsToUninit base (bufSz - (k + 1)) ∗
      ptsToUninit (base + BitVec.ofNat 64 (bufSz - (k + 1))) 1 := by
  have hsum : (bufSz - (k + 1)) + 1 = bufSz - k := by omega
  have h := ptsToUninit_split base (bufSz - (k + 1)) 1 (by omega)
  rw [hsum] at h; rw [h]; exact Entails.refl _

private theorem hex_prepend_digit (base : BitVec 64) (bufSz : Nat) (dig : BitVec 8)
    (acc : List (BitVec 8)) (hk : acc.length + 1 ≤ bufSz) (h64 : bufSz ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 (bufSz - (acc.length + 1))) .full [dig] ∗
     ptsTo (base + BitVec.ofNat 64 (bufSz - acc.length)) .full acc) ⊢
    ptsTo (base + BitVec.ofNat 64 (bufSz - (acc.length + 1))) .full (dig :: acc) := by
  have hNext : base + BitVec.ofNat 64 (bufSz - (acc.length + 1)) + BitVec.ofNat 64 [dig].length =
      base + BitVec.ofNat 64 (bufSz - acc.length) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; bv_omega
  rw [← hNext, ← ptsTo_append (by simp; omega)]
  exact Entails.refl _

private theorem hex_reclaim_buf (base : BitVec 64) (bufSz : Nat) (digits : List (BitVec 8))
    (hle : digits.length ≤ bufSz) (h64 : bufSz ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 (bufSz - digits.length)) .full digits ∗
     ptsToUninit base (bufSz - digits.length)) ⊢
    |==> ptsToUninit base bufSz := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ digits)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  rw [sepConj_comm]
  have hM := ptsToUninit_remerge_eq (base := base)
    (addr2 := base + BitVec.ofNat 64 (bufSz - digits.length))
    (m := bufSz - digits.length) (n := digits.length) (outCap := bufSz)
    h64 rfl (by omega)
  rw [hM]; exact Entails.refl _

private theorem hex_reclaim_alloca16 (ab : AllocaId → BitVec 64) (lutAddr : BitVec 64)
    (lut digits : List (BitVec 8)) (valRes postRes : SepProp)
    (hAb16 : (ab 0).toNat + 16 ≤ 2 ^ 64) (hDigLen : digits.length ≤ 16) :
    ((ptsTo (ab 0 + BitVec.ofNat 64 (16 - digits.length)) .full digits ∗ postRes) ∗
      valRes ∗ ptsTo lutAddr .discarded lut ∗ ptsToUninit (ab 0) (16 - digits.length)) ⊢
    |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗ valRes ∗ postRes) := by
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + BitVec.ofNat 64 (16 - digits.length)) .full digits ∗
         ptsToUninit (ab 0) (16 - digits.length)) ∗
        ptsTo lutAddr .discarded lut ∗ (valRes ∗ postRes)) ?_
  refine Entails.trans (sepConj_mono_left _ (hex_reclaim_buf (ab 0) 16 digits hDigLen (by omega))) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left hAb16 (by sep_perm))

private theorem hex_conseq_param {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx valRes preFmt postFmt : SepProp} {frameSz padStack : Nat} {valPtr fmtPtr : BitVec 64}
    {retBool : BitVec 8}
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := frameSz + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ valRes ∗ preFmt
        post := fun _ rb' => valRes ∗ (⌜rb'.x0.truncate 8 = retBool⌝ ∗ postFmt) }) :
    AbiCallOk onExit entry ctx
      { stackNeed := frameSz + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ valRes ∗ preFmt
        post := fun _ rb' => ⌜rb'.x0.truncate 8 = retBool⌝ ∗ valRes ∗ postFmt } := by
  refine AbiCallOk.conseq (spec :=
    { stackNeed := frameSz + padStack
      pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ valRes ∗ preFmt
      post := fun _ rb' => valRes ∗ (⌜rb'.x0.truncate 8 = retBool⌝ ∗ postFmt) })
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => by dsimp only; sep_perm) hok

private theorem hex_conseq_unpadded {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx valRes : SepProp} {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (frameSz : Nat) (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (digits : List (BitVec 8)) (s : σ)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := frameSz + Nat.max 160 vt.stackNeed
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ valRes ∗
          (⌜fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)
        post := fun _ rb' => valRes ∗
          (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s digits s' failed ∧
                rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed) }) :
    AbiCallOk onExit entry ctx
      { stackNeed := frameSz + Nat.max 160 vt.stackNeed
        pre := fun rb =>
          ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
            fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          valRes ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false
        post := fun _ rb' =>
          valRes ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s digits s' failed ∧
              rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed } := by
  refine AbiCallOk.conseq (spec :=
    { stackNeed := frameSz + Nat.max 160 vt.stackNeed
      pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ valRes ∗
        (⌜fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false)
      post := fun _ rb' => valRes ∗
        (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s digits s' failed ∧
              rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed) })
    (Nat.le_refl _) ?_ (fun _ _ => by sep_perm) hok
  intro rb
  refine pure_sepConj_elim_left fun ⟨h0, h1, hf8, hf24, hfl1, hfl2⟩ => ?_
  refine pure_sepConj_intro_left ⟨h0, h1⟩ ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hf8, hf24, hfl1, hfl2⟩ (Entails.refl _))

/-! ## Public `AbiSpec` Definitions (Parametric & Unpadded) -/

public section

/-- Parametric AAPCS64 contract for `<u8 as core::fmt::{LowerHex,UpperHex}>::fmt`. -/
@[expose] def fmtHex8ParamSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 8) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU8 valPtr vdq v ∗ preFmt
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retBool⌝ ∗ ptsToU8 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtHex8ParamSpec

/-- Parametric AAPCS64 contract for `<{i16,u16} as core::fmt::{LowerHex,UpperHex}>::fmt`. -/
@[expose] def fmtHex16ParamSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 16) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retBool⌝ ∗ ptsToU16 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtHex16ParamSpec

/-- Parametric AAPCS64 contract for `<{i32,u32} as core::fmt::{LowerHex,UpperHex}>::fmt`. -/
@[expose] def fmtHex32ParamSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 32) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retBool⌝ ∗ ptsToU32 valPtr vdq v ∗ postFmt

#derive_abi_frames fmtHex32ParamSpec

/-- Unpadded non-alternate AAPCS64 contract for `<u8 as core::fmt::UpperHex>::fmt`. -/
@[expose] def upperHexU8Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU8 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU8 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames upperHexU8Spec

/-- Unpadded non-alternate AAPCS64 contract for `<{i16,u16} as core::fmt::UpperHex>::fmt`. -/
@[expose] def upperHexU16Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU16 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU16 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames upperHexU16Spec

/-- Unpadded non-alternate AAPCS64 contract for `<i32 as core::fmt::LowerHex>::fmt`. -/
@[expose] def lowerHexI32Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatLowerHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames lowerHexI32Spec

end

/-! ## Core V5 Machine Proofs (3 Shared Bodies Covering All 6 Atoms) -/

private theorem u8UpperHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatUpperHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom.id) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU8 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU8 valPtr vdq v ∗ postFmt rb'.x0 } := by
  let digits := formatUpperHexNat v.toNat
  let ext := hexExt pl core_fmt_hex_extra_cst16_offf0AtomId
    rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom.id
    u8UpperHexFmt_ccTable fmtPtr digits preFmt postFmt
  let stackOf := hexStackOf 32 padStack
  let mf : MidFn :=
    { fn := u8UpperHexFmt_l2, cc := 0,
      abPred := FrameChunksAbLayout u8UpperHexFmt_hints.frameSize u8UpperHexFmt_hints.chunks }
  let P := MidProg.add MidProg.empty 3 mf
  have hExtS : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    hexExtSound _ _ u8UpperHexFmt_ccTable rfl 32 padStack fmtPtr digits preFmt postFmt hpad
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtS) rfl fun envCtx hSym _ _ hCalls => ?_
    refine u8UpperHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
      hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [u8UpperHexFmt_hints, List.mem_singleton] at hMem; subst hMem
      refine ⟨rfl, ?_⟩
      have hC := hCalls 2 1 calleeCc sig spec
        (by simpa [ext, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty] using hLk)
        (by simpa [stackOf, hexStackOf] using hSig) hCall
      simpa [ext, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
    · intro desc hMem
      simp only [u8UpperHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;>
        simp [hSym, ext, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  have hLutPts := roData_hex_lut_ptsTo hlut rfl (by decide) hex_extra_upper_lut_bytes rfl
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 3) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [valPtr, fmtPtr]⌝ ∗ ptsToU8 valPtr vdq v ∗ preFmt)
    (fun _ rs => match rs with | [r0] => ptsToU8 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝)
    (fun rb => by
      dsimp only [aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => pure_sepConj_intro_left (by simp [h0, h1]) (Entails.refl _))
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs _
  rw [sepConj_comm ctx, sepConj_assoc]
  refine pure_sepConj_elim_left fun hxs => ?_; subst hxs
  refine Entails.trans (sepConj_mono_right _ hLutPts) ?_
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [16]
  prog_enter; prog_steps_block
  rw [sepConj_comm _ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb16 => ?_
  let lutAddr := pl.atomAddr core_fmt_hex_extra_cst16_offf0AtomId
  have hDigLen : digits.length ≤ 16 :=
    Nat.le_trans (formatHexNat_length_le upperHexLut (k := 2) (by omega) (by omega)) (by omega)
  let loopInv : Nat → List Val → SepProp := fun n args =>
    ∃ₛ cur : BitVec 32, ∃ₛ acc : List (BitVec 8),
      ⌜cur.toNat = n ∧ formatHexNat upperHexLut cur.toNat ++ acc = digits ∧
        args = [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 acc.length),
                Val.int .w64 (ab 0 + 14#64), Val.int .w64 lutAddr,
                Val.int .w64 (BitVec.zeroExtend 64 cur), Val.int .w64 (ab 0 + 16#64)]⌝ ∗
      ptsToU8 valPtr vdq v ∗ preFmt ∗ ptsTo lutAddr .discarded upperHexLut ∗
      ptsToUninit (ab 0) (16 - acc.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (16 - acc.length)) .full acc
  have hLoop : ∀ (n : Nat) (args : List Val), loopInv n args ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } u8UpperHexFmt_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep u8UpperHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with | [r0] => ptsToU8 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep u8UpperHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with | [r0] => ptsToU8 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝))
        (fun o _ => onExit o) 1 args := by
    refine wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
      1 loopInv fun n args ih => ?_
    dsimp only [loopInv]
    refine sepExists_elim fun cur => sepExists_elim fun acc => ?_
    refine pure_sepConj_elim_left fun ⟨hCurN, hInv, hArgs⟩ => ?_; subst hArgs
    have hCurPos := formatHexNat_length_pos upperHexLut cur.toNat
    have hAccLt : acc.length + 1 ≤ 16 := by
      have := congrArg List.length hInv; simp only [List.length_append] at this; omega
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (hex_split_uninit_step (ab 0) hAccLt (by omega)))))) ?_
    prog_enter; prog_steps_block; rw [zext64_and15 cur]
    have hLutLen : upperHexLut.length = 16 := rfl
    prog_load; prog_steps_block
    rw [encodeLE_decodeLE_take1_drop upperHexLut (i := cur.toNat % 16) (by omega)]
    let dig : BitVec 8 := upperHexLut.getD (cur.toNat % 16) 0#8
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (hex_prepend_digit (ab 0) 16 dig acc hAccLt (by omega))) ?_)
    split
    · rename_i hNe
      have hGe16 := cur32_ge16_of_ne hNe
      have hLtN : (cur >>> 4).toNat < n := by simp only [BitVec.toNat_ushiftRight]; omega
      refine Entails.trans ?_ (ih (cur >>> 4).toNat _ hLtN)
      dsimp only [loopInv]
      refine Entails.trans ?_ (sepExists_intro _ (cur >>> 4))
      refine Entails.trans ?_ (sepExists_intro _ (dig :: acc))
      refine pure_sepConj_intro_left ⟨rfl, ?_, ?_⟩ (by sep_perm)
      · rw [formatHexNat_ge16 upperHexLut hGe16, List.append_assoc] at hInv
        simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, dig] using hInv
      · simp only [List.length_cons]; congr 2; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    · rename_i hEq0
      have hLt16 := cur32_lt16_of_eq hEq0
      have hFinDigs : dig :: acc = digits := by
        rw [formatHexNat_lt16 upperHexLut hLt16] at hInv
        simpa [dig, Nat.mod_eq_of_lt hLt16] using hInv
      have hLenEq : acc.length + 1 = digits.length := by simpa using congrArg List.length hFinDigs
      rw [hFinDigs]; prog_enter; prog_steps_block
      let d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 } :=
        ⟨ab 0 + BitVec.ofNat 64 (16 - digits.length), by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
      prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ d)
        with (ptsToU8 valPtr vdq v ∗ ptsTo lutAddr .discarded upperHexLut ∗
          ptsToUninit (ab 0) (16 - digits.length))
      · dsimp only [mkV4GprSpec, hexPadPre, matchGprList, d, ext, hexExt,
          Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr, progArch, midArch, arm64V4Arch]
        refine Entails.trans (by rw [← hLenEq]; sep_perm :
          _ ⊢ (ptsTo (ab 0 + BitVec.ofNat 64 (16 - digits.length)) .full digits ∗ preFmt) ∗
              (ptsToU8 valPtr vdq v ∗ ptsTo lutAddr .discarded upperHexLut ∗
               ptsToUninit (ab 0) (16 - digits.length))) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
        simp only [List.cons.injEq, and_true, true_and]
        refine ⟨?_, by rw [← hLenEq]; apply BitVec.eq_of_toNat_eq; bv_omega⟩
        rw [← hLenEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc 14#64]
        congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
      · intro rets
        dsimp only [mkV4GprSpec, matchGprList]
        refine elim_matchGprList1 fun r0 hRets => ?_; subst hRets
        dsimp only [hexPadPost]; prog_steps_block; dsimp only [matchGprList]
        have hAlloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep u8UpperHexFmt_l2.allocas ab =
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
        rw [hAlloca]
        exact hex_reclaim_alloca16 ab lutAddr upperHexLut digits (ptsToU8 valPtr vdq v)
          (postFmt r0) hAb16 hDigLen
  refine Entails.trans ?_ (hLoop v.toNat _)
  dsimp only [loopInv]
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.zeroExtend 32 v))
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine pure_sepConj_intro_left ?_ (by simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]; sep_perm)
  refine ⟨by simp; omega, by simp [digits, formatUpperHexNat, Nat.mod_eq_of_lt (show v.toNat < 4294967296 by omega)], ?_⟩
  dsimp only [progArch, midArch, arm64V4Arch, ext, hexExt,
    Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr, lutAddr]
  simp [List.length_nil]

private theorem hex16_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryId : AtomId) (lutAtom : ObjDataAtom) (lut : List (BitVec 8))
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hlut : ctx ⊢ RODataAtomLoaded lutAtom pl)
    (hnorel : lutAtom.relocs = []) (hsz : lutAtom.size = 16)
    (hbytes : lutAtom.bytes = lut) (hlen : lut.length = 16)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatHexNat lut v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatHexNat lut v.toNat) preFmt postFmt))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (hexExt pl lutAtom.id entryId i16LowerHexFmt_ccTable fmtPtr
        (formatHexNat lut v.toNat) preFmt postFmt).symAddr →
      envCtx.callConvs = i16LowerHexFmt_ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
          (sp : V4CallSpec SepProp),
        i16LowerHexFmt_ccTable.lookup cId = some c →
        callConvToCallSig? c (hexStackOf 32 padStack s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (hexSymAddr pl lutAtom.id entryId s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr entryId) ctx envCtx
        i16LowerHexFmt_cc (32 + padStack) .sysv
        (FrameChunksAbLayout i16LowerHexFmt_hints.frameSize i16LowerHexFmt_hints.chunks)
        i16LowerHexFmt_l2) :
    AbiCallOk onExit (pl.atomAddr entryId) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU16 valPtr vdq v ∗ postFmt rb'.x0 } := by
  let digits := formatHexNat lut v.toNat
  let ext := hexExt pl lutAtom.id entryId i16LowerHexFmt_ccTable fmtPtr digits preFmt postFmt
  let stackOf := hexStackOf 32 padStack
  let mf : MidFn :=
    { fn := i16LowerHexFmt_l2, cc := 0,
      abPred := FrameChunksAbLayout i16LowerHexFmt_hints.frameSize i16LowerHexFmt_hints.chunks }
  let P := MidProg.add MidProg.empty 3 mf
  have hExtS : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    hexExtSound _ _ i16LowerHexFmt_ccTable rfl 32 padStack fmtPtr digits preFmt postFmt hpad
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtS) rfl fun envCtx hSym _ hCC hCalls =>
      hLower envCtx hSym hCC fun s cId c sig sp hLk hSig hCall => hCalls s cId c sig sp hLk hSig hCall
  have hLutPts := roData_hex_lut_ptsTo hlut hnorel hsz hbytes hlen
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 3) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [valPtr, fmtPtr]⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt)
    (fun _ rs => match rs with | [r0] => ptsToU16 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝)
    (fun rb => by
      dsimp only [aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => pure_sepConj_intro_left (by simp [h0, h1]) (Entails.refl _))
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs _
  rw [sepConj_comm ctx, sepConj_assoc]
  refine pure_sepConj_elim_left fun hxs => ?_; subst hxs
  refine Entails.trans (sepConj_mono_right _ hLutPts) ?_
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [16]
  prog_enter; prog_steps_block
  rw [sepConj_comm _ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb16 => ?_
  let lutAddr := pl.atomAddr lutAtom.id
  have hDigLen : digits.length ≤ 16 :=
    Nat.le_trans (formatHexNat_length_le lut (k := 4) (by omega) (by omega)) (by omega)
  let loopInv : Nat → List Val → SepProp := fun n args =>
    ∃ₛ cur : BitVec 32, ∃ₛ acc : List (BitVec 8),
      ⌜cur.toNat = n ∧ formatHexNat lut cur.toNat ++ acc = digits ∧
        args = [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 acc.length),
                Val.int .w64 (ab 0 + 12#64), Val.int .w64 lutAddr,
                Val.int .w64 (BitVec.zeroExtend 64 cur), Val.int .w64 (ab 0 + 16#64)]⌝ ∗
      ptsToU16 valPtr vdq v ∗ preFmt ∗ ptsTo lutAddr .discarded lut ∗
      ptsToUninit (ab 0) (16 - acc.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (16 - acc.length)) .full acc
  have hLoop : ∀ (n : Nat) (args : List Val), loopInv n args ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } i16LowerHexFmt_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep i16LowerHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with | [r0] => ptsToU16 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep i16LowerHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with | [r0] => ptsToU16 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝))
        (fun o _ => onExit o) 1 args := by
    refine wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
      1 loopInv fun n args ih => ?_
    dsimp only [loopInv]
    refine sepExists_elim fun cur => sepExists_elim fun acc => ?_
    refine pure_sepConj_elim_left fun ⟨hCurN, hInv, hArgs⟩ => ?_; subst hArgs
    have hCurPos := formatHexNat_length_pos lut cur.toNat
    have hAccLt : acc.length + 1 ≤ 16 := by
      have := congrArg List.length hInv; simp only [List.length_append] at this; omega
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (hex_split_uninit_step (ab 0) hAccLt (by omega)))))) ?_
    prog_enter; prog_steps_block; rw [zext64_and15 cur]
    prog_load; prog_steps_block
    rw [encodeLE_decodeLE_take1_drop lut (i := cur.toNat % 16) (by omega)]
    let dig : BitVec 8 := lut.getD (cur.toNat % 16) 0#8
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (hex_prepend_digit (ab 0) 16 dig acc hAccLt (by omega))) ?_)
    split
    · rename_i hNe
      have hGe16 := cur32_ge16_of_ne hNe
      have hLtN : (cur >>> 4).toNat < n := by simp only [BitVec.toNat_ushiftRight]; omega
      refine Entails.trans ?_ (ih (cur >>> 4).toNat _ hLtN)
      dsimp only [loopInv]
      refine Entails.trans ?_ (sepExists_intro _ (cur >>> 4))
      refine Entails.trans ?_ (sepExists_intro _ (dig :: acc))
      refine pure_sepConj_intro_left ⟨rfl, ?_, ?_⟩ (by sep_perm)
      · rw [formatHexNat_ge16 lut hGe16, List.append_assoc] at hInv
        simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, dig] using hInv
      · simp only [List.length_cons]; congr 2; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    · rename_i hEq0
      have hLt16 := cur32_lt16_of_eq hEq0
      have hFinDigs : dig :: acc = digits := by
        rw [formatHexNat_lt16 lut hLt16] at hInv
        simpa [dig, Nat.mod_eq_of_lt hLt16] using hInv
      have hLenEq : acc.length + 1 = digits.length := by simpa using congrArg List.length hFinDigs
      rw [hFinDigs]; prog_enter; prog_steps_block
      let d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 } :=
        ⟨ab 0 + BitVec.ofNat 64 (16 - digits.length), by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
      prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ d)
        with (ptsToU16 valPtr vdq v ∗ ptsTo lutAddr .discarded lut ∗
          ptsToUninit (ab 0) (16 - digits.length))
      · dsimp only [mkV4GprSpec, hexPadPre, matchGprList, d, ext, hexExt,
          Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr, progArch, midArch, arm64V4Arch]
        refine Entails.trans (by rw [← hLenEq]; sep_perm :
          _ ⊢ (ptsTo (ab 0 + BitVec.ofNat 64 (16 - digits.length)) .full digits ∗ preFmt) ∗
              (ptsToU16 valPtr vdq v ∗ ptsTo lutAddr .discarded lut ∗
               ptsToUninit (ab 0) (16 - digits.length))) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
        simp only [List.cons.injEq, and_true, true_and]
        refine ⟨?_, by rw [← hLenEq]; apply BitVec.eq_of_toNat_eq; bv_omega⟩
        rw [← hLenEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc 12#64]
        congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
      · intro rets
        dsimp only [mkV4GprSpec, matchGprList]
        refine elim_matchGprList1 fun r0 hRets => ?_; subst hRets
        dsimp only [hexPadPost]; prog_steps_block; dsimp only [matchGprList]
        have hAlloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep i16LowerHexFmt_l2.allocas ab =
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
        rw [hAlloca]
        exact hex_reclaim_alloca16 ab lutAddr lut digits (ptsToU16 valPtr vdq v)
          (postFmt r0) hAb16 hDigLen
  refine Entails.trans ?_ (hLoop v.toNat _)
  dsimp only [loopInv]
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.zeroExtend 32 v))
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine pure_sepConj_intro_left ?_ (by simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]; sep_perm)
  refine ⟨by simp; omega, by simp [digits, Nat.mod_eq_of_lt (show v.toNat < 4294967296 by omega)], ?_⟩
  dsimp only [progArch, midArch, arm64V4Arch, ext, hexExt,
    Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr, lutAddr]
  simp [List.length_nil]

private theorem hex32_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryId : AtomId) (lutAtom : ObjDataAtom) (lut : List (BitVec 8))
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hlut : ctx ⊢ RODataAtomLoaded lutAtom pl)
    (hnorel : lutAtom.relocs = []) (hsz : lutAtom.size = 16)
    (hbytes : lutAtom.bytes = lut) (hlen : lut.length = 16)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatHexNat lut v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatHexNat lut v.toNat) preFmt postFmt))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (hexExt pl lutAtom.id entryId i32LowerHexFmt_ccTable fmtPtr
        (formatHexNat lut v.toNat) preFmt postFmt).symAddr →
      envCtx.callConvs = i32LowerHexFmt_ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
          (sp : V4CallSpec SepProp),
        i32LowerHexFmt_ccTable.lookup cId = some c →
        callConvToCallSig? c (hexStackOf 32 padStack s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (hexSymAddr pl lutAtom.id entryId s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr entryId) ctx envCtx
        i32LowerHexFmt_cc (32 + padStack) .sysv
        (FrameChunksAbLayout i32LowerHexFmt_hints.frameSize i32LowerHexFmt_hints.chunks)
        i32LowerHexFmt_l2) :
    AbiCallOk onExit (pl.atomAddr entryId) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU32 valPtr vdq v ∗ postFmt rb'.x0 } := by
  let digits := formatHexNat lut v.toNat
  let ext := hexExt pl lutAtom.id entryId i32LowerHexFmt_ccTable fmtPtr digits preFmt postFmt
  let stackOf := hexStackOf 32 padStack
  let mf : MidFn :=
    { fn := i32LowerHexFmt_l2, cc := 0,
      abPred := FrameChunksAbLayout i32LowerHexFmt_hints.frameSize i32LowerHexFmt_hints.chunks }
  let P := MidProg.add MidProg.empty 3 mf
  have hExtS : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    hexExtSound _ _ i32LowerHexFmt_ccTable rfl 32 padStack fmtPtr digits preFmt postFmt hpad
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtS) rfl fun envCtx hSym _ hCC hCalls =>
      hLower envCtx hSym hCC fun s cId c sig sp hLk hSig hCall => hCalls s cId c sig sp hLk hSig hCall
  have hLutPts := roData_hex_lut_ptsTo hlut hnorel hsz hbytes hlen
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 3) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [valPtr, fmtPtr]⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt)
    (fun _ rs => match rs with | [r0] => ptsToU32 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝)
    (fun rb => by
      dsimp only [aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨h0, h1⟩ => pure_sepConj_intro_left (by simp [h0, h1]) (Entails.refl _))
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs _
  rw [sepConj_comm ctx, sepConj_assoc]
  refine pure_sepConj_elim_left fun hxs => ?_; subst hxs
  refine Entails.trans (sepConj_mono_right _ hLutPts) ?_
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [16]
  prog_enter; prog_steps_block
  rw [sepConj_comm _ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb16 => ?_
  let lutAddr := pl.atomAddr lutAtom.id
  have hDigLen : digits.length ≤ 16 :=
    Nat.le_trans (formatHexNat_length_le lut (k := 8) (by omega) (by omega)) (by omega)
  let loopInv : Nat → List Val → SepProp := fun n args =>
    ∃ₛ cur : BitVec 32, ∃ₛ acc : List (BitVec 8),
      ⌜cur.toNat = n ∧ formatHexNat lut cur.toNat ++ acc = digits ∧
        args = [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 acc.length),
                Val.int .w64 (ab 0 + 8#64), Val.int .w64 lutAddr,
                Val.int .w64 (BitVec.zeroExtend 64 cur)]⌝ ∗
      ptsToU32 valPtr vdq v ∗ preFmt ∗ ptsTo lutAddr .discarded lut ∗
      ptsToUninit (ab 0) (16 - acc.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (16 - acc.length)) .full acc
  have hLoop : ∀ (n : Nat) (args : List Val), loopInv n args ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
        .erased ext { tlsBase := 0#64 } i32LowerHexFmt_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep i32LowerHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with | [r0] => ptsToU32 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep i32LowerHexFmt_l2.allocas ab ∗
          matchGprList 1 rets fun rs =>
            match rs with | [r0] => ptsToU32 valPtr vdq v ∗ postFmt r0 | _ => ⌜False⌝))
        (fun o _ => onExit o) 1 args := by
    refine wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } fun o _ => onExit o)
      1 loopInv fun n args ih => ?_
    dsimp only [loopInv]
    refine sepExists_elim fun cur => sepExists_elim fun acc => ?_
    refine pure_sepConj_elim_left fun ⟨hCurN, hInv, hArgs⟩ => ?_; subst hArgs
    have hCurPos := formatHexNat_length_pos lut cur.toNat
    have hAccLt : acc.length + 1 ≤ 16 := by
      have := congrArg List.length hInv; simp only [List.length_append] at this; omega
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (hex_split_uninit_step (ab 0) hAccLt (by omega)))))) ?_
    prog_enter; prog_steps_block; rw [zext64_and15 cur]
    prog_load; prog_steps_block
    rw [encodeLE_decodeLE_take1_drop lut (i := cur.toNat % 16) (by omega)]
    let dig : BitVec 8 := lut.getD (cur.toNat % 16) 0#8
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (hex_prepend_digit (ab 0) 16 dig acc hAccLt (by omega))) ?_)
    split
    · rename_i hNe
      have hGe16 := cur32_ge16_of_ne hNe
      have hLtN : (cur >>> 4).toNat < n := by simp only [BitVec.toNat_ushiftRight]; omega
      refine Entails.trans ?_ (ih (cur >>> 4).toNat _ hLtN)
      dsimp only [loopInv]
      refine Entails.trans ?_ (sepExists_intro _ (cur >>> 4))
      refine Entails.trans ?_ (sepExists_intro _ (dig :: acc))
      refine pure_sepConj_intro_left ⟨rfl, ?_, ?_⟩ (by sep_perm)
      · rw [formatHexNat_ge16 lut hGe16, List.append_assoc] at hInv
        simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, dig] using hInv
      · simp only [List.length_cons]; congr 2; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    · rename_i hEq0
      have hLt16 := cur32_lt16_of_eq hEq0
      have hFinDigs : dig :: acc = digits := by
        rw [formatHexNat_lt16 lut hLt16] at hInv
        simpa [dig, Nat.mod_eq_of_lt hLt16] using hInv
      have hLenEq : acc.length + 1 = digits.length := by simpa using congrArg List.length hFinDigs
      rw [hFinDigs]; prog_enter; prog_steps_block
      let d : { p : BitVec 64 // p.toNat + digits.length ≤ 2 ^ 64 } :=
        ⟨ab 0 + BitVec.ofNat 64 (16 - digits.length), by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
      prog_ext_call (Arm64EnvCtx.withCallFam_self _ _ _ _ d)
        with (ptsToU32 valPtr vdq v ∗ ptsTo lutAddr .discarded lut ∗
          ptsToUninit (ab 0) (16 - digits.length))
      · dsimp only [mkV4GprSpec, hexPadPre, matchGprList, d, ext, hexExt,
          Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr, progArch, midArch, arm64V4Arch]
        refine Entails.trans (by rw [← hLenEq]; sep_perm :
          _ ⊢ (ptsTo (ab 0 + BitVec.ofNat 64 (16 - digits.length)) .full digits ∗ preFmt) ∗
              (ptsToU32 valPtr vdq v ∗ ptsTo lutAddr .discarded lut ∗
               ptsToUninit (ab 0) (16 - digits.length))) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
        simp only [List.cons.injEq, and_true, true_and]
        refine ⟨?_, by rw [← hLenEq]; apply BitVec.eq_of_toNat_eq; bv_omega⟩
        rw [← hLenEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc 8#64]
        congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
      · intro rets
        dsimp only [mkV4GprSpec, matchGprList]
        refine elim_matchGprList1 fun r0 hRets => ?_; subst hRets
        dsimp only [hexPadPost]; prog_steps_block; dsimp only [matchGprList]
        have hAlloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep i32LowerHexFmt_l2.allocas ab =
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
        rw [hAlloca]
        exact hex_reclaim_alloca16 ab lutAddr lut digits (ptsToU32 valPtr vdq v)
          (postFmt r0) hAb16 hDigLen
  refine Entails.trans ?_ (hLoop v.toNat _)
  dsimp only [loopInv]
  refine Entails.trans ?_ (sepExists_intro _ v)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine pure_sepConj_intro_left ?_ (by simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]; sep_perm)
  refine ⟨rfl, by simp [digits], ?_⟩
  dsimp only [progArch, midArch, arm64V4Arch, ext, hexExt,
    Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr, lutAddr]
  simp [List.length_nil]

/-! ## Public Exports: 1. `<u8 as core::fmt::UpperHex>::fmt` -/

public theorem upper_hex_u8_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatUpperHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmt") ctx
      (fmtHex8ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact hex_conseq_param (u8UpperHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmt"]
public theorem upper_hex_u8_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsg_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_8UpperHex3fmt") ctx
      (upperHexU8Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact hex_conseq_unpadded vt 32 valPtr fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s
    (u8UpperHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatUpperHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

/-! ## Public Exports: 2–4. `<i16 as LowerHex/UpperHex>`, `<u16 as UpperHex>` -/

private theorem i16LowerHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatLowerHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatLowerHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom.id) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU16 valPtr vdq v ∗ postFmt rb'.x0 } := by
  refine hex16_flex_ok rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom.id
    core_fmt_hex_extra_cst16_off80Atom lowerHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_lower_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine i16LowerHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [i16LowerHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hexStackOf] using hSig) hCall
    simpa [hexSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [i16LowerHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

public theorem lower_hex_i16_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmt") ctx
      (fmtHex16ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact hex_conseq_param (i16LowerHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmt"]
public theorem lower_hex_i16_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsn_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8LowerHex3fmt") ctx
      (lowerHexU16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact hex_conseq_unpadded vt 32 valPtr fmtPtr dataPtr fdq flags prec (formatLowerHexNat v.toNat) s
    (i16LowerHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatLowerHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

private theorem i16UpperHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatUpperHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom.id) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU16 valPtr vdq v ∗ postFmt rb'.x0 } := by
  refine hex16_flex_ok rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom.id
    core_fmt_hex_extra_cst16_offf0Atom upperHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_upper_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine i16UpperHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [i16UpperHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hexStackOf] using hSig) hCall
    simpa [hexSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [i16UpperHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

public theorem upper_hex_i16_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatUpperHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmt") ctx
      (fmtHex16ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact hex_conseq_param (i16UpperHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmt"]
public theorem upper_hex_i16_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsp_NtNtCs2kXltWtc1W_4core3fmt3numsNtB7_8UpperHex3fmt") ctx
      (upperHexU16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact hex_conseq_unpadded vt 32 valPtr fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s
    (i16UpperHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatUpperHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

private theorem u16UpperHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatUpperHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom.id) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU16 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU16 valPtr vdq v ∗ postFmt rb'.x0 } := by
  refine hex16_flex_ok rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom.id
    core_fmt_hex_extra_cst16_offf0Atom upperHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_upper_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine u16UpperHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [u16UpperHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hexStackOf] using hSig) hCall
    simpa [hexSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [u16UpperHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

public theorem upper_hex_u16_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatUpperHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmt") ctx
      (fmtHex16ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact hex_conseq_param (u16UpperHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmt"]
public theorem upper_hex_u16_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXso_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8UpperHex3fmt") ctx
      (upperHexU16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact hex_conseq_unpadded vt 32 valPtr fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s
    (u16UpperHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatUpperHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

/-! ## Public Exports: 5–6. `<i32 as LowerHex/UpperHex>` -/

private theorem i32LowerHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatLowerHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatLowerHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom.id) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU32 valPtr vdq v ∗ postFmt rb'.x0 } := by
  refine hex32_flex_ok rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom.id
    core_fmt_hex_extra_cst16_off80Atom lowerHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_lower_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine i32LowerHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [i32LowerHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hexStackOf] using hSig) hCall
    simpa [hexSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [i32LowerHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

public theorem lower_hex_i32_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatLowerHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmt") ctx
      (fmtHex32ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact hex_conseq_param (i32LowerHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmt"]
public theorem lower_hex_i32_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmt" =
      pl.atomAddr rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_off80Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsv_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8LowerHex3fmt") ctx
      (lowerHexI32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact hex_conseq_unpadded vt 32 valPtr fmtPtr dataPtr fdq flags prec (formatLowerHexNat v.toNat) s
    (i32LowerHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatLowerHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

private theorem i32UpperHex_flex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (postFmt : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : ∀ d : { p : BitVec 64 // p.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 },
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (padIntegralFlexSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId) d.1
          (formatUpperHexNat v.toNat) preFmt postFmt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom.id) ctx
      { stackNeed := 32 + padStack
        pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ preFmt
        post := fun _ rb' => ptsToU32 valPtr vdq v ∗ postFmt rb'.x0 } := by
  refine hex32_flex_ok rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom.id
    core_fmt_hex_extra_cst16_offf0Atom upperHexLut padStack valPtr fmtPtr vdq v preFmt postFmt
    hlut rfl (by decide) hex_extra_upper_lut_bytes rfl hpad fun envCtx hSym _ hCalls => ?_
  refine i32UpperHexFmt_lowerSoundWith onExit pl ctx envCtx padStack (fun _ => padStack)
    hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [i32UpperHexFmt_hints, List.mem_singleton] at hMem; subst hMem
    refine ⟨rfl, ?_⟩
    have hC := hCalls 2 1 calleeCc sig spec hLk (by simpa [hexStackOf] using hSig) hCall
    simpa [hexSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hC
  · intro desc hMem
    simp only [i32UpperHexFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      (simp [hSym, hexExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, hexSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]; try rfl)

public theorem upper_hex_i32_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hpad : AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr (pl.atomAddr hexExtraPrefixAtomId)
        (formatUpperHexNat v.toNat) preFmt retBool postFmt)) :
    AbiCallOk onExit (pl.symAddr "_RNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmt") ctx
      (fmtHex32ParamSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact hex_conseq_param (i32UpperHex_flex_ok padStack valPtr fmtPtr vdq v preFmt _
    hcode hven hlut (padIntegralFlex_of_param hpad))

@[fn_spec "_RNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmt"]
public theorem upper_hex_i32_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hsym : pl.symAddr "_RNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmt" =
      pl.atomAddr rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom pl)
    (hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded core_fmt_hex_extra_cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXsx_NtNtCs2kXltWtc1W_4core3fmt3numlNtB7_8UpperHex3fmt") ctx
      (upperHexU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact hex_conseq_unpadded vt 32 valPtr fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s
    (i32UpperHex_flex_ok (Nat.max 160 vt.stackNeed) valPtr fmtPtr vdq v _ _ hcode hven hlut
      (padIntegralFlex_of_anyPrefix vt fmtPtr dataPtr (pl.atomAddr hexExtraPrefixAtomId)
        fdq flags prec (formatUpperHexNat v.toNat) s hsym_pad hcode_pad hcode_wp hven_wp))

end VerifiedLibraries.RustStd
