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
public import VerifiedLibraries.RustStd.Proofs.Pure.CaseConversionPure
public import VerifiedLibraries.RustStd.Proofs.Unicode.ConversionsLookup
import ProofLib.Arm64.ABI.RodataReloc
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Unicode.ConversionsToLowerDecomp
import VerifiedLibraries.RustStd.Generated.Unicode.ConversionsToUpperDecomp
import VerifiedLibraries.RustStd.Generated.Unicode.ToCaseIterNextDecomp

/-!
# `core::unicode` Case Conversions & Case-Iterator Verification (ProofLib V5)

Placement-generic ProofLib V5 (`MidProg`) proofs for:
- `core::unicode::unicode_data::conversions::to_lower` (full Unicode via `LOWERCASE_LUT` +
  `conversions::lookup`, and zero-ROData fast path for `c < 192`);
- `core::unicode::unicode_data::conversions::to_upper` (full Unicode via `UPPERCASE_LUT` +
  `conversions::lookup`, and zero-ROData fast path for `c < 181`);
- `<core::char::{ToUppercase, ToLowercase, ToTitlecase, ToCasefold} as Iterator>::next`
  (general `[start, stop)` iterator step + 1-element `[0, 1]` corollary).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.Core.V5 ProofLib.Arm64.V5
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Unicode.ConversionsToLowerDecomp
open VerifiedLibraries.RustStd.Generated.Unicode.ConversionsToUpperDecomp
open VerifiedLibraries.RustStd.Generated.Unicode.ToCaseIterNextDecomp

public section

/-! ## 1. Concrete Rust `LOWERCASE_LUT` / `UPPERCASE_LUT` Models & Specifications -/

/-- Decoded plane-0 table for `LOWERCASE_LUT`. -/
@[expose] def rustLowercasePlane0 : PlaneTable :=
  decodePlaneTable
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom.bytes
    cst8_off30Atom.bytes

/-- Decoded plane-1 table for `LOWERCASE_LUT` (empty special-case slice). -/
@[expose] def rustLowercasePlane1 : PlaneTable :=
  decodePlaneTable
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom.bytes
    []

/-- Decoded plane-0 table for `UPPERCASE_LUT`. -/
@[expose] def rustUppercasePlane0 : PlaneTable :=
  decodePlaneTable
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom.bytes
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom.bytes

/-- Decoded plane-1 table for `UPPERCASE_LUT` (empty special-case slice). -/
@[expose] def rustUppercasePlane1 : PlaneTable :=
  decodePlaneTable
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom.bytes
    []

/-- Full Unicode lowercase mapping (`[u32; 3]`) matching Rust `conversions::to_lower`. -/
@[expose] def rustToLower (c : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  toLowerMapped rustLowercasePlane0 rustLowercasePlane1 c

/-- Full Unicode uppercase mapping (`[u32; 3]`) matching Rust `conversions::to_upper`. -/
@[expose] def rustToUpper (c : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  toUpperMapped rustUppercasePlane0 rustUppercasePlane1 c

/-- Little-endian 12-byte encoding of a `[u32; 3]` case-conversion result. -/
@[expose] def caseTripleBytes (r : BitVec 32 × BitVec 32 × BitVec 32) : List (BitVec 8) :=
  AsmCore.leBytes32 r.1 ++ AsmCore.leBytes32 r.2.1 ++ AsmCore.leBytes32 r.2.2

theorem rustToLower_lt_192 {c : BitVec 32} (hc : c.toNat < 192) :
    rustToLower c = (asciiLowerBv32 c, 0#32, 0#32) :=
  toLower_lt_192 rustLowercasePlane0 rustLowercasePlane1 hc

theorem rustToUpper_lt_181 {c : BitVec 32} (hc : c.toNat < 181) :
    rustToUpper c = (asciiUpperBv32 c, 0#32, 0#32) :=
  toUpper_lt_181 rustUppercasePlane0 rustUppercasePlane1 hc

theorem rustLowercasePlane0_wf : PlaneTableWf rustLowercasePlane0 :=
  validPlaneTable_sound (by decide +kernel)

theorem rustLowercasePlane1_wf : PlaneTableWf rustLowercasePlane1 :=
  validPlaneTable_sound (by decide +kernel)

theorem rustUppercasePlane0_wf : PlaneTableWf rustUppercasePlane0 :=
  validPlaneTable_sound (by decide +kernel)

theorem rustUppercasePlane1_wf : PlaneTableWf rustUppercasePlane1 :=
  validPlaneTable_sound (by decide +kernel)

/-- All read-only data atoms backing `LOWERCASE_LUT`. -/
@[expose] def LowercaseLutAtomsLoaded (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom pl ∗
  RODataAtomLoaded cst8_off30Atom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom pl

instance instSepPersistentLowercaseLutAtomsLoaded (pl : LinkPlacement) :
    SepPersistent (LowercaseLutAtomsLoaded pl) := by
  unfold LowercaseLutAtomsLoaded; infer_instance

/-- All read-only data atoms backing `UPPERCASE_LUT`. -/
@[expose] def UppercaseLutAtomsLoaded (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom pl

instance instSepPersistentUppercaseLutAtomsLoaded (pl : LinkPlacement) :
    SepPersistent (UppercaseLutAtomsLoaded pl) := by
  unfold UppercaseLutAtomsLoaded; infer_instance

/-- Full Unicode `CallSpec` for `core::unicode::unicode_data::conversions::to_lower`. -/
@[expose] def toLowerCallSpec (sretPtr : BitVec 64) (c : BitVec 32) : CallSpec :=
  CallSpec.sret1 (stackNeed := 48) (flavor := .sysv)
    (fun sret a0 =>
      ⌜sret = sretPtr ∧ a0.truncate 32 = c⌝ ∗
      ptsToUninit sretPtr 12)
    (fun _ _ =>
      ptsTo sretPtr .full (caseTripleBytes (rustToLower c)))

/-- Full Unicode `AbiSpec` for `core::unicode::unicode_data::conversions::to_lower`. -/
@[expose] def toLowerSpec (sretPtr : BitVec 64) (c : BitVec 32) : AbiSpec :=
  (toLowerCallSpec sretPtr c).toAbiSpec

/-- Zero-ROData fast-path `CallSpec` for `conversions::to_lower` on `c < 192`. -/
@[expose] def toLowerAsciiCallSpec (sretPtr : BitVec 64) (c : BitVec 32) : CallSpec :=
  CallSpec.sret1 (stackNeed := 48) (flavor := .sysv)
    (fun sret a0 =>
      ⌜sret = sretPtr ∧ a0.truncate 32 = c ∧ c.toNat < 192⌝ ∗
      ptsToUninit sretPtr 12)
    (fun _ _ =>
      ptsTo sretPtr .full (caseTripleBytes (asciiLowerBv32 c, 0#32, 0#32)))

/-- Zero-ROData fast-path `AbiSpec` for `conversions::to_lower` on `c < 192`. -/
@[expose] def toLowerAsciiSpec (sretPtr : BitVec 64) (c : BitVec 32) : AbiSpec :=
  (toLowerAsciiCallSpec sretPtr c).toAbiSpec

/-- Full Unicode `CallSpec` for `core::unicode::unicode_data::conversions::to_upper`. -/
@[expose] def toUpperCallSpec (sretPtr : BitVec 64) (c : BitVec 32) : CallSpec :=
  CallSpec.sret1 (stackNeed := 48) (flavor := .sysv)
    (fun sret a0 =>
      ⌜sret = sretPtr ∧ a0.truncate 32 = c⌝ ∗
      ptsToUninit sretPtr 12)
    (fun _ _ =>
      ptsTo sretPtr .full (caseTripleBytes (rustToUpper c)))

/-- Full Unicode `AbiSpec` for `core::unicode::unicode_data::conversions::to_upper`. -/
@[expose] def toUpperSpec (sretPtr : BitVec 64) (c : BitVec 32) : AbiSpec :=
  (toUpperCallSpec sretPtr c).toAbiSpec

/-- Zero-ROData fast-path `CallSpec` for `conversions::to_upper` on `c < 181`. -/
@[expose] def toUpperAsciiCallSpec (sretPtr : BitVec 64) (c : BitVec 32) : CallSpec :=
  CallSpec.sret1 (stackNeed := 48) (flavor := .sysv)
    (fun sret a0 =>
      ⌜sret = sretPtr ∧ a0.truncate 32 = c ∧ c.toNat < 181⌝ ∗
      ptsToUninit sretPtr 12)
    (fun _ _ =>
      ptsTo sretPtr .full (caseTripleBytes (asciiUpperBv32 c, 0#32, 0#32)))

/-- Zero-ROData fast-path `AbiSpec` for `conversions::to_upper` on `c < 181`. -/
@[expose] def toUpperAsciiSpec (sretPtr : BitVec 64) (c : BitVec 32) : AbiSpec :=
  (toUpperAsciiCallSpec sretPtr c).toAbiSpec

/-- General `[start, stop)` `CallSpec` for `<To{Upper,Lower,Title,Casefold}case as Iterator>::next`. -/
@[expose] def toCaseIterNextCallSpec (itPtr : BitVec 64) (st : CaseIterState) : CallSpec :=
  CallSpec.fn1 (stackNeed := 0) (flavor := .sysv)
    (fun a0 =>
      ⌜a0 = itPtr ∧ st.start ≤ st.stop ∧ st.stop ≤ 3⌝ ∗
      ptsTo itPtr .full st.encode)
    (fun _ ret =>
      ⌜ret = BitVec.zeroExtend 64 st.retWord⌝ ∗
      ptsTo itPtr .full st.step.2.encode)

/-- General `[start, stop)` `AbiSpec` for `<To{Upper,Lower,Title,Casefold}case as Iterator>::next`. -/
@[expose] def toCaseIterNextSpec (itPtr : BitVec 64) (st : CaseIterState) : AbiSpec :=
  (toCaseIterNextCallSpec itPtr st).toAbiSpec

/-- 1-element `[0, 1]` `CallSpec` corollary for `<To{Upper,Lower,Title,Casefold}case as Iterator>::next`. -/
@[expose] def toCaseIterNextOneCallSpec (itPtr : BitVec 64) (c0 : BitVec 32) : CallSpec :=
  CallSpec.fn1 (stackNeed := 0) (flavor := .sysv)
    (fun a0 =>
      ⌜a0 = itPtr⌝ ∗
      ptsTo itPtr .full
        (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 1#64 ++
         AsmCore.leBytes32 c0 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32))
    (fun _ ret =>
      ⌜ret = BitVec.zeroExtend 64 c0⌝ ∗
      ptsTo itPtr .full
        (AsmCore.leBytes64 1#64 ++ AsmCore.leBytes64 1#64 ++
         AsmCore.leBytes32 c0 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32))

/-- 1-element `[0, 1]` `AbiSpec` corollary for `<To{Upper,Lower,Title,Casefold}case as Iterator>::next`. -/
@[expose] def toCaseIterNextOneSpec (itPtr : BitVec 64) (c0 : BitVec 32) : AbiSpec :=
  (toCaseIterNextOneCallSpec itPtr c0).toAbiSpec

end

/-! ## 2. `RODataAtomLoaded` → `CaseLutLoaded` Bridges -/

private theorem lower_p0_ranges_len : rustLowercasePlane0.ranges.length = 172 := by decide +kernel
private theorem lower_p0_specials_len : rustLowercasePlane0.specials.length = 1 := by decide +kernel
private theorem lower_p1_ranges_len : rustLowercasePlane1.ranges.length = 12 := by decide +kernel
private theorem lower_p1_specials_len : rustLowercasePlane1.specials.length = 0 := rfl

private theorem upper_p0_ranges_len : rustUppercasePlane0.ranges.length = 185 := by decide +kernel
private theorem upper_p0_specials_len : rustUppercasePlane0.specials.length = 102 := by decide +kernel
private theorem upper_p1_ranges_len : rustUppercasePlane1.ranges.length = 12 := by decide +kernel
private theorem upper_p1_specials_len : rustUppercasePlane1.specials.length = 0 := rfl

private theorem pers_and_extract {P Q R : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q) (h2 : P ⊢ R) : P ⊢ Q ∗ R :=
  Entails.trans (Entails.of_eq (pers_dup P)) (sepConj_mono h1 h2)

private theorem roData_extract_atom_abs64 (atom : ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (targetId : AtomId)
    (hchk : checkRODataRelocs atom = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := .atom targetId 0, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (pl.atomAddr targetId) := by
  have h := roDataAtomLoaded_extract_abs64 atom pl off (.atom targetId 0) 0 hchk hrel
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

private theorem readSlice_lut64 (p0 p1 p2 : BitVec 64) (s8 s24 s40 : List (BitVec 8))
    (h8 : s8.length = 8) (h24 : s24.length = 8) :
    let full := AsmCore.leBytes64 p0 ++ s8 ++ AsmCore.leBytes64 p1 ++ s24 ++ AsmCore.leBytes64 p2 ++ s40
    readSlice full 8 8 = s8 ∧
    readSlice full 24 8 = s24 ∧
    readSlice full 40 8 = s40.take 8 ∧
    readSlice full 48 8 = (s40.drop 8).take 8 ∧
    readSlice full 56 8 = (s40.drop 16).take 8 := by
  have hl0 : (AsmCore.leBytes64 p0).length = 8 := by simp
  have hl1 : (AsmCore.leBytes64 p1).length = 8 := by simp
  have hl2 : (AsmCore.leBytes64 p2).length = 8 := by simp
  simp only [readSlice, List.append_assoc]
  have hd : ∀ (k : Nat) (xs ys : List (BitVec 8)), xs.length ≤ k →
      (xs ++ ys).drop k = ys.drop (k - xs.length) := fun k xs ys hle => by
    rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd 8 _ _ (by omega), hl0, show 8 - 8 = 0 by omega, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [hd 24 _ _ (by omega), hl0, show 24 - 8 = 16 by omega,
      hd 16 _ _ (by omega), h8, show 16 - 8 = 8 by omega,
      hd 8 _ _ (by omega), hl1, show 8 - 8 = 0 by omega, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [hd 40 _ _ (by omega), hl0, show 40 - 8 = 32 by omega,
      hd 32 _ _ (by omega), h8, show 32 - 8 = 24 by omega,
      hd 24 _ _ (by omega), hl1, show 24 - 8 = 16 by omega,
      hd 16 _ _ (by omega), h24, show 16 - 8 = 8 by omega,
      hd 8 _ _ (by omega), hl2, show 8 - 8 = 0 by omega, List.drop_zero]
  · rw [hd 48 _ _ (by omega), hl0, show 48 - 8 = 40 by omega,
      hd 40 _ _ (by omega), h8, show 40 - 8 = 32 by omega,
      hd 32 _ _ (by omega), hl1, show 32 - 8 = 24 by omega,
      hd 24 _ _ (by omega), h24, show 24 - 8 = 16 by omega,
      hd 16 _ _ (by omega), hl2, show 16 - 8 = 8 by omega]
  · rw [hd 56 _ _ (by omega), hl0, show 56 - 8 = 48 by omega,
      hd 48 _ _ (by omega), h8, show 48 - 8 = 40 by omega,
      hd 40 _ _ (by omega), hl1, show 40 - 8 = 32 by omega,
      hd 32 _ _ (by omega), h24, show 32 - 8 = 24 by omega,
      hd 24 _ _ (by omega), hl2, show 24 - 8 = 16 by omega]

private theorem roData_encodeRanges (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by decide +kernel)
    (hlen : atom.bytes.length = atom.size := by decide +kernel)
    (hmod : atom.bytes.length % 6 = 0 := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (encodeRanges (decodeRangeBytes atom.bytes)) := by
  rw [encodeRanges_decodeRangeBytes hmod]
  exact roDataAtomLoaded_noRelocs hnorel hlen

private theorem roData_encodeSpecials (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by decide +kernel)
    (hlen : atom.bytes.length = atom.size := by decide +kernel)
    (hmod : atom.bytes.length % 8 = 0 := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (encodeSpecials (decodeSpecialBytes atom.bytes)) := by
  rw [encodeSpecials_decodeSpecialBytes hmod]
  exact roDataAtomLoaded_noRelocs hnorel hlen

public theorem lowercaseLutAtomsLoaded_to_caseLutLoaded (pl : LinkPlacement) :
    LowercaseLutAtomsLoaded pl ⊢
      CaseLutLoaded
        (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom.id)
        (pl.atomAddr cst8_off30Atom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom.id)
        2#64
        rustLowercasePlane0 rustLowercasePlane1 := by
  let lut := rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom
  let a260 := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom
  let aCst := cst8_off30Atom
  let a262 := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom
  unfold LowercaseLutAtomsLoaded CaseLutLoaded PlaneLutLoaded
  rw [lower_p0_ranges_len, lower_p0_specials_len, lower_p1_ranges_len, lower_p1_specials_len]
  simp only [show rustLowercasePlane0.ranges.isEmpty = false by decide +kernel,
    show rustLowercasePlane0.specials.isEmpty = false by decide +kernel,
    show rustLowercasePlane1.ranges.isEmpty = false by decide +kernel,
    show rustLowercasePlane1.specials.isEmpty = true by rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hReal : realizeRODataBytes lut pl =
      AsmCore.leBytes64 (pl.resolveTarget (.atom a260.id 0) 0) ++
      ((lut.bytes.drop 8).take 8) ++
      AsmCore.leBytes64 (pl.resolveTarget (.atom aCst.id 0) 0) ++
      ((lut.bytes.drop 24).take 8) ++
      AsmCore.leBytes64 (pl.resolveTarget (.atom a262.id 0) 0) ++
      ((lut.bytes.drop 40).take 24) := by
    simp only [realizeRODataBytes, roDataChunks, realizeDataRelocChunk,
      absDataRelocWidth, lut, rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom,
      a260, aCst, a262, List.append_assoc]
    rfl
  have hSlices := readSlice_lut64
    (pl.resolveTarget (.atom a260.id 0) 0)
    (pl.resolveTarget (.atom aCst.id 0) 0)
    (pl.resolveTarget (.atom a262.id 0) 0)
    ((lut.bytes.drop 8).take 8) ((lut.bytes.drop 24).take 8) ((lut.bytes.drop 40).take 24)
    (by decide) (by decide)
  rw [← hReal] at hSlices
  have h0 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id) .discarded (pl.atomAddr a260.id) := by
    simpa [BitVec.add_zero] using roData_extract_atom_abs64 lut pl 0 a260.id
  have h8 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 8#64) .discarded (BitVec.ofNat 64 172) := by
    have h := roDataAtomLoaded_extract_subslice lut pl 8 8
    rw [hSlices.1, show (lut.bytes.drop 8).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 172) by decide] at h
    exact h
  have h16 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 16#64) .discarded (pl.atomAddr aCst.id) :=
    roData_extract_atom_abs64 lut pl 16 aCst.id
  have h24 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 24#64) .discarded (BitVec.ofNat 64 1) := by
    have h := roDataAtomLoaded_extract_subslice lut pl 24 8
    rw [hSlices.2.1, show (lut.bytes.drop 24).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 1) by decide] at h
    exact h
  have h32 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64) .discarded (pl.atomAddr a262.id) :=
    roData_extract_atom_abs64 lut pl 32 a262.id
  have h40 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64 + 8#64) .discarded (BitVec.ofNat 64 12) := by
    rw [show pl.atomAddr lut.id + 32#64 + 8#64 = pl.atomAddr lut.id + BitVec.ofNat 64 40 by bv_omega]
    have h := roDataAtomLoaded_extract_subslice lut pl 40 8
    rw [hSlices.2.2.1, show ((lut.bytes.drop 40).take 24).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 12) by decide] at h
    exact h
  have h48 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64 + 16#64) .discarded 2#64 := by
    rw [show pl.atomAddr lut.id + 32#64 + 16#64 = pl.atomAddr lut.id + BitVec.ofNat 64 48 by bv_omega]
    have h := roDataAtomLoaded_extract_subslice lut pl 48 8
    rw [hSlices.2.2.2.1, show (((lut.bytes.drop 40).take 24).drop 8).take 8 = AsmCore.leBytes64 2#64 by decide] at h
    exact h
  have h56 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64 + 24#64) .discarded (BitVec.ofNat 64 0) := by
    rw [show pl.atomAddr lut.id + 32#64 + 24#64 = pl.atomAddr lut.id + BitVec.ofNat 64 56 by bv_omega]
    have h := roDataAtomLoaded_extract_subslice lut pl 56 8
    rw [hSlices.2.2.2.2, show (((lut.bytes.drop 40).take 24).drop 16).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 0) by decide] at h
    exact h
  have hLut := pers_and_extract h0 (pers_and_extract h8 (pers_and_extract h16
    (pers_and_extract h24 (pers_and_extract h32 (pers_and_extract h40 (pers_and_extract h48 h56))))))
  have h260 : RODataAtomLoaded a260 pl ⊢
      ptsTo (pl.atomAddr a260.id) .discarded (encodeRanges rustLowercasePlane0.ranges) :=
    roData_encodeRanges a260 pl
  have hCst : RODataAtomLoaded aCst pl ⊢
      ptsTo (pl.atomAddr aCst.id) .discarded (encodeSpecials rustLowercasePlane0.specials) :=
    roData_encodeSpecials aCst pl
  have h262 : RODataAtomLoaded a262 pl ⊢
      ptsTo (pl.atomAddr a262.id) .discarded (encodeRanges rustLowercasePlane1.ranges) :=
    roData_encodeRanges a262 pl
  refine Entails.trans (sepConj_mono hLut (sepConj_mono h260 (sepConj_mono hCst h262))) ?_
  sep_perm

public theorem uppercaseLutAtomsLoaded_to_caseLutLoaded (pl : LinkPlacement) :
    UppercaseLutAtomsLoaded pl ⊢
      CaseLutLoaded
        (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom.id)
        2#64
        rustUppercasePlane0 rustUppercasePlane1 := by
  let lut := rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom
  let a265 := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom
  let a266 := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom
  let a267 := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom
  unfold UppercaseLutAtomsLoaded CaseLutLoaded PlaneLutLoaded
  rw [upper_p0_ranges_len, upper_p0_specials_len, upper_p1_ranges_len, upper_p1_specials_len]
  simp only [show rustUppercasePlane0.ranges.isEmpty = false by decide +kernel,
    show rustUppercasePlane0.specials.isEmpty = false by decide +kernel,
    show rustUppercasePlane1.ranges.isEmpty = false by decide +kernel,
    show rustUppercasePlane1.specials.isEmpty = true by rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hReal : realizeRODataBytes lut pl =
      AsmCore.leBytes64 (pl.resolveTarget (.atom a265.id 0) 0) ++
      ((lut.bytes.drop 8).take 8) ++
      AsmCore.leBytes64 (pl.resolveTarget (.atom a266.id 0) 0) ++
      ((lut.bytes.drop 24).take 8) ++
      AsmCore.leBytes64 (pl.resolveTarget (.atom a267.id 0) 0) ++
      ((lut.bytes.drop 40).take 24) := by
    simp only [realizeRODataBytes, roDataChunks, realizeDataRelocChunk,
      absDataRelocWidth, lut, rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom,
      a265, a266, a267, List.append_assoc]
    rfl
  have hSlices := readSlice_lut64
    (pl.resolveTarget (.atom a265.id 0) 0)
    (pl.resolveTarget (.atom a266.id 0) 0)
    (pl.resolveTarget (.atom a267.id 0) 0)
    ((lut.bytes.drop 8).take 8) ((lut.bytes.drop 24).take 8) ((lut.bytes.drop 40).take 24)
    (by decide) (by decide)
  rw [← hReal] at hSlices
  have h0 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id) .discarded (pl.atomAddr a265.id) := by
    simpa [BitVec.add_zero] using roData_extract_atom_abs64 lut pl 0 a265.id
  have h8 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 8#64) .discarded (BitVec.ofNat 64 185) := by
    have h := roDataAtomLoaded_extract_subslice lut pl 8 8
    rw [hSlices.1, show (lut.bytes.drop 8).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 185) by decide] at h
    exact h
  have h16 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 16#64) .discarded (pl.atomAddr a266.id) :=
    roData_extract_atom_abs64 lut pl 16 a266.id
  have h24 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 24#64) .discarded (BitVec.ofNat 64 102) := by
    have h := roDataAtomLoaded_extract_subslice lut pl 24 8
    rw [hSlices.2.1, show (lut.bytes.drop 24).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 102) by decide] at h
    exact h
  have h32 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64) .discarded (pl.atomAddr a267.id) :=
    roData_extract_atom_abs64 lut pl 32 a267.id
  have h40 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64 + 8#64) .discarded (BitVec.ofNat 64 12) := by
    rw [show pl.atomAddr lut.id + 32#64 + 8#64 = pl.atomAddr lut.id + BitVec.ofNat 64 40 by bv_omega]
    have h := roDataAtomLoaded_extract_subslice lut pl 40 8
    rw [hSlices.2.2.1, show ((lut.bytes.drop 40).take 24).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 12) by decide] at h
    exact h
  have h48 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64 + 16#64) .discarded 2#64 := by
    rw [show pl.atomAddr lut.id + 32#64 + 16#64 = pl.atomAddr lut.id + BitVec.ofNat 64 48 by bv_omega]
    have h := roDataAtomLoaded_extract_subslice lut pl 48 8
    rw [hSlices.2.2.2.1, show (((lut.bytes.drop 40).take 24).drop 8).take 8 = AsmCore.leBytes64 2#64 by decide] at h
    exact h
  have h56 : RODataAtomLoaded lut pl ⊢
      ptsToU64 (pl.atomAddr lut.id + 32#64 + 24#64) .discarded (BitVec.ofNat 64 0) := by
    rw [show pl.atomAddr lut.id + 32#64 + 24#64 = pl.atomAddr lut.id + BitVec.ofNat 64 56 by bv_omega]
    have h := roDataAtomLoaded_extract_subslice lut pl 56 8
    rw [hSlices.2.2.2.2, show (((lut.bytes.drop 40).take 24).drop 16).take 8 = AsmCore.leBytes64 (BitVec.ofNat 64 0) by decide] at h
    exact h
  have hLut := pers_and_extract h0 (pers_and_extract h8 (pers_and_extract h16
    (pers_and_extract h24 (pers_and_extract h32 (pers_and_extract h40 (pers_and_extract h48 h56))))))
  have h265 : RODataAtomLoaded a265 pl ⊢
      ptsTo (pl.atomAddr a265.id) .discarded (encodeRanges rustUppercasePlane0.ranges) :=
    roData_encodeRanges a265 pl
  have h266 : RODataAtomLoaded a266 pl ⊢
      ptsTo (pl.atomAddr a266.id) .discarded (encodeSpecials rustUppercasePlane0.specials) :=
    roData_encodeSpecials a266 pl
  have h267 : RODataAtomLoaded a267 pl ⊢
      ptsTo (pl.atomAddr a267.id) .discarded (encodeRanges rustUppercasePlane1.ranges) :=
    roData_encodeRanges a267 pl
  refine Entails.trans (sepConj_mono hLut (sepConj_mono h265 (sepConj_mono h266 h267))) ?_
  sep_perm

/-! ## 3. Shared Memory & Bitvector Helpers -/

private theorem ptsTo_append_4 (a : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 4) (h2 : bs2.length ≤ 2 ^ 64 - 4) :
    ptsTo a dq (bs1 ++ bs2) = ptsTo a dq bs1 ∗ ptsTo (a + 4#64) dq bs2 := by
  have h := ptsTo_append (addr := a) (dq := dq) (bs1 := bs1) (bs2 := bs2) (by omega)
  rw [h1] at h; exact h

private theorem ptsTo_append_8 (a : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 8) (h2 : bs2.length ≤ 2 ^ 64 - 8) :
    ptsTo a dq (bs1 ++ bs2) = ptsTo a dq bs1 ∗ ptsTo (a + 8#64) dq bs2 := by
  have h := ptsTo_append (addr := a) (dq := dq) (bs1 := bs1) (bs2 := bs2) (by omega)
  rw [h1] at h; exact h

private theorem leBytes64_zero_eq :
    AsmCore.leBytes64 0#64 = AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32 := by
  decide

private theorem ptsTo_caseTriple_of_u32_u64_zero (a : BitVec 64) (r0 : BitVec 32) :
    ptsTo a .full (AsmCore.leBytes32 r0) ∗ ptsTo (a + 4#64) .full (AsmCore.leBytes64 0#64) ⊢
      ptsTo a .full (caseTripleBytes (r0, 0#32, 0#32)) := by
  unfold caseTripleBytes
  rw [leBytes64_zero_eq, List.append_assoc, ← ptsTo_append_4 a .full _ _ (by simp) (by simp)]
  exact Entails.refl _

private theorem word64_of_leBytes32_pair (r0 r1 : BitVec 32) :
    AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0) =
      AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1 := by
  have h := leBytes64_word64OfBytesLE (xs := AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) (off := 0) (by simp)
  rw [List.drop_zero, List.take_of_length_le (by simp)] at h
  exact h

private theorem ptsTo_caseTriple_of_u64_u32 (a : BitVec 64) (r0 r1 r2 : BitVec 32) :
    ptsTo a .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
    ptsTo (a + 8#64) .full (AsmCore.leBytes32 r2) ⊢
      ptsTo a .full (caseTripleBytes (r0, r1, r2)) := by
  unfold caseTripleBytes
  rw [word64_of_leBytes32_pair, ← ptsTo_append_8 a .full _ _ (by simp) (by simp)]
  exact Entails.refl _

private theorem ptsTo_u32_u64_zero_repack_8_4 (a : BitVec 64) (r0 : BitVec 32) :
    ptsTo a .full (AsmCore.leBytes32 r0) ∗ ptsTo (a + 4#64) .full (AsmCore.leBytes64 0#64) ⊢
      ptsTo a .full (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 0#32) ∗
      ptsTo (a + 8#64) .full (AsmCore.leBytes32 0#32) := by
  refine Entails.trans (ptsTo_caseTriple_of_u32_u64_zero a r0) ?_
  unfold caseTripleBytes
  rw [ptsTo_append_8 a .full (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 0#32) (AsmCore.leBytes32 0#32)
    (by simp) (by simp)]
  exact Entails.refl _

private theorem bv32_cmn1_eq_iff (x : BitVec 32) :
    (x + 1#32 == 0#32) = decide (x = 0xffffffff#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

private theorem bv32_ascii_lower_branch (c : BitVec 32) :
    (if (c - 65#32).ult 26#32 = true then c ||| 0x20#32 else c) = asciiLowerBv32 c := by
  unfold asciiLowerBv32
  have h : (c - 65#32).ult 26#32 = decide (c - 65#32 < 26#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.lt_def]
  rw [h]

private theorem bv32_ascii_upper_branch (c : BitVec 32) :
    (if (c - 97#32).ult 26#32 = true then c &&& 0x5f#32 else c) = asciiUpperBv32 c := by
  unfold asciiUpperBv32
  have h : (c - 97#32).ult 26#32 = decide (c - 97#32 < 26#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.lt_def]
  rw [h]

/-! ## 4. `<To{Upper,Lower,Title,Casefold}case as Iterator>::next` (V5 `MidProg`) -/

private def iterNextSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | _ => pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id

private abbrev iterNextExt (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.empty (iterNextSymAddr pl) toCaseIterNext_ccTable

private def iterNextProg : MidProg :=
  MidProg.add MidProg.empty 0
    { fn := toCaseIterNext_l2, cc := 0,
      abPred := FrameChunksAbLayout toCaseIterNext_hints.frameSize toCaseIterNext_hints.chunks }

private def iterNextCfg : arm64V4Arch.CallCfg :=
  ({ tlsBase := 0#64 } : Arm64CallCfg)

private theorem iterState_split (p : BitVec 64) (st : CaseIterState) :
    ptsTo p .full st.encode =
      ptsTo p .full (AsmCore.leBytes64 (BitVec.ofNat 64 st.start)) ∗
      ptsTo (p + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 st.stop)) ∗
      ptsTo (p + 16#64) .full (AsmCore.leBytes32 st.buf0) ∗
      ptsTo (p + 20#64) .full (AsmCore.leBytes32 st.buf1) ∗
      ptsTo (p + 24#64) .full (AsmCore.leBytes32 st.buf2) := by
  unfold CaseIterState.encode
  simp only [List.append_assoc]
  rw [ptsTo_append_8 p .full _ _ (by simp) (by simp)]
  rw [ptsTo_append_8 (p + 8#64) .full _ _ (by simp) (by simp)]
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega]
  rw [ptsTo_append_4 (p + 16#64) .full _ _ (by simp) (by simp)]
  rw [show p + 16#64 + 4#64 = p + 20#64 by bv_omega]
  rw [ptsTo_append_4 (p + 20#64) .full _ _ (by simp) (by simp)]
  rw [show p + 20#64 + 4#64 = p + 24#64 by bv_omega]

private theorem iterNext_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (itPtr : BitVec 64) (st : CaseIterState) (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 1 1 (toCaseIterNextCallSpec itPtr st)).pre args ⊢
      wpProgCall arm64V4Arch .erased iterNextProg (iterNextExt pl) iterNextCfg
        (fun o _ => onExit o) 0 0 args
        ((V4CallSpec.ofCallSpecExact 0 1 1 (toCaseIterNextCallSpec itPtr st)).post args) := by
  prog_inline
  intro ab _
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, toCaseIterNextCallSpec,
    CallSpec.fn1, CallSpec.a64]
  cases args with
  | nil => exact AtomSep.pure_elim (fun h => by simp at h)
  | cons v0 r0 =>
    cases v0 with
    | int w0 a0 =>
      cases w0 <;> try exact AtomSep.pure_elim (fun h => by simp at h)
      cases r0 with
      | cons _ _ => exact AtomSep.pure_elim (fun h => by simp at h)
      | nil =>
        dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
        refine pure_sepConj_elim_left fun ⟨ha0, hle, hstop⟩ => ?_
        subst ha0
        rw [iterState_split a0 st]
        prog_steps_block
        prog_branch
        · rename_i hNe
          have hStNe : st.start ≠ st.stop := by
            intro hEq; rw [hEq] at hNe; simp at hNe
          have hLt : st.start < st.stop := by omega
          have hStep : st.step = (some (st.getBuf st.start), { st with start := st.start + 1 }) :=
            CaseIterState.step_nonempty hStNe
          have hRet : st.retWord = st.getBuf st.start := by
            unfold CaseIterState.retWord
            simp [show (st.start == st.stop) = false from beq_false_of_ne hStNe]
          have hStep2 : st.step.2 = { st with start := st.start + 1 } := by
            rw [hStep]
          have hCase : st.start = 0 ∨ st.start = 1 ∨ st.start = 2 := by omega
          rcases hCase with h0 | h1 | h2
          · rw [h0]
            have hStep0 : st.step.2 = { st with start := 1 } := by rw [hStep2, h0]
            have hRet0 : st.retWord = st.buf0 := by rw [hRet, h0]; rfl
            prog_steps_block
            rw [hStep0, hRet0, iterState_split a0 { st with start := 1 }]
            dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
          · rw [h1]
            have hStep1 : st.step.2 = { st with start := 2 } := by rw [hStep2, h1]
            have hRet1 : st.retWord = st.buf1 := by rw [hRet, h1]; rfl
            prog_steps_block
            rw [hStep1, hRet1, iterState_split a0 { st with start := 2 }]
            dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
          · rw [h2]
            have hStep2' : st.step.2 = { st with start := 3 } := by rw [hStep2, h2]
            have hRet2 : st.retWord = st.buf2 := by rw [hRet, h2]; rfl
            prog_steps_block
            rw [hStep2', hRet2, iterState_split a0 { st with start := 3 }]
            dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
        · rename_i hEq
          have hStEq : st.start = st.stop := by
            have hBv : BitVec.ofNat 64 st.stop = BitVec.ofNat 64 st.start := by
              cases h : (BitVec.ofNat 64 st.stop == BitVec.ofNat 64 st.start)
              · exfalso; apply hEq; simp [bne, h]
              · exact beq_iff_eq.mp h
            have hNat := congrArg BitVec.toNat hBv
            simp only [BitVec.toNat_ofNat] at hNat
            rw [Nat.mod_eq_of_lt (by omega : st.stop < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : st.start < 2 ^ 64)] at hNat
            omega
          have hStep : st.step = (none, st) := CaseIterState.step_empty hStEq
          have hRet : st.retWord = 0xffffffff#32 := by
            unfold CaseIterState.retWord; simp [hStEq]
          have hStep2 : st.step.2 = st := by rw [hStep]
          prog_steps_block
          rw [hStep2, hRet, iterState_split a0 st]
          dsimp only [Bridges.matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
          refine pure_sepConj_intro_left (by decide) ?_
          sep_perm
    | _ => exact AtomSep.pure_elim (fun h => by simp at h)

private theorem iterNext_progLinked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    Arm64ProgLinked onExit ctx iterNextProg (iterNextExt pl) (fun _ => 0) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (iterNextExt pl) (fun _ => 0) .sysv :=
    arm64ExtSound_empty (iterNextSymAddr pl) toCaseIterNext_ccTable (fun _ => 0)
  have hVen : ctx ⊢ AtomVeneersLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl :=
    Entails.trans (Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp) (sepConj_elim_right _ _))
      (atomVeneersLoaded_of_noRelocs rfl)
  refine arm64ProgLinked_add (cc := toCaseIterNext_cc) (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx _ _ _ _
  have hLow := toCaseIterNext_lowerSoundWith onExit pl ctx envCtx hcode hVen
  simpa [toCaseIterNext_hints, iterNextSymAddr, iterNextExt, Arm64EnvCtx.empty] using hLow

public theorem to_case_iter_next_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (st : CaseIterState)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
      (toCaseIterNextCallSpec itPtr st) := by
  have hLinked := iterNext_progLinked onExit pl ctx hcode
  have hAbi := abiCallOk_of_wpProgCall (sym := 0) (ccId := 0)
    (cc := aapcs64CallConv 1 1 0 0 false)
    (spec := V4CallSpec.ofCallSpecExact 0 1 1 (toCaseIterNextCallSpec itPtr st))
    hLinked rfl (Bridges.callConvToCallSig?_aapcs64C 1 1 0 .sysv) (fun args => iterNext_wp onExit pl itPtr st args)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl (Nat.le_refl _) hAbi

public theorem to_case_iter_next_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (st : CaseIterState)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
      ctx (toCaseIterNextSpec itPtr st) .sysv :=
  abiCallOk_of_fnSpecAt (to_case_iter_next_atom_ok itPtr st hcode)

public theorem to_case_iter_next_one_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (c0 : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
      (toCaseIterNextOneCallSpec itPtr c0) := by
  let st : CaseIterState := CaseIterState.ofTriple (c0, 0#32, 0#32) 1
  have hGen := to_case_iter_next_atom_ok (onExit := onExit) (pl := pl) (ctx := ctx) itPtr st hcode
  refine Entails.trans hGen (fnSpecAt_mono ?_ ?_)
  · intro args
    dsimp only [toCaseIterNextOneCallSpec, toCaseIterNextCallSpec, CallSpec.fn1, CallSpec.a64,
      st, CaseIterState.ofTriple, CaseIterState.encode]
    refine pure_sepConj_elim_left fun hEq => ?_
    exact pure_sepConj_intro_left ⟨hEq, by omega, by omega⟩ (Entails.refl _)
  · intro args rets
    dsimp only [toCaseIterNextOneCallSpec, toCaseIterNextCallSpec, CallSpec.fn1, CallSpec.a64,
      st, CaseIterState.ofTriple, CaseIterState.retWord, CaseIterState.step,
      CaseIterState.getBuf, CaseIterState.encode]
    exact Entails.refl _

public theorem to_case_iter_next_one_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (c0 : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
      ctx (toCaseIterNextOneSpec itPtr c0) .sysv :=
  abiCallOk_of_fnSpecAt (to_case_iter_next_one_atom_ok itPtr c0 hcode)

/-- Symbol-level `@[fn_spec]` contract for `<core::char::ToUppercase as Iterator>::next`. -/
@[fn_spec "_RNvXsu_NtCs2kXltWtc1W_4core4charNtB5_11ToUppercaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next"]
public theorem to_uppercase_next_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (st : CaseIterState)
    (hsym : pl.symAddr "_RNvXsu_NtCs2kXltWtc1W_4core4charNtB5_11ToUppercaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next" =
      pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsu_NtCs2kXltWtc1W_4core4charNtB5_11ToUppercaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next")
      (toCaseIterNextCallSpec itPtr st) := by
  rw [hsym]; exact to_case_iter_next_atom_ok itPtr st hcode

/-- Symbol-level `@[fn_spec]` contract for `<core::char::ToLowercase as Iterator>::next`. -/
@[fn_spec "_RNvXsO_NtCs2kXltWtc1W_4core4charNtB5_11ToLowercaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next"]
public theorem to_lowercase_next_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (st : CaseIterState)
    (hsym : pl.symAddr "_RNvXsO_NtCs2kXltWtc1W_4core4charNtB5_11ToLowercaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next" =
      pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsO_NtCs2kXltWtc1W_4core4charNtB5_11ToLowercaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next")
      (toCaseIterNextCallSpec itPtr st) := by
  rw [hsym]; exact to_case_iter_next_atom_ok itPtr st hcode

/-- Symbol-level `@[fn_spec]` contract for `<core::char::ToTitlecase as Iterator>::next`. -/
@[fn_spec "_RNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next"]
public theorem to_titlecase_next_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (st : CaseIterState)
    (hsym : pl.symAddr "_RNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next" =
      pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4next")
      (toCaseIterNextCallSpec itPtr st) := by
  rw [hsym]; exact to_case_iter_next_atom_ok itPtr st hcode

/-- Symbol-level `@[fn_spec]` contract for `<core::char::ToCasefold as Iterator>::next`. -/
@[fn_spec "_RNvXsY_NtCs2kXltWtc1W_4core4charNtB5_10ToCasefoldNtNtNtNtB7_4iter6traits8iterator8Iterator4next"]
public theorem to_casefold_next_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (itPtr : BitVec 64) (st : CaseIterState)
    (hsym : pl.symAddr "_RNvXsY_NtCs2kXltWtc1W_4core4charNtB5_10ToCasefoldNtNtNtNtB7_4iter6traits8iterator8Iterator4next" =
      pl.atomAddr rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsE_NtCs2kXltWtc1W_4core4charNtB5_11ToTitlecaseNtNtNtNtB7_4iter6traits8iterator8Iterator4nextAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsY_NtCs2kXltWtc1W_4core4charNtB5_10ToCasefoldNtNtNtNtB7_4iter6traits8iterator8Iterator4next")
      (toCaseIterNextCallSpec itPtr st) := by
  rw [hsym]; exact to_case_iter_next_atom_ok itPtr st hcode

/-! ## 5. `core::unicode::unicode_data::conversions::to_lower` (V5 `MidProg`) -/

private def toLowerSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id
  | 1 => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtomId
  | _ => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id

private def toLowerProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := conversionsToLower_l2, cc := 0,
      abPred := FrameChunksAbLayout conversionsToLower_hints.frameSize conversionsToLower_hints.chunks }

private abbrev toLowerStackOf : SymId → Nat
  | 1 => 0
  | _ => 48

private def toLowerCfg : arm64V4Arch.CallCfg :=
  ({ tlsBase := 0#64 } : Arm64CallCfg)

private abbrev toLowerLookupSpecFam (pl : LinkPlacement) (p : BitVec 64 × BitVec 32) :
    V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact 1 3 0
    (conversionsLookupCallSpec p.1
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom.id)
      (pl.atomAddr cst8_off30Atom.id)
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom.id)
      2#64 p.2 rustLowercasePlane0 rustLowercasePlane1)

private abbrev toLowerExtFull (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.withCallFam
    (Arm64EnvCtx.empty (toLowerSymAddr pl) conversionsToLower_ccTable)
    1 1 (toLowerLookupSpecFam pl)

private abbrev toLowerExtAscii (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.empty (toLowerSymAddr pl) conversionsToLower_ccTable

private theorem toLower_progLinked_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl) :
    Arm64ProgLinked onExit ctx toLowerProg (toLowerExtFull pl) toLowerStackOf .sysv := by
  have hExt0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (toLowerSymAddr pl) conversionsToLower_ccTable)
      toLowerStackOf .sysv :=
    arm64ExtSound_empty (toLowerSymAddr pl) conversionsToLower_ccTable toLowerStackOf
  have hExt : Arm64ExtSound onExit ctx (toLowerExtFull pl) toLowerStackOf .sysv := by
    refine arm64ExtSound_withCallFam hExt0
      (cc := aapcs64CallConv 3 0 0 0 false) (sig := CallSig.c 3 0 0 .sysv)
      rfl (Bridges.callConvToCallSig?_aapcs64C 3 0 0 .sysv) ?_
    intro p
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (conversions_lookup_atom_ok p.1
        (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom.id)
        (pl.atomAddr cst8_off30Atom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom.id)
        2#64 p.2 rustLowercasePlane0 rustLowercasePlane1 hlookupCode hlookupVen)
  refine arm64ProgLinked_add (cc := conversionsToLower_cc) (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSym _ _ hCalls
  have hLow := conversionsToLower_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
    hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [conversionsToLower_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine ⟨rfl, ?_⟩
      simpa [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, toLowerSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        hCalls 1 1 calleeCc sig spec hcc hsig hcall)
    (fun d hmem => by
      simp only [conversionsToLower_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      rw [hSym]
      simp [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, toLowerSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
      rfl)
  simpa [conversionsToLower_hints, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty,
    toLowerSymAddr, toLowerStackOf] using hLow

private theorem toLower_progLinked_ascii (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl) :
    Arm64ProgLinked onExit ctx toLowerProg (toLowerExtAscii pl) toLowerStackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx (toLowerExtAscii pl) toLowerStackOf .sysv :=
    arm64ExtSound_empty (toLowerSymAddr pl) conversionsToLower_ccTable toLowerStackOf
  refine arm64ProgLinked_add (cc := conversionsToLower_cc) (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSym _ _ hCalls
  have hLow := conversionsToLower_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
    hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [conversionsToLower_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine ⟨rfl, ?_⟩
      simpa [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, toLowerSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        hCalls 1 1 calleeCc sig spec hcc hsig hcall)
    (fun d hmem => by
      simp only [conversionsToLower_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      rw [hSym]
      simp [Arm64EnvCtx.empty, toLowerSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
      rfl)
  simpa [conversionsToLower_hints, Arm64EnvCtx.empty, toLowerSymAddr, toLowerStackOf] using hLow

private theorem toLower_wp_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hlut : ctx ⊢ LowercaseLutAtomsLoaded pl)
    (sretPtr : BitVec 64) (c : BitVec 32)
    (sret : BitVec 64) (xs : List (BitVec 64)) (hLen : xs.length = 1) :
    (ctx ∗ (⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c⌝ ∗ ptsToUninit sretPtr 12)) ⊢
      wpProgCall arm64V4Arch .erased toLowerProg (toLowerExtFull pl) toLowerCfg
        (fun o _ => onExit o) 2 0 ((xs ++ [sret]).map (Val.int .w64))
        (fun rets => Bridges.matchGprList 0 rets fun _ =>
          ptsTo sretPtr .full (caseTripleBytes (rustToLower c))) := by
  cases xs with
  | nil => simp at hLen
  | cons a0 rest =>
    cases rest with
    | cons _ _ => simp at hLen
    | nil =>
      dsimp only [List.headD, List.cons_append, List.nil_append, List.map]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜sret = sretPtr ∧ a0.truncate 32 = c⌝ ∗ (ctx ∗ ptsToUninit sretPtr 12)) ?_
      refine pure_sepConj_elim_left fun ⟨hsret, hc⟩ => ?_
      rcases hsret.symm with rfl; rcases hc with rfl
      prog_inline
      intro ab _
      rw [ptsToUninit_split sretPtr 4 8 (by decide)]
      prog_steps_block
      prog_branch
      · rename_i hSlow
        have hGe192 : 192 ≤ (a0.truncate 32).toNat := by
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hSlow; exact hSlow
        have hLutCase : ctx ⊢ CaseLutLoaded
            (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)
            (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom.id)
            (pl.atomAddr cst8_off30Atom.id)
            (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom.id)
            2#64 rustLowercasePlane0 rustLowercasePlane1 :=
          Entails.trans hlut (lowercaseLutAtomsLoaded_to_caseLutLoaded pl)
        have hAllocaSplit : ptsToUninit (ab 0) 16 = ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 12 :=
          ptsToUninit_split (ab 0) 4 12 (by decide)
        have hMidAlloca : midAllocaRes «IPM».instIpmLogicAtomSep conversionsToLower_l2.allocas ab =
            ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp := rfl
        rw [hMidAlloca, hAllocaSplit]
        prog_steps_block
        refine wpProgOps_call_ext (P := toLowerProg) (ext := toLowerExtFull pl) (cfg := toLowerCfg)
          (spec := toLowerLookupSpecFam pl (ab 0 + 4#64, a0.truncate 32))
          (F := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 8)
          rfl (Arm64EnvCtx.withCallFam_self _ 1 1 (toLowerLookupSpecFam pl) (ab 0 + 4#64, a0.truncate 32)) ?_ ?_
        · have hArgs : envGetList
              [Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w32 (a0.truncate 32),
               Val.int W.w32 (a0.truncate 32), Val.int W.w32 0#32, Val.int W.w64 (ab 0 + 4#64),
               Val.int W.w64 ((progArch arm64V4Arch .erased toLowerProg (toLowerExtFull pl) toLowerCfg
                 (fun o _ => onExit o)).symAddr (toLowerExtFull pl) 0),
               Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w64 sretPtr] [4, 0, 5] =
              [Val.int W.w64 (ab 0 + 4#64), Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)),
               Val.int W.w64 (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)] := rfl
          rw [hArgs]
          dsimp only [toLowerLookupSpecFam, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec,
            Bridges.matchGprList, conversionsLookupCallSpec, CallSpec.fn3_void, CallSpec.a64,
            CallSpec.listGetD, List.map, AbiVal.as64]
          refine Entails.trans (sepConj_mono (sepConj_mono hLutCase (Entails.refl _)) (Entails.refl _)) ?_
          refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left
            ⟨rfl, by simp, rfl, rustLowercasePlane0_wf, rustLowercasePlane1_wf,
             by rw [lower_p0_ranges_len]; omega, by rw [lower_p0_specials_len]; omega,
             by rw [lower_p1_ranges_len]; omega, by rw [lower_p1_specials_len]; omega⟩
            (Entails.refl _)) (Entails.refl _))
          sep_perm
        · intro rets
          have hArgs : envGetList
              [Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w32 (a0.truncate 32),
               Val.int W.w32 (a0.truncate 32), Val.int W.w32 0#32, Val.int W.w64 (ab 0 + 4#64),
               Val.int W.w64 ((progArch arm64V4Arch .erased toLowerProg (toLowerExtFull pl) toLowerCfg
                 (fun o _ => onExit o)).symAddr (toLowerExtFull pl) 0),
               Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w64 sretPtr] [4, 0, 5] =
              [Val.int W.w64 (ab 0 + 4#64), Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)),
               Val.int W.w64 (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)] := rfl
          rw [hArgs]
          dsimp only [toLowerLookupSpecFam, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec,
            Bridges.matchGprList, conversionsLookupCallSpec, CallSpec.fn3_void, CallSpec.a64,
            CallSpec.listGetD, List.map, AbiVal.as64]
          cases rets with
          | cons _ _ =>
            dsimp only [Bridges.matchGprList]
            exact pure_sepConj_elim_left fun h => False.elim h
          | nil =>
            dsimp only [Bridges.matchGprList]
            let lutP := CaseLutLoaded
              (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13LOWERCASE_LUTAtom.id)
              (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_260Atom.id)
              (pl.atomAddr cst8_off30Atom.id)
              (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_262Atom.id)
              2#64 rustLowercasePlane0 rustLowercasePlane1
            cases hRes : lookupTables rustLowercasePlane0 rustLowercasePlane1 (a0.truncate 32) with
            | none =>
              have hMapped : rustToLower (a0.truncate 32) = (a0.truncate 32, 0#32, 0#32) := by
                unfold rustToLower toLowerMapped
                simp [hRes]
                intro h; simp only [BitVec.toNat_setWidth] at hGe192; omega
              unfold lookupResultAt ptsToU32
              dsimp only [Option.elim, List.reverse_nil, List.nil_append]
              change (_ ∗ _) ⊢ _
              prog_steps_block
              prog_branch
              prog_steps_block
              have hRec : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes32 0xffffffff#32) ∗
                  ptsToUninit (ab 0 + 4#64 + 4#64) 8 ⊢ |==> ptsToUninit (ab 0 + 4#64) 12 := by
                rw [ptsToUninit_split (ab 0 + 4#64) 4 8 (by decide)]
                have h4 : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes32 0xffffffff#32) ⊢
                    |==> ptsToUninit (ab 0 + 4#64) 4 :=
                  ptsTo_uninit_of_full (ab 0 + 4#64) (AsmCore.leBytes32 0xffffffff#32)
                exact Entails.trans (sepConj_mono h4 (Entails.refl _)) (bupd_frame_r _ _)
              rw [hMapped]
              dsimp only [Bridges.matchGprList]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes32 0xffffffff#32) ∗
                 ptsToUninit (ab 0 + 4#64 + 4#64) 8) ∗
                (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗
                 (ptsTo sretPtr .full (AsmCore.leBytes32 (a0.truncate 32)) ∗
                  ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗
                 lutP)) ?_
              refine Entails.trans (sepConj_mono hRec
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u32_u64_zero sretPtr _))))) ?_
              refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
            | some r =>
              rcases r with ⟨r0, r1, r2⟩
              have hMapped : rustToLower (a0.truncate 32) = (r0, r1, r2) := by
                unfold rustToLower toLowerMapped
                simp [hRes]
                intro h; simp only [BitVec.toNat_setWidth] at hGe192; omega
              have hNeNeg1 : r0 ≠ 0xffffffff#32 := lookupTables_fst_ne_neg1 hRes
              unfold lookupResultAt
              dsimp only [Option.elim, List.reverse_nil, List.nil_append]
              change (_ ∗ _) ⊢ _
              rw [ptsTo_append_8 (ab 0 + 4#64) .full (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1)
                (AsmCore.leBytes32 r2) (by simp) (by simp)]
              rw [ptsTo_append_4 (ab 0 + 4#64) .full (AsmCore.leBytes32 r0) (AsmCore.leBytes32 r1)
                (by simp) (by simp)]
              prog_steps_block
              prog_branch
              dsimp only [Val.encodeLE]
              rw [← ptsTo_append_4 (ab 0 + 4#64) .full (AsmCore.leBytes32 r0) (AsmCore.leBytes32 r1)
                (by simp) (by simp)]
              rw [show ab 0 + 4#64 + 8#64 = ab 0 + 12#64 by bv_omega]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo sretPtr .full (AsmCore.leBytes32 (a0.truncate 32)) ∗
                 ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗ _) ?_
              refine Entails.trans (sepConj_mono (ptsTo_u32_u64_zero_repack_8_4 sretPtr _) (Entails.refl _)) ?_
              rw [← word64_of_leBytes32_pair r0 r1, ← word64_of_leBytes32_pair (a0.truncate 32) 0#32]
              prog_steps_block
              dsimp only [Val.encodeLE, Bridges.matchGprList]
              have hRec : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
                  ptsTo (ab 0 + 12#64) .full (AsmCore.leBytes32 r2) ⊢ |==> ptsToUninit (ab 0 + 4#64) 12 := by
                rw [ptsToUninit_split (ab 0 + 4#64) 8 4 (by decide),
                  show ab 0 + 4#64 + 8#64 = ab 0 + 12#64 by bv_omega]
                have h8 : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ⊢
                    |==> ptsToUninit (ab 0 + 4#64) 8 :=
                  ptsTo_uninit_of_full (ab 0 + 4#64) _
                have h4 : ptsTo (ab 0 + 12#64) .full (AsmCore.leBytes32 r2) ⊢
                    |==> ptsToUninit (ab 0 + 12#64) 4 :=
                  ptsTo_uninit_of_full (ab 0 + 12#64) (AsmCore.leBytes32 r2)
                exact Entails.trans (sepConj_mono h8 h4) (bupd_sepConj _ _)
              rw [hMapped]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
                 ptsTo (ab 0 + 12#64) .full (AsmCore.leBytes32 r2)) ∗
                (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗
                 (ptsTo sretPtr .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
                  ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes32 r2)) ∗
                 lutP)) ?_
              refine Entails.trans (sepConj_mono hRec
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u64_u32 sretPtr r0 r1 r2))))) ?_
              refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
      · rename_i hFast
        have hLt192 : (a0.truncate 32).toNat < 192 := by
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hFast; omega
        prog_steps_block
        prog_steps_block
        dsimp only [Val.encodeLE, Bridges.matchGprList]
        rw [rustToLower_lt_192 hLt192, bv32_ascii_lower_branch]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans (by sep_perm : _ ⊢
          midAllocaRes «IPM».instIpmLogicAtomSep conversionsToLower_l2.allocas ab ∗
          (ptsTo sretPtr .full (AsmCore.leBytes32 (asciiLowerBv32 (a0.truncate 32))) ∗
           ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗ ctx) ?_
        exact sepConj_mono (Entails.refl _)
          (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u32_u64_zero sretPtr _))

private theorem toLower_wp_ascii (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (sret : BitVec 64) (xs : List (BitVec 64)) (hLen : xs.length = 1) :
    (ctx ∗ (⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c ∧ c.toNat < 192⌝ ∗ ptsToUninit sretPtr 12)) ⊢
      wpProgCall arm64V4Arch .erased toLowerProg (toLowerExtAscii pl) toLowerCfg
        (fun o _ => onExit o) 2 0 ((xs ++ [sret]).map (Val.int .w64))
        (fun rets => Bridges.matchGprList 0 rets fun _ =>
          ptsTo sretPtr .full (caseTripleBytes (asciiLowerBv32 c, 0#32, 0#32))) := by
  cases xs with
  | nil => simp at hLen
  | cons a0 rest =>
    cases rest with
    | cons _ _ => simp at hLen
    | nil =>
      dsimp only [List.headD, List.cons_append, List.nil_append, List.map]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜sret = sretPtr ∧ a0.truncate 32 = c ∧ c.toNat < 192⌝ ∗ (ctx ∗ ptsToUninit sretPtr 12)) ?_
      refine pure_sepConj_elim_left fun ⟨hsret, hc, hLt192⟩ => ?_
      rcases hsret.symm with rfl; rcases hc with rfl
      prog_inline
      intro ab _
      rw [ptsToUninit_split sretPtr 4 8 (by decide)]
      prog_steps_block
      prog_branch
      prog_steps_block
      prog_steps_block
      dsimp only [Val.encodeLE, Bridges.matchGprList]
      rw [bv32_ascii_lower_branch]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm : _ ⊢
        midAllocaRes «IPM».instIpmLogicAtomSep conversionsToLower_l2.allocas ab ∗
        (ptsTo sretPtr .full (AsmCore.leBytes32 (asciiLowerBv32 (a0.truncate 32))) ∗
         ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗ ctx) ?_
      exact sepConj_mono (Entails.refl _)
        (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u32_u64_zero sretPtr _))

public theorem to_lower_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlut : ctx ⊢ LowercaseLutAtomsLoaded pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id)
      ctx (toLowerSpec sretPtr c) .sysv := by
  have hLinked := toLower_progLinked_full onExit pl ctx hcode hven hlookupCode hlookupVen
  refine abiCallOk_of_wpProgCall_sret (sym := 2) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun sret xs => ⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c⌝ ∗ ptsToUninit sretPtr 12)
    (fun _ _ => ptsTo sretPtr .full (caseTripleBytes (rustToLower c)))
    (fun rb => by
      dsimp only [toLowerSpec, toLowerCallSpec, CallSpec.toAbiSpec, CallSpec.sret1, CallSpec.a64,
        CallSpec.listGetD, CallSig.readArgs, CallSig.sret, aapcs64GprVals, List.map, RegLoc.read,
        AbiVal.as64, List.headD]
      exact Entails.refl _)
    (fun rb _ => by
      dsimp only [toLowerSpec, toLowerCallSpec, CallSpec.toAbiSpec, CallSpec.sret1]
      exact Entails.refl _)
    (fun sret xs hLen => toLower_wp_full onExit pl ctx hlut sretPtr c sret xs hLen)

public theorem to_lower_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlut : ctx ⊢ LowercaseLutAtomsLoaded pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id)
      (toLowerCallSpec sretPtr c) :=
  fnSpecAt_of_abiCallOk (to_lower_abiCallOk sretPtr c hcode hven hlookupCode hlookupVen hlut)

/-- Full Unicode `@[fn_spec]` contract for `core::unicode::unicode_data::conversions::to_lower`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lower"]
public theorem to_lower_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lower" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlut : ctx ⊢ LowercaseLutAtomsLoaded pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lower")
      (toLowerCallSpec sretPtr c) := by
  rw [hsym]; exact to_lower_atom_ok sretPtr c hcode hven hlookupCode hlookupVen hlut

public theorem to_lower_ascii_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id)
      ctx (toLowerAsciiSpec sretPtr c) .sysv := by
  have hLinked := toLower_progLinked_ascii onExit pl ctx hcode hven
  refine abiCallOk_of_wpProgCall_sret (sym := 2) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun sret xs => ⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c ∧ c.toNat < 192⌝ ∗ ptsToUninit sretPtr 12)
    (fun _ _ => ptsTo sretPtr .full (caseTripleBytes (asciiLowerBv32 c, 0#32, 0#32)))
    (fun rb => by
      dsimp only [toLowerAsciiSpec, toLowerAsciiCallSpec, CallSpec.toAbiSpec, CallSpec.sret1, CallSpec.a64,
        CallSpec.listGetD, CallSig.readArgs, CallSig.sret, aapcs64GprVals, List.map, RegLoc.read,
        AbiVal.as64, List.headD]
      exact Entails.refl _)
    (fun rb _ => by
      dsimp only [toLowerAsciiSpec, toLowerAsciiCallSpec, CallSpec.toAbiSpec, CallSpec.sret1]
      exact Entails.refl _)
    (fun sret xs hLen => toLower_wp_ascii onExit pl ctx sretPtr c sret xs hLen)

public theorem to_lower_ascii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id)
      (toLowerAsciiCallSpec sretPtr c) :=
  fnSpecAt_of_abiCallOk (to_lower_ascii_abiCallOk sretPtr c hcode hven)

/-- Zero-ROData fast-path `@[fn_spec]` contract for `conversions::to_lower` on `c < 192`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lower"]
public theorem to_lower_ascii_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lower" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lowerAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_lower")
      (toLowerAsciiCallSpec sretPtr c) := by
  rw [hsym]; exact to_lower_ascii_atom_ok sretPtr c hcode hven

/-! ## 6. `core::unicode::unicode_data::conversions::to_upper` (V5 `MidProg`) -/

private def toUpperSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id
  | 1 => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtomId
  | _ => pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id

private def toUpperProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := conversionsToUpper_l2, cc := 0,
      abPred := FrameChunksAbLayout conversionsToUpper_hints.frameSize conversionsToUpper_hints.chunks }

private abbrev toUpperStackOf : SymId → Nat
  | 1 => 0
  | _ => 48

private def toUpperCfg : arm64V4Arch.CallCfg :=
  ({ tlsBase := 0#64 } : Arm64CallCfg)

private abbrev toUpperLookupSpecFam (pl : LinkPlacement) (p : BitVec 64 × BitVec 32) :
    V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact 1 3 0
    (conversionsLookupCallSpec p.1
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom.id)
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom.id)
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom.id)
      2#64 p.2 rustUppercasePlane0 rustUppercasePlane1)

private abbrev toUpperExtFull (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.withCallFam
    (Arm64EnvCtx.empty (toUpperSymAddr pl) conversionsToUpper_ccTable)
    1 1 (toUpperLookupSpecFam pl)

private abbrev toUpperExtAscii (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.empty (toUpperSymAddr pl) conversionsToUpper_ccTable

private theorem toUpper_progLinked_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl) :
    Arm64ProgLinked onExit ctx toUpperProg (toUpperExtFull pl) toUpperStackOf .sysv := by
  have hExt0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (toUpperSymAddr pl) conversionsToUpper_ccTable)
      toUpperStackOf .sysv :=
    arm64ExtSound_empty (toUpperSymAddr pl) conversionsToUpper_ccTable toUpperStackOf
  have hExt : Arm64ExtSound onExit ctx (toUpperExtFull pl) toUpperStackOf .sysv := by
    refine arm64ExtSound_withCallFam hExt0
      (cc := aapcs64CallConv 3 0 0 0 false) (sig := CallSig.c 3 0 0 .sysv)
      rfl (Bridges.callConvToCallSig?_aapcs64C 3 0 0 .sysv) ?_
    intro p
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (conversions_lookup_atom_ok p.1
        (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom.id)
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom.id)
        2#64 p.2 rustUppercasePlane0 rustUppercasePlane1 hlookupCode hlookupVen)
  refine arm64ProgLinked_add (cc := conversionsToUpper_cc) (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSym _ _ hCalls
  have hLow := conversionsToUpper_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
    hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [conversionsToUpper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine ⟨rfl, ?_⟩
      simpa [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, toUpperSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        hCalls 1 1 calleeCc sig spec hcc hsig hcall)
    (fun d hmem => by
      simp only [conversionsToUpper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      rw [hSym]
      simp [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, toUpperSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
      rfl)
  simpa [conversionsToUpper_hints, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty,
    toUpperSymAddr, toUpperStackOf] using hLow

private theorem toUpper_progLinked_ascii (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl) :
    Arm64ProgLinked onExit ctx toUpperProg (toUpperExtAscii pl) toUpperStackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx (toUpperExtAscii pl) toUpperStackOf .sysv :=
    arm64ExtSound_empty (toUpperSymAddr pl) conversionsToUpper_ccTable toUpperStackOf
  refine arm64ProgLinked_add (cc := conversionsToUpper_cc) (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSym _ _ hCalls
  have hLow := conversionsToUpper_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
    hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [conversionsToUpper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine ⟨rfl, ?_⟩
      simpa [Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, toUpperSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        hCalls 1 1 calleeCc sig spec hcc hsig hcall)
    (fun d hmem => by
      simp only [conversionsToUpper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      rw [hSym]
      simp [Arm64EnvCtx.empty, toUpperSymAddr,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
      rfl)
  simpa [conversionsToUpper_hints, Arm64EnvCtx.empty, toUpperSymAddr, toUpperStackOf] using hLow

private theorem toUpper_wp_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hlut : ctx ⊢ UppercaseLutAtomsLoaded pl)
    (sretPtr : BitVec 64) (c : BitVec 32)
    (sret : BitVec 64) (xs : List (BitVec 64)) (hLen : xs.length = 1) :
    (ctx ∗ (⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c⌝ ∗ ptsToUninit sretPtr 12)) ⊢
      wpProgCall arm64V4Arch .erased toUpperProg (toUpperExtFull pl) toUpperCfg
        (fun o _ => onExit o) 2 0 ((xs ++ [sret]).map (Val.int .w64))
        (fun rets => Bridges.matchGprList 0 rets fun _ =>
          ptsTo sretPtr .full (caseTripleBytes (rustToUpper c))) := by
  cases xs with
  | nil => simp at hLen
  | cons a0 rest =>
    cases rest with
    | cons _ _ => simp at hLen
    | nil =>
      dsimp only [List.headD, List.cons_append, List.nil_append, List.map]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜sret = sretPtr ∧ a0.truncate 32 = c⌝ ∗ (ctx ∗ ptsToUninit sretPtr 12)) ?_
      refine pure_sepConj_elim_left fun ⟨hsret, hc⟩ => ?_
      rcases hsret.symm with rfl; rcases hc with rfl
      prog_inline
      intro ab _
      rw [ptsToUninit_split sretPtr 4 8 (by decide)]
      prog_steps_block
      prog_branch
      · rename_i hSlow
        have hGe181 : 181 ≤ (a0.truncate 32).toNat := by
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hSlow; exact hSlow
        have hLutCase : ctx ⊢ CaseLutLoaded
            (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)
            (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom.id)
            (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom.id)
            (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom.id)
            2#64 rustUppercasePlane0 rustUppercasePlane1 :=
          Entails.trans hlut (uppercaseLutAtomsLoaded_to_caseLutLoaded pl)
        have hAllocaSplit : ptsToUninit (ab 0) 16 = ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 12 :=
          ptsToUninit_split (ab 0) 4 12 (by decide)
        have hMidAlloca : midAllocaRes «IPM».instIpmLogicAtomSep conversionsToUpper_l2.allocas ab =
            ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp := rfl
        rw [hMidAlloca, hAllocaSplit]
        prog_steps_block
        refine wpProgOps_call_ext (P := toUpperProg) (ext := toUpperExtFull pl) (cfg := toUpperCfg)
          (spec := toUpperLookupSpecFam pl (ab 0 + 4#64, a0.truncate 32))
          (F := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗ ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 8)
          rfl (Arm64EnvCtx.withCallFam_self _ 1 1 (toUpperLookupSpecFam pl) (ab 0 + 4#64, a0.truncate 32)) ?_ ?_
        · have hArgs : envGetList
              [Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w32 (a0.truncate 32),
               Val.int W.w32 (a0.truncate 32), Val.int W.w32 0#32, Val.int W.w64 (ab 0 + 4#64),
               Val.int W.w64 ((progArch arm64V4Arch .erased toUpperProg (toUpperExtFull pl) toUpperCfg
                 (fun o _ => onExit o)).symAddr (toUpperExtFull pl) 0),
               Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w64 sretPtr] [4, 0, 5] =
              [Val.int W.w64 (ab 0 + 4#64), Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)),
               Val.int W.w64 (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)] := rfl
          rw [hArgs]
          dsimp only [toUpperLookupSpecFam, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec,
            Bridges.matchGprList, conversionsLookupCallSpec, CallSpec.fn3_void, CallSpec.a64,
            CallSpec.listGetD, List.map, AbiVal.as64]
          refine Entails.trans (sepConj_mono (sepConj_mono hLutCase (Entails.refl _)) (Entails.refl _)) ?_
          refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left
            ⟨rfl, by simp, rfl, rustUppercasePlane0_wf, rustUppercasePlane1_wf,
             by rw [upper_p0_ranges_len]; omega, by rw [upper_p0_specials_len]; omega,
             by rw [upper_p1_ranges_len]; omega, by rw [upper_p1_specials_len]; omega⟩
            (Entails.refl _)) (Entails.refl _))
          sep_perm
        · intro rets
          have hArgs : envGetList
              [Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w32 (a0.truncate 32),
               Val.int W.w32 (a0.truncate 32), Val.int W.w32 0#32, Val.int W.w64 (ab 0 + 4#64),
               Val.int W.w64 ((progArch arm64V4Arch .erased toUpperProg (toUpperExtFull pl) toUpperCfg
                 (fun o _ => onExit o)).symAddr (toUpperExtFull pl) 0),
               Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)), Val.int W.w64 sretPtr] [4, 0, 5] =
              [Val.int W.w64 (ab 0 + 4#64), Val.int W.w64 (BitVec.zeroExtend 64 (a0.truncate 32)),
               Val.int W.w64 (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)] := rfl
          rw [hArgs]
          dsimp only [toUpperLookupSpecFam, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec,
            Bridges.matchGprList, conversionsLookupCallSpec, CallSpec.fn3_void, CallSpec.a64,
            CallSpec.listGetD, List.map, AbiVal.as64]
          cases rets with
          | cons _ _ =>
            dsimp only [Bridges.matchGprList]
            exact pure_sepConj_elim_left fun h => False.elim h
          | nil =>
            dsimp only [Bridges.matchGprList]
            let lutP := CaseLutLoaded
              (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions13UPPERCASE_LUTAtom.id)
              (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_265Atom.id)
              (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_266Atom.id)
              (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_267Atom.id)
              2#64 rustUppercasePlane0 rustUppercasePlane1
            cases hRes : lookupTables rustUppercasePlane0 rustUppercasePlane1 (a0.truncate 32) with
            | none =>
              have hMapped : rustToUpper (a0.truncate 32) = (a0.truncate 32, 0#32, 0#32) := by
                unfold rustToUpper toUpperMapped
                simp [hRes]
                intro h; simp only [BitVec.toNat_setWidth] at hGe181; omega
              unfold lookupResultAt ptsToU32
              dsimp only [Option.elim, List.reverse_nil, List.nil_append]
              change (_ ∗ _) ⊢ _
              prog_steps_block
              prog_branch
              prog_steps_block
              have hRec : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes32 0xffffffff#32) ∗
                  ptsToUninit (ab 0 + 4#64 + 4#64) 8 ⊢ |==> ptsToUninit (ab 0 + 4#64) 12 := by
                rw [ptsToUninit_split (ab 0 + 4#64) 4 8 (by decide)]
                have h4 : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes32 0xffffffff#32) ⊢
                    |==> ptsToUninit (ab 0 + 4#64) 4 :=
                  ptsTo_uninit_of_full (ab 0 + 4#64) (AsmCore.leBytes32 0xffffffff#32)
                exact Entails.trans (sepConj_mono h4 (Entails.refl _)) (bupd_frame_r _ _)
              rw [hMapped]
              dsimp only [Bridges.matchGprList]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes32 0xffffffff#32) ∗
                 ptsToUninit (ab 0 + 4#64 + 4#64) 8) ∗
                (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗
                 (ptsTo sretPtr .full (AsmCore.leBytes32 (a0.truncate 32)) ∗
                  ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗
                 lutP)) ?_
              refine Entails.trans (sepConj_mono hRec
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u32_u64_zero sretPtr _))))) ?_
              refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
            | some r =>
              rcases r with ⟨r0, r1, r2⟩
              have hMapped : rustToUpper (a0.truncate 32) = (r0, r1, r2) := by
                unfold rustToUpper toUpperMapped
                simp [hRes]
                intro h; simp only [BitVec.toNat_setWidth] at hGe181; omega
              have hNeNeg1 : r0 ≠ 0xffffffff#32 := lookupTables_fst_ne_neg1 hRes
              unfold lookupResultAt
              dsimp only [Option.elim, List.reverse_nil, List.nil_append]
              change (_ ∗ _) ⊢ _
              rw [ptsTo_append_8 (ab 0 + 4#64) .full (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1)
                (AsmCore.leBytes32 r2) (by simp) (by simp)]
              rw [ptsTo_append_4 (ab 0 + 4#64) .full (AsmCore.leBytes32 r0) (AsmCore.leBytes32 r1)
                (by simp) (by simp)]
              prog_steps_block
              prog_branch
              dsimp only [Val.encodeLE]
              rw [← ptsTo_append_4 (ab 0 + 4#64) .full (AsmCore.leBytes32 r0) (AsmCore.leBytes32 r1)
                (by simp) (by simp)]
              rw [show ab 0 + 4#64 + 8#64 = ab 0 + 12#64 by bv_omega]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo sretPtr .full (AsmCore.leBytes32 (a0.truncate 32)) ∗
                 ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗ _) ?_
              refine Entails.trans (sepConj_mono (ptsTo_u32_u64_zero_repack_8_4 sretPtr _) (Entails.refl _)) ?_
              rw [← word64_of_leBytes32_pair r0 r1, ← word64_of_leBytes32_pair (a0.truncate 32) 0#32]
              prog_steps_block
              dsimp only [Val.encodeLE, Bridges.matchGprList]
              have hRec : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
                  ptsTo (ab 0 + 12#64) .full (AsmCore.leBytes32 r2) ⊢ |==> ptsToUninit (ab 0 + 4#64) 12 := by
                rw [ptsToUninit_split (ab 0 + 4#64) 8 4 (by decide),
                  show ab 0 + 4#64 + 8#64 = ab 0 + 12#64 by bv_omega]
                have h8 : ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ⊢
                    |==> ptsToUninit (ab 0 + 4#64) 8 :=
                  ptsTo_uninit_of_full (ab 0 + 4#64) _
                have h4 : ptsTo (ab 0 + 12#64) .full (AsmCore.leBytes32 r2) ⊢
                    |==> ptsToUninit (ab 0 + 12#64) 4 :=
                  ptsTo_uninit_of_full (ab 0 + 12#64) (AsmCore.leBytes32 r2)
                exact Entails.trans (sepConj_mono h8 h4) (bupd_sepConj _ _)
              rw [hMapped]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (ab 0 + 4#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
                 ptsTo (ab 0 + 12#64) .full (AsmCore.leBytes32 r2)) ∗
                (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗
                 (ptsTo sretPtr .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (AsmCore.leBytes32 r0 ++ AsmCore.leBytes32 r1) 0)) ∗
                  ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes32 r2)) ∗
                 lutP)) ?_
              refine Entails.trans (sepConj_mono hRec
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u64_u32 sretPtr r0 r1 r2))))) ?_
              refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
      · rename_i hFast
        have hLt181 : (a0.truncate 32).toNat < 181 := by
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hFast; omega
        prog_steps_block
        prog_steps_block
        dsimp only [Val.encodeLE, Bridges.matchGprList]
        rw [rustToUpper_lt_181 hLt181, bv32_ascii_upper_branch]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans (by sep_perm : _ ⊢
          midAllocaRes «IPM».instIpmLogicAtomSep conversionsToUpper_l2.allocas ab ∗
          (ptsTo sretPtr .full (AsmCore.leBytes32 (asciiUpperBv32 (a0.truncate 32))) ∗
           ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗ ctx) ?_
        exact sepConj_mono (Entails.refl _)
          (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u32_u64_zero sretPtr _))

private theorem toUpper_wp_ascii (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (sret : BitVec 64) (xs : List (BitVec 64)) (hLen : xs.length = 1) :
    (ctx ∗ (⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c ∧ c.toNat < 181⌝ ∗ ptsToUninit sretPtr 12)) ⊢
      wpProgCall arm64V4Arch .erased toUpperProg (toUpperExtAscii pl) toUpperCfg
        (fun o _ => onExit o) 2 0 ((xs ++ [sret]).map (Val.int .w64))
        (fun rets => Bridges.matchGprList 0 rets fun _ =>
          ptsTo sretPtr .full (caseTripleBytes (asciiUpperBv32 c, 0#32, 0#32))) := by
  cases xs with
  | nil => simp at hLen
  | cons a0 rest =>
    cases rest with
    | cons _ _ => simp at hLen
    | nil =>
      dsimp only [List.headD, List.cons_append, List.nil_append, List.map]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜sret = sretPtr ∧ a0.truncate 32 = c ∧ c.toNat < 181⌝ ∗ (ctx ∗ ptsToUninit sretPtr 12)) ?_
      refine pure_sepConj_elim_left fun ⟨hsret, hc, hLt181⟩ => ?_
      rcases hsret.symm with rfl; rcases hc with rfl
      prog_inline
      intro ab _
      rw [ptsToUninit_split sretPtr 4 8 (by decide)]
      prog_steps_block
      prog_branch
      prog_steps_block
      prog_steps_block
      dsimp only [Val.encodeLE, Bridges.matchGprList]
      rw [bv32_ascii_upper_branch]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm : _ ⊢
        midAllocaRes «IPM».instIpmLogicAtomSep conversionsToUpper_l2.allocas ab ∗
        (ptsTo sretPtr .full (AsmCore.leBytes32 (asciiUpperBv32 (a0.truncate 32))) ∗
         ptsTo (sretPtr + 4#64) .full (AsmCore.leBytes64 0#64)) ∗ ctx) ?_
      exact sepConj_mono (Entails.refl _)
        (Entails.trans (sepConj_elim_left _ _) (ptsTo_caseTriple_of_u32_u64_zero sretPtr _))

public theorem to_upper_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlut : ctx ⊢ UppercaseLutAtomsLoaded pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id)
      ctx (toUpperSpec sretPtr c) .sysv := by
  have hLinked := toUpper_progLinked_full onExit pl ctx hcode hven hlookupCode hlookupVen
  refine abiCallOk_of_wpProgCall_sret (sym := 2) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun sret xs => ⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c⌝ ∗ ptsToUninit sretPtr 12)
    (fun _ _ => ptsTo sretPtr .full (caseTripleBytes (rustToUpper c)))
    (fun rb => by
      dsimp only [toUpperSpec, toUpperCallSpec, CallSpec.toAbiSpec, CallSpec.sret1, CallSpec.a64,
        CallSpec.listGetD, CallSig.readArgs, CallSig.sret, aapcs64GprVals, List.map, RegLoc.read,
        AbiVal.as64, List.headD]
      exact Entails.refl _)
    (fun rb _ => by
      dsimp only [toUpperSpec, toUpperCallSpec, CallSpec.toAbiSpec, CallSpec.sret1]
      exact Entails.refl _)
    (fun sret xs hLen => toUpper_wp_full onExit pl ctx hlut sretPtr c sret xs hLen)

public theorem to_upper_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlut : ctx ⊢ UppercaseLutAtomsLoaded pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id)
      (toUpperCallSpec sretPtr c) :=
  fnSpecAt_of_abiCallOk (to_upper_abiCallOk sretPtr c hcode hven hlookupCode hlookupVen hlut)

/-- Full Unicode `@[fn_spec]` contract for `core::unicode::unicode_data::conversions::to_upper`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upper"]
public theorem to_upper_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upper" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hlookupCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlookupVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions6lookupAtom pl)
    (hlut : ctx ⊢ UppercaseLutAtomsLoaded pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upper")
      (toUpperCallSpec sretPtr c) := by
  rw [hsym]; exact to_upper_atom_ok sretPtr c hcode hven hlookupCode hlookupVen hlut

public theorem to_upper_ascii_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id)
      ctx (toUpperAsciiSpec sretPtr c) .sysv := by
  have hLinked := toUpper_progLinked_ascii onExit pl ctx hcode hven
  refine abiCallOk_of_wpProgCall_sret (sym := 2) (ccId := 0) (nArgs := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun sret xs => ⌜sret = sretPtr ∧ (xs.headD 0#64).truncate 32 = c ∧ c.toNat < 181⌝ ∗ ptsToUninit sretPtr 12)
    (fun _ _ => ptsTo sretPtr .full (caseTripleBytes (asciiUpperBv32 c, 0#32, 0#32)))
    (fun rb => by
      dsimp only [toUpperAsciiSpec, toUpperAsciiCallSpec, CallSpec.toAbiSpec, CallSpec.sret1, CallSpec.a64,
        CallSpec.listGetD, CallSig.readArgs, CallSig.sret, aapcs64GprVals, List.map, RegLoc.read,
        AbiVal.as64, List.headD]
      exact Entails.refl _)
    (fun rb _ => by
      dsimp only [toUpperAsciiSpec, toUpperAsciiCallSpec, CallSpec.toAbiSpec, CallSpec.sret1]
      exact Entails.refl _)
    (fun sret xs hLen => toUpper_wp_ascii onExit pl ctx sretPtr c sret xs hLen)

public theorem to_upper_ascii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id)
      (toUpperAsciiCallSpec sretPtr c) :=
  fnSpecAt_of_abiCallOk (to_upper_ascii_abiCallOk sretPtr c hcode hven)

/-- Zero-ROData fast-path `@[fn_spec]` contract for `conversions::to_upper` on `c < 181`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upper"]
public theorem to_upper_ascii_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upper" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upperAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11conversions8to_upper")
      (toUpperAsciiCallSpec sretPtr c) := by
  rw [hsym]; exact to_upper_ascii_atom_ok sretPtr c hcode hven

end VerifiedLibraries.RustStd
