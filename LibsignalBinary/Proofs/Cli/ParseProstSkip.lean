/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstSkip1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import GeneratedLean.CliAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkip

/-!
# `libsignal_cli` `prost::encoding::skip_field` Contract (`Cli.ParseProstSkip`)

Proves `cli_prost_skip_field_atom_ok` for `cliSkipFieldAtom` (`105i`) by single-atom clone transfer
(`codeAtomLoaded_rebindAtoms`) from `Spqr.ProtoVarintSkip.prost_skip_field_of_code`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstSkip

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 sepExists sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono sepConj_mono_right
)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstDecodeErr0Own cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz
  rebindPlAtoms codeAtomLoaded_rebindAtoms
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (
  cliSkipFieldAtom cliProstSkipFieldSpec
  decodeKey_some_drop skipGroup_step_nonEndGroup skipField_some_suffix
  skipField_fuel_irrel skipGroup_fuel_irrel key_and7_toNat lsr_w_3_toNat
)

private def skipPairs : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Spqr.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtomId) ]

private def cliWtToSpqr : WireType → CryptoVerification.LibsignalSpqrV1.Proto.WireType
  | .varint => .varint
  | .sixtyFourBit => .SixtyFourBit
  | .lengthDelimited => .lengthDelimited
  | .startGroup => .startGroup
  | .endGroup => .endGroup
  | .thirtyTwoBit => .ThirtyTwoBit

private def spqrWtToCli : CryptoVerification.LibsignalSpqrV1.Proto.WireType → WireType
  | .varint => .varint
  | .SixtyFourBit => .sixtyFourBit
  | .lengthDelimited => .lengthDelimited
  | .startGroup => .startGroup
  | .endGroup => .endGroup
  | .ThirtyTwoBit => .thirtyTwoBit

private theorem cliWtToSpqr_u8 (wt : WireType) :
    (cliWtToSpqr wt).toU32.truncate 8 = BitVec.ofNat 8 wt.toNat := by
  cases wt <;> rfl

private theorem spqr_decodeVarintAux_eq_cli :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8)),
      fuel + idx = 10 → idx < 10 →
      (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc bs with
       | .ok p => some p | .error _ => none) =
        CryptoVerification.LibsignalProtoCodec.decodeVarintAux idx acc bs
  | 0, _, _, _, h, hlt => by omega
  | fuel + 1, idx, acc, [], _, _ => rfl
  | fuel + 1, idx, acc, b :: rest, hsum, _ => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux
      CryptoVerification.LibsignalProtoCodec.decodeVarintAux
    by_cases h9 : idx = 9
    · subst h9; simp only [beq_self_eq_true, ↓reduceIte, show 7 * 9 = 63 from rfl]
      by_cases hb2 : b ≥ 0x02#8
      · have hle : 2 ≤ b.toNat := BitVec.le_def.mp hb2
        simp only [hb2, ↓reduceIte]; split <;> [simp [hle]; rfl]
      · have hlt : b.toNat < 2 := by
          have := mt BitVec.le_def.mpr hb2; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hb2, ↓reduceIte, show b.toNat ≤ 0x7f by omega, show ¬ (2 ≤ b.toNat) by omega,
          and_false]; rfl
    · have h9f : (idx == 9) = false := beq_false_of_ne h9
      simp only [h9f, Bool.false_eq_true, ↓reduceIte, show 7 * idx = idx * 7 from Nat.mul_comm 7 idx]
      by_cases hlt : b < 0x80#8
      · have hle : b.toNat ≤ 0x7f := by
          have := BitVec.lt_def.mp hlt; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hlt, hle, ↓reduceIte, h9, false_and]; rfl
      · have hgt : ¬ (b.toNat ≤ 0x7f) := by
          have := mt BitVec.lt_def.mpr hlt; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hlt, hgt, ↓reduceIte, h9]
        exact spqr_decodeVarintAux_eq_cli fuel (idx + 1) _ rest (by omega) (by omega)

private theorem spqr_decodeVarint_eq_cli (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
     | .ok p => some p | .error _ => none) = decodeVarint bs :=
  spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by omega)

private theorem spqr_dropExact_eq_skipBytes (n : Nat) (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.dropExact n bs with
     | .ok r => some r | .error _ => none) = skipBytes n bs := by
  unfold skipBytes
  by_cases hlt : bs.length < n
  · rw [LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase.dropExact_err_of_gt hlt]; simp [hlt]
  · rw [LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase.dropExact_ok_of_le (by omega)]; simp [hlt]

private theorem spqr_ofU64_eq_ofNat (key : BitVec 64) :
    (CryptoVerification.LibsignalSpqrV1.Proto.WireType.ofU64? (key &&& 0x7#64)).map spqrWtToCli =
      WireType.ofNat? (key.toNat % 8) := by
  have hm := key_and7_toNat key
  have hlt : (key &&& 0x7#64).toNat < 8 := by omega
  have hc : (key &&& 0x7#64).toNat = 0 ∨ (key &&& 0x7#64).toNat = 1 ∨
      (key &&& 0x7#64).toNat = 2 ∨ (key &&& 0x7#64).toNat = 3 ∨
      (key &&& 0x7#64).toNat = 4 ∨ (key &&& 0x7#64).toNat = 5 ∨
      (key &&& 0x7#64).toNat = 6 ∨ (key &&& 0x7#64).toNat = 7 := by omega
  rw [← hm]
  rcases hc with h | h | h | h | h | h | h | h
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 2#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 4#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 5#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 6#64) h]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 7#64) h]; rfl

private theorem spqr_decodeKey_eq_cli (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.decodeKey bs with
     | .ok ((t, w), r) => some ((t.toNat, spqrWtToCli w), r) | .error _ => none) = decodeKey bs := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeKey decodeKey
  have hd := spqr_decodeVarint_eq_cli bs
  cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
  | error e => rw [hsp] at hd; simp [← hd, Bind.bind, Except.bind]
  | ok p =>
    obtain ⟨key, rest⟩ := p; rw [hsp] at hd; simp only [← hd, Bind.bind, Except.bind]
    by_cases hgt : 2 ^ 32 ≤ key.toNat
    · have hgt' : key > 0xffffffff#64 := BitVec.lt_def.mpr (by
        rw [show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl]; omega)
      simp only [hgt, hgt', ↓reduceIte]
    · have hle' : ¬ (key > 0xffffffff#64) := fun h => by
        have := BitVec.lt_def.mp h
        rw [show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl] at this; omega
      simp only [hgt, hle', ↓reduceIte]
      have hwt_eq := spqr_ofU64_eq_ofNat key
      cases hwt : CryptoVerification.LibsignalSpqrV1.Proto.WireType.ofU64? (key &&& 0x7#64) with
      | none => rw [hwt] at hwt_eq; simp [← hwt_eq]
      | some w =>
        rw [hwt] at hwt_eq; simp only [← hwt_eq, Option.map_some]
        have htag := (lsr_w_3_toNat (by omega : key.toNat < 2 ^ 32)).1
        by_cases hlt1 : key.toNat / 8 < 1
        · have hlt1' : (key >>> 3).truncate 32 < CryptoVerification.LibsignalSpqrV1.Proto.MIN_TAG :=
            BitVec.lt_def.mpr (by rw [htag]; exact hlt1)
          simp [hlt1, hlt1']
        · have hge1' : ¬ ((key >>> 3).truncate 32 < CryptoVerification.LibsignalSpqrV1.Proto.MIN_TAG) :=
            fun h => hlt1 (by have := BitVec.lt_def.mp h; rw [htag] at this; exact this)
          simp [hlt1, hge1', htag]

private theorem spqr_skipFieldAux_eq_cli :
    ∀ (depth : Nat) (wt : WireType) (tag : BitVec 32) (bs : List (BitVec 8)),
      (match CryptoVerification.LibsignalSpqrV1.Proto.skipFieldAux depth (cliWtToSpqr wt) tag bs with
       | .ok r => some r | .error _ => none) =
        skipField (2 * bs.length + 2) depth tag.toNat wt bs
  | 0, _, _, _ => rfl
  | depth' + 1, wt, tag, bs => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.skipFieldAux
    cases wt with
    | endGroup => rfl
    | varint =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        CryptoVerification.LibsignalSpqrV1.Proto.skipFieldNonGroup, skipField, skipScalar,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Bind.bind, Except.bind]
      have hd := spqr_decodeVarint_eq_cli bs
      cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs <;> simp [hsp] at hd <;> simp [← hd]
    | sixtyFourBit =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        CryptoVerification.LibsignalSpqrV1.Proto.skipFieldNonGroup, skipField, skipScalar,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact spqr_dropExact_eq_skipBytes 8 bs
    | thirtyTwoBit =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        CryptoVerification.LibsignalSpqrV1.Proto.skipFieldNonGroup, skipField, skipScalar,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact spqr_dropExact_eq_skipBytes 4 bs
    | lengthDelimited =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        CryptoVerification.LibsignalSpqrV1.Proto.skipFieldNonGroup, skipField, skipScalar,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Bind.bind, Except.bind]
      have hd := spqr_decodeVarint_eq_cli bs
      cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
      | error _ => simp [hsp] at hd; simp [← hd]
      | ok p => simp [hsp] at hd; simp [← hd, spqr_dropExact_eq_skipBytes]
    | startGroup =>
      simp only [cliWtToSpqr, beq_self_eq_true, ↓reduceIte, skipField,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      suffices hloop : ∀ (fuel : Nat) (s : List (BitVec 8)), s.length ≤ fuel →
          (match CryptoVerification.LibsignalSpqrV1.Proto.skipGroupLoop
              (CryptoVerification.LibsignalSpqrV1.Proto.skipFieldAux depth') fuel tag s with
           | .ok r => some r | .error _ => none) =
            skipGroup (2 * s.length + 1) (depth' + 1) tag.toNat s from
        hloop bs.length bs (Nat.le_refl _)
      intro fuel; induction fuel with
      | zero =>
        intro s hs; have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; rfl
      | succ f ih_f =>
        intro s hs
        unfold CryptoVerification.LibsignalSpqrV1.Proto.skipGroupLoop
        have hdk := spqr_decodeKey_eq_cli s
        cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey s with
        | error _ => rw [hsp] at hdk; simp [Bind.bind, Except.bind, skipGroup, ← hdk]
        | ok p =>
          obtain ⟨⟨itag, iwt⟩, rest⟩ := p
          rw [hsp] at hdk; simp only [Bind.bind, Except.bind]
          have hlt := (decodeKey_some_drop hdk.symm).1
          by_cases heg : iwt = .endGroup
          · subst heg
            simp only [beq_self_eq_true, ↓reduceIte, skipGroup, ← hdk, spqrWtToCli]
            by_cases heq : itag = tag
            · subst heq; simp
            · have hne : itag.toNat ≠ tag.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
              simp [heq, hne]
          · have hne : spqrWtToCli iwt ≠ .endGroup := by cases iwt <;> simp_all [spqrWtToCli]
            have hbe : (iwt == .endGroup) = false := beq_false_of_ne heg
            rw [skipGroup_step_nonEndGroup hdk.symm hne]
            have hinv : cliWtToSpqr (spqrWtToCli iwt) = iwt := by cases iwt <;> rfl
            have hsub := spqr_skipFieldAux_eq_cli depth' (spqrWtToCli iwt) itag rest
            rw [hinv] at hsub
            have hfuel : skipField (2 * s.length) depth' itag.toNat (spqrWtToCli iwt) rest =
                skipField (2 * rest.length + 2) depth' itag.toNat (spqrWtToCli iwt) rest :=
              skipField_fuel_irrel _ _ _ _ _ _ (by omega) (Nat.le_refl _)
            simp only [Nat.add_sub_cancel]; rw [hfuel, ← hsub]
            cases hsi : CryptoVerification.LibsignalSpqrV1.Proto.skipFieldAux depth' iwt itag rest with
            | error _ => simp [hbe]
            | ok rest' =>
              simp only [hbe, Bool.false_eq_true, ↓reduceIte]
              have hle' := (skipField_some_suffix _ _ _ _ _ _ (by rw [← hsub, hsi])).1
              rw [ih_f rest' (by omega)]
              exact skipGroup_fuel_irrel _ _ _ _ _ (Nat.le_refl _) (by omega)

private theorem inner0_wire_eq_proto (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) :
    LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] =
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] := by
  unfold LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn
    LibsignalBinary.Proofs.Wire.Prost.ProstStackBufOwn
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn
  simp

private theorem prostDecodeErrOwn_to_cli (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn block boxPtr 0 ⊢
      CliProstDecodeErr0Own block boxPtr := by
  unfold LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn
  refine sepExists_elim fun kb => sepExists_elim fun sc => sepExists_elim fun es =>
    pure_sepConj_elim_left fun ⟨_, hkind, hes0, hsc0⟩ => ?_
  have hes_nil : es = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hsc_zero : sc = 0 := by omega
  subst hes_nil; subst hsc_zero; rw [inner0_wire_eq_proto]
  have hlen : LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kb 0 [] ⊢
      ⌜kb.length = 48⌝ ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kb 0 [] := by
    unfold LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn
    refine sepExists_elim fun sp => pure_sepConj_elim_left fun hb => ?_
    let body : BitVec 64 → SepProp := fun stackPtr =>
      ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
        boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗
      ptsToU64 boxPtr .full (BitVec.ofNat 64 0) ∗ ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
      ptsToU64 (boxPtr + 16#64) .full
        (BitVec.ofNat 64 ([] : List LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackEntry).length) ∗
      ptsTo (boxPtr + 24#64) .full kb ∗ block boxPtr 72 ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 stackPtr []
    exact pure_sepConj_intro_left hb.2.2.2.2
      (Entails.trans (pure_sepConj_intro_left hb Entails.rfl) (sepExists_intro body sp))
  exact Entails.trans hlen (pure_sepConj_elim_left fun h48 =>
    cliProstDecodeErr0Own_of_inner block boxPtr kb ⟨h48, hkind⟩)

private theorem cli_to_prostDecodeErrOwn (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢
      LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn block boxPtr 0 := by
  refine Entails.trans (cliProstDecodeErr0Own_peek_nz block boxPtr) (pure_sepConj_elim_left fun hnz => ?_)
  unfold CliProstDecodeErr0Own LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn
  refine sepExists_elim fun kb => pure_sepConj_elim_left fun hkind => ?_
  let G : List (BitVec 8) → Nat → List LibsignalBinary.Proofs.Wire.Prost.ProstStackEntry → SepProp :=
    fun kb' sc es =>
      ⌜boxPtr ≠ 0#64 ∧ LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstKindNonOwning kb' ∧
        es.length ≤ 0 ∧ sc ≤ 4 * es.length⌝ ∗
      LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kb' sc es
  rw [← inner0_wire_eq_proto]
  exact Entails.trans (pure_sepConj_intro_left ⟨hnz, hkind.2, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
    (Entails.trans (sepExists_intro (G kb 0) [])
      (Entails.trans (sepExists_intro (fun sc => sepExists (G kb sc)) 0)
        (sepExists_intro (fun kb' => sepExists fun sc => sepExists (G kb' sc)) kb)))

set_option maxRecDepth 2048 in
/-- `0-sorry` `AbiCallOk` contract for `libsignal_cli`'s `prost::encoding::skip_field::<&[u8]>`
(`cliSkipFieldAtom`, `105i`). -/
theorem cli_prost_skip_field_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hbs_lt : bs.length < 2 ^ 64)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSkipFieldAtom.id) ctx
      (cliProstSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  let pl' := rebindPlAtoms pl skipPairs
  have hcode : ctx ⊢ CodeAtomLoaded cliSkipFieldAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hcode' : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.skipFieldAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_rebindAtoms cliSkipFieldAtom
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.skipFieldAtom pl skipPairs rfl rfl rfl rfl rfl)
  have hven : LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone pl'
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.skipFieldAtom.id
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.skipFieldOffs = true := by
    simp [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone,
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.skipFieldOffs, pl', rebindPlAtoms, hpl.no_veneers]
  have hdec : ∀ (curPtr : BitVec 64) (s : List (BitVec 8)), s.length < 2 ^ 64 →
      AbiCallOk onExit (pl'.atomAddr LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom.id) ctx
        (LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec m.Heap m.Block
          bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail
          (mallocPhysCost 72) (mallocSlotsCost 72) (160 + m.mallocStackNeed)) := fun curPtr s hs_lt => by
    refine AbiCallOk.conseq
      (spec := LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliProstDecodeVarintSpec
        m.Heap m.Block bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail m.mallocStackNeed)
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ rb' => ?_)
      (cli_prost_decode_varint_atom_ok m bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail hs_lt hpl hctx hext)
    dsimp only [LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliProstDecodeVarintSpec,
      LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec]
    have hd := spqr_decodeVarint_eq_cli s
    cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint s with
    | ok p => rw [hsp] at hd; rw [← hd]; exact Entails.rfl
    | error _ =>
      rw [hsp] at hd; rw [← hd]; dsimp only []
      refine pure_sepConj_elim_left fun hx0 =>
        Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 72))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 72))
      exact pure_sepConj_intro_left ⟨hx0, Nat.le_refl _, Nat.le_refl _⟩
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono (cli_to_prostDecodeErrOwn m.Block rb'.x1) Entails.rfl))))
  have herr : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl'.symAddr LibsignalBinary.Proofs.Spqr.Defs.extProstDecodeErrorFromSym) ctx
        (LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
          m.Heap m.Block kindPtr .full kindBytes pa sa m.mallocStackNeed) := fun kp kb pa sa => by
    have h := hext.wire.prost_err_from_ok kp .full kb pa sa
    have hspec : LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
        m.Heap m.Block kp .full kb pa sa m.mallocStackNeed =
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec
          m.Heap m.Block kp .full kb pa sa (32 + m.mallocStackNeed) := by
      unfold LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec
      congr 1; funext _ rb'; rw [inner0_wire_eq_proto]
    rw [hspec]; exact h
  have hspqr := LibsignalBinary.Proofs.Spqr.ProtoVarintSkip.prost_skip_field_of_code
    (pl := pl') m.Heap m.Block (cliWtToSpqr wt) tag depth bufPtrPtr slicePtr dataPtr dq bs
    physAvail slotsAvail m.mallocStackNeed hbs_lt hcode' hven hdec herr
  have haddr : pl'.atomAddr LibsignalBinary.Proofs.Spqr.ProtoVarintBase.skipFieldAtom.id =
      pl.atomAddr cliSkipFieldAtom.id := rfl
  rw [haddr] at hspqr
  refine AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostSkipFieldSpec
      m.Heap m.Block (cliWtToSpqr wt) tag depth bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
      (96 * (depth + 1) + 160 + m.mallocStackNeed))
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hspqr
  · dsimp only [cliProstSkipFieldSpec, LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostSkipFieldSpec]
    rw [cliWtToSpqr_u8 wt]; exact Entails.rfl
  · dsimp only [cliProstSkipFieldSpec, LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostSkipFieldSpec]
    have hsk := spqr_skipFieldAux_eq_cli depth wt tag bs
    change (match CryptoVerification.LibsignalSpqrV1.Proto.skipField (cliWtToSpqr wt) tag bs depth with
      | .ok r => some r | .error _ => none) = skipField (2 * bs.length + 2) depth tag.toNat wt bs at hsk
    cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.skipField (cliWtToSpqr wt) tag bs depth with
    | ok r => rw [hsp] at hsk; rw [← hsk]; exact Entails.rfl
    | error _ =>
      rw [hsp] at hsk; rw [← hsk]; dsimp only []
      refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
        pure_sepConj_elim_left fun ⟨hpa, hsa⟩ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono (prostDecodeErrOwn_to_cli m.Block rb'.x0) (m.Heap_mono hpa hsa))))

end LibsignalBinary.Proofs.Cli.ParseProstSkip
