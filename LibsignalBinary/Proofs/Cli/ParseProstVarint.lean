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
import GeneratedLean.CliAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec

/-!
# `libsignal_cli` `prost::encoding::varint::decode_varint` Contract (`Cli.ParseProstVarint`)

Proves `cli_prost_decode_varint_atom_ok` for `cliDecodeVarintAtom` (`145i`) by single-atom
clone transfer (`codeAtomLoaded_rebindAtoms`) from `Spqr.ProtoVarintDec.prost_decode_varint_of_code`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono sepConj_mono_right sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (decodeVarint)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  cliDecodeVarintAtom CliProstDecodeErr0Own cliProstDecodeErr0Own_of_inner
  cliProstDecodeVarintSpec rebindPlAtoms codeAtomLoaded_rebindAtoms
)

private def varintPairs : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_225AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_68AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_226AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_69AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_227AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_70AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_228AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_71AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_229AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_72AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_230AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_73AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_231AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_74AtomId) ]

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

set_option maxRecDepth 2048 in
/-- `0-sorry` `AbiCallOk` contract for `libsignal_cli`'s
`prost::encoding::varint::decode_varint::<&[u8]>` (`cliDecodeVarintAtom`, `145i`). -/
theorem cli_prost_decode_varint_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hbs_lt : bs.length < 2 ^ 64)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeVarintAtom.id) ctx
      (cliProstDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  let pl' := rebindPlAtoms pl varintPairs
  have hcode : ctx ⊢ CodeAtomLoaded cliDecodeVarintAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hcode' : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_rebindAtoms cliDecodeVarintAtom
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom pl varintPairs
      rfl rfl rfl rfl rfl)
  have hslow : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail →
      AbiCallOk onExit (pl'.symAddr LibsignalBinary.Proofs.Spqr.Varint.spqrDecodeVarintSlowSym) ctx
        (LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr
          .full dq bs (32 + m.mallocStackNeed) (m.Heap physAvail slotsAvail)
          (fun kb ep => LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn m.Block ep kb 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))) := fun hbud => by
    refine AbiCallOk.conseq (by dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.decodeVarintSlowCallSpec]; omega)
      (fun rb => ?_) (fun _ rb' => ?_)
      (hext.decode_varint_slow_ok bufPtrPtr slicePtr dataPtr .full dq bs physAvail slotsAvail)
    · dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.decodeVarintSlowCallSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hbud Entails.rfl))))
    · dsimp only [LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowSpec,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.decodeVarintSlowCallSpec,
        LibsignalBinary.Proofs.Spqr.Varint.DecodeVarintSlowPost,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.DecodeVarintSlowPost]
      cases CryptoVerification.LibsignalTripleRatchet.varintSlow bs with
      | some _ => exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_elim_right _ _))))
      | none =>
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (AtomSep.sepExists_mono fun kb => sepConj_mono_right _ ?_)))
        rw [inner0_wire_eq_proto]; exact Entails.rfl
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
  have hspqr := LibsignalBinary.Proofs.Spqr.ProtoVarintDec.prost_decode_varint_of_code
    (pl := pl') m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail
    m.mallocStackNeed hbs_lt hcode' (hpl.no_veneers _ _) (hpl.no_veneers _ _) hslow herr
  have haddr : pl'.atomAddr LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom.id =
      pl.atomAddr cliDecodeVarintAtom.id := rfl
  rw [haddr] at hspqr
  refine AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec
      m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail
      (mallocPhysCost 72) (mallocSlotsCost 72) (160 + m.mallocStackNeed))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ rb' => ?_) hspqr
  dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec, cliProstDecodeVarintSpec]
  have heq := spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by omega)
  change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
    | .ok p => some p | .error _ => none) = decodeVarint bs at heq
  cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
  | ok p => rw [hsp] at heq; rw [← heq]; exact Entails.rfl
  | error e =>
    rw [hsp] at heq; rw [← heq]; dsimp only []
    refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
      pure_sepConj_elim_left fun ⟨hx0, hpa, hsa⟩ =>
        pure_sepConj_intro_left hx0 (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono (prostDecodeErrOwn_to_cli m.Block rb'.x1)
            (m.Heap_mono hpa hsa)))))

end LibsignalBinary.Proofs.Cli.ParseProstVarint
