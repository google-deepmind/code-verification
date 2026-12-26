/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Polynomial Protobuf Codec (`LibsignalBinary.Proofs.Spqr.PolyCodec`)

Unified facade re-exporting `AbiCallOk` contracts for:
- `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`),
- `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`),
- `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`), and
- `PolyDecoder::from_pb` (`polyDecoderFromPbAtom`),

connected to `CryptoVerification.LibsignalSpqrV1` and `LibsignalBinary.Proofs.Spqr.Defs`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodec

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Entails)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder ProtoPolynomialEncoder ProtoPolynomialDecoder PolynomialError
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom polyDecoderIntoPbAtom
  polyEncoderFromPbAtom polyDecoderFromPbAtom
  dropGluePoly16Atom dropGlueSortedSet16Atom
  SpqrPolyExtDeps
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropPlacement SpqrDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (DecIntoPbPlacement)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (EncIntoPbPlacement)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb (
  polyEncoderIntoPbSpec poly_encoder_into_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb (
  polyDecoderIntoPbSpec poly_decoder_into_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  encFromPbCallOffsets decFromPbCallOffsets
  SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb (
  polyEncoderFromPbTag64Spec polyEncoderFromPbSpec
  poly_encoder_from_pb_tag64_atom_ok poly_encoder_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb (
  polyDecoderFromPbSpec poly_decoder_from_pb_atom_ok
)
open LibsignalBinary.Generated.Spqr (cst16_off190Atom)

export LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbPhysCost intoPbSlotsCost decIntoPbReqs DecIntoPbPlacement
)
export LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement gf16SerializeBe
)
export LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb (
  polyEncoderIntoPbSpec polyEncoderIntoPbSpec_frameX16 polyEncoderIntoPbSpec_frameX30
  poly_encoder_into_pb_atom_ok
)
export LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb (
  polyDecoderIntoPbSpec polyDecoderIntoPbSpec_frameX16 polyDecoderIntoPbSpec_frameX30
  poly_decoder_into_pb_atom_ok
)
export LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx
  polyEncoderFromPbVal polyEncoder_fromPb_eq_ok
)
export LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  polyDecoderFromPbVal polyDecoder_fromPb_eq_ok polyDecoderFromPbVal_wf
  PolyEncoderResTag64Own polyEncoderResTag64Own_entails_resOwn
)
export LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  encFromPbPhysCost encFromPbSlotsCost decFromPbPhysCost decFromPbSlotsCost
)
export LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  PolyEncFromPbMaxOk PolyDecFromPbMaxOk
)
export LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb (
  polyEncoderFromPbStackNeed polyEncoderFromPbTag64Spec polyEncoderFromPbSpec
  poly_encoder_from_pb_tag64_atom_ok poly_encoder_from_pb_atom_ok
)
export LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb (
  polyEncoderFromPbTag64Spec_frameX16 polyEncoderFromPbTag64Spec_frameX30
  polyEncoderFromPbSpec_frameX16 polyEncoderFromPbSpec_frameX30
)
export LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb (
  polyDecoderFromPbStackNeed polyDecoderFromPbSpec
  polyDecoderFromPbSpec_frameX16 polyDecoderFromPbSpec_frameX30
  poly_decoder_from_pb_atom_ok
)

/-! ## Unified Placement & Persistent Context for `PolyCodec` -/

/-- Unified placement bundle for all four `Poly{Encoder,Decoder}::{into_pb,from_pb}` functions
(all fields defaulted with `by exact {}` / `by decide` on `LibsignalCliBinPlacement`). -/
structure SpqrPolyCodecPlacement (pl : LinkPlacement) : Prop where
  drop_pl : SpqrDropPlacement pl := by exact {}
  enc_into_pb : EncIntoPbPlacement pl := by exact {}
  dec_into_pb : DecIntoPbPlacement pl := by exact {}
  ven_enc_from_pb :
    ∀ off ∈ encFromPbCallOffsets, pl.veneerAt polyEncoderFromPbAtom.id off = none := by decide
  ven_dec_from_pb :
    ∀ off ∈ decFromPbCallOffsets, pl.veneerAt polyDecoderFromPbAtom.id off = none := by decide

theorem SpqrPolyCodecPlacement.toFromPb {pl : LinkPlacement}
    (hpl : SpqrPolyCodecPlacement pl) : SpqrPolyFromPbPlacement pl :=
  { ven_enc_from_pb := hpl.ven_enc_from_pb
    ven_dec_from_pb := hpl.ven_dec_from_pb
    drop_pl := hpl.drop_pl }

/-- Persistent `.text` + `.rodata` bundle for `Poly{Encoder,Decoder}::{into_pb,from_pb}`
(contains only direct `Spqr` atoms in `libsignalCliBinStaticConfig`). -/
@[expose] def SpqrPolyCodecCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyEncoderIntoPbAtom pl ∗
  CodeAtomLoaded polyDecoderIntoPbAtom pl ∗
  RODataAtomLoaded cst16_off190Atom pl ∗
  SpqrPolyFromPbCodeCtx pl

instance instSepPersistentSpqrPolyCodecCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyCodecCodeCtx pl) := by
  unfold SpqrPolyCodecCodeCtx
  infer_instance

/-- Unified `AbiCallOk` wrapper for `PolyEncoder::into_pb` under `SpqrPolyCodecCodeCtx` & `SpqrPolyExtDeps`. -/
theorem poly_encoder_into_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyCodecPlacement pl)
    (hctx : ctx ⊢ SpqrPolyCodecCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbSpec m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) :=
  poly_encoder_into_pb_atom_ok m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN
    hpl.enc_into_pb
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel))
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel))
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel))
    hdeps.shim_ok hdeps.alloc_ok hdeps.dealloc_ok

/-- Unified `AbiCallOk` wrapper for `PolyDecoder::into_pb` under `SpqrPolyCodecCodeCtx` & `SpqrPolyExtDeps`. -/
theorem poly_decoder_into_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyCodecPlacement pl)
    (hctx : ctx ⊢ SpqrPolyCodecCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbSpec m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) :=
  poly_decoder_into_pb_atom_ok m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN
    hpl.dec_into_pb
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel))
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel))
    hdeps.shim_ok hdeps.alloc_ok hdeps.dealloc_ok

/-- Unified `AbiCallOk` wrapper for `PolyEncoder::from_pb` (`Tag64`) under `SpqrPolyCodecCodeCtx`. -/
theorem poly_encoder_from_pb_tag64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyCodecPlacement pl)
    (hctx : ctx ⊢ SpqrPolyCodecCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbTag64Spec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) :=
  poly_encoder_from_pb_tag64_atom_ok m outPtr pbPtr pb res
    physAvail slotsAvail allocSN deallocSN reallocSN hpl.toFromPb
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel)) hdeps

/-- Unified `AbiCallOk` wrapper for `PolyEncoder::from_pb` under `SpqrPolyCodecCodeCtx`. -/
theorem poly_encoder_from_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyCodecPlacement pl)
    (hctx : ctx ⊢ SpqrPolyCodecCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) :=
  poly_encoder_from_pb_atom_ok m outPtr pbPtr pb res
    physAvail slotsAvail allocSN deallocSN reallocSN hpl.toFromPb
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel)) hdeps

/-- Unified `AbiCallOk` wrapper for `PolyDecoder::from_pb` under `SpqrPolyCodecCodeCtx`. -/
theorem poly_decoder_from_pb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyCodecPlacement pl)
    (hctx : ctx ⊢ SpqrPolyCodecCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) :=
  poly_decoder_from_pb_atom_ok m outPtr pbPtr pb res
    physAvail slotsAvail allocSN deallocSN reallocSN hpl.toFromPb
    (Entails.trans hctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel)) hdeps

end LibsignalBinary.Proofs.Spqr.PolyCodec
