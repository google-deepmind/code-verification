/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.ProtoCodecRoundTrip -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreKeysAddr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsProst4
import LibsignalBinary.Proofs.Protocol.SessionBuild6a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge
import LibsignalBinary.Proofs.Protocol.SessionEncode4

/-!
# Core & Codec Subsystem Bundles (`Protocol.BundleSpec1`)

Defines the external runtime/callee bundle `ProtocolFullExtDeps`, discharges the internal
`ProtocolProstPrimitives`, `ProtocolSessionRecordCodecs`, and `publicKeyIsCanonicalAtom` seams from
`ProtocolFullPlacement` + `ProtocolFullLoadedCtx`, and assembles `ProtocolCoreContracts` and
`ProtocolCodecContracts` (`0-sorry`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.BundleSpec1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails ptsToU8
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memmoveAtom MuslRustLeavesPlacement MuslRustLeavesCtx MuslAllocDepsCtx
  memcpyUninitSpec memcpy_uninit_sym_ok memsetUninitSpec memset_uninit_sym_ok memmoveInBufSpec
)
open VerifiedLibraries.RustStd (FmtWriteVtable)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey SignalMessage)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolExtRoCtx
  sessionInvalidSessionErrorFmtSym senderKeysInvalidSessionErrorFmtSym
  deviceIdFmtSym protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (derivePublicKeyBytesSym)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx
  ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  protocolFullLoadedCtx_to_carved protocolFullLoadedCtx_to_allocDrop
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_pqxdhCanon protocolFullLoadedCtx_to_crypto
  protocolFullLoadedCtx_to_codecs protocolFullLoadedCtx_to_codecsCore
  protocolFullLoadedCtx_to_codecsCoreNoTryFrom
  protocolFullLoadedCtx_to_session protocolFullLoadedCtx_to_sessionCore
  protocolFullLoadedCtx_to_ratchetCore protocolFullLoadedCtx_to_extra
  protocolFullLoadedCtx_to_fmtAndErr protocolExtRoCtx_to_mergedRo
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep x25519PublicFromStaticCallSpec ProtocolExtDeps derive_public_key_bytes_crypto_ok
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_of_carved)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (decodeVarintSlowOk_of_spqr)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeyEqSym publicKeyDeserializeSym publicKeyTryFromSym publicKeySerializeSym
  privateKeySerializeSym privateKeyCalculateAgreementSym
  curveKeyPairFromPubPrivSym curveKeyPairSerdeFromPubPrivSym
  publicKeyEqSpec publicKeyDeserializeSpec publicKeySerializeSpec privateKeySerializeSpec
  privateKeyCalculateAgreementSpec curveKeyPairFromPubPrivSpec curveKeyPairSerdeFromPubPrivSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok public_key_try_from_sym_ok
  public_key_serialize_sym_ok private_key_serialize_sym_ok private_key_calculate_agreement_sym_ok
  curve_key_pair_from_public_and_private_sym_ok curve_key_pair_serde_from_public_and_private_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  serviceIdParseSym identityKeyTryFromSym identityKeyDecodeSym identityKeyIsSameAccountSym
  kemPublicKeyLengthSym kemKeyPairFromPubPrivSym kemKeyPairSerdeFromPubPrivSym
  kemCiphertextSerializeSym
  serviceIdParseSpec identityKeyDecodeSpec identityKeyIsSameAccountSpec
  kemPublicKeyLengthSpec kemKeyPairFromPubPrivSpec kemCiphertextSerializeSpec
  service_id_parse_sym_ok identity_key_try_from_sym_ok identity_key_decode_sym_ok
  identity_key_is_same_account_sym_ok kem_public_key_length_sym_ok
  kem_key_pair_from_public_and_private_sym_ok kem_key_pair_serde_from_public_and_private_sym_ok
  kem_ciphertext_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (
  publicKeyIsCanonicalSym publicKeyIsCanonicalSpec8k public_key_is_canonical_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigSym publicKeyVerifySigPure publicKeyVerifySigSpec
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2 (public_key_verify_sig_sym_ok)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  identityKeyPairTryFromSym IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS
  identityKeyPairTryFromSpec identityKeyPairTryFromFixedSpec
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4 (
  identity_key_pair_try_from_sym_spqr_ok identity_key_pair_try_from_fixed_sym_spqr_ok
)
open LibsignalBinary.Proofs.Protocol.CoreFmt (
  ProtocolFmtDeps protocolFmtSpec InvalidSessionErrorAt
  deviceIdFmtStackNeed protocolAddressFmtStackNeed protocolAddressFmtChunks
  session_invalid_session_error_fmt_sym_ok sender_keys_invalid_session_error_fmt_sym_ok
  device_id_fmt_sym_ok protocol_address_fmt_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (
  preKeyRecordKeyPairSym preKeyRecordDeserializeSym DECODE_SPK_PHYS DECODE_SPK_SLOTS
  preKeyRecordKeyPairSpec preKeyRecordDeserializeSpec pre_key_record_key_pair_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (prostDecodeSubStack)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey (
  pre_key_record_deserialize_sym_ok pre_key_record_deserialize_sym_32k_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeProtocolAddresses OtrAddressesOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  signalMessageVerifyMacSym signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4 (signal_message_verify_mac_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  signalMessageNewSym signalMessageNewCallSpec signalMessageNewPhysNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (signal_message_new_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smTryFromPhysNeed smTryFromSlotsNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (
  signalMessageTryFromSym signalMessageTryFromSpec signalMessageTryFromFullSpec
  signal_message_try_from_sym_ok signal_message_try_from_full_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  pksmTryFromSym pksmTryFromSpec pksmNewSym pksmNewSpec pksmBuild
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3 (
  pksmTryFromWiredPhysNeed pksmTryFromWiredSlotsNeed pksmTryFromWiredStackNeed
  pksm_try_from_wired_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (
  PksmNewBounded pksmNewPhysCost pksmNewSlotsCost pksmNewStackNeed pksmNewPhysNeed pksmNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm5 (pksm_new_sym_ok pksm_new_sym_need_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (memmove_in_buf_in_ctx)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (ProtocolSessionRecordCodecs)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (
  sessionStructureEncodeRawSpec session_structure_encode_raw_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.SessionMerge (session_structure_merge_field_carved_ok)

/-! ## 1. External Dependencies & Internal Seam Discharges -/

/-- Complete external callee/runtime assumption bundle for general `(m : MallocngIface onExit pl)`
`Protocol` contracts (`Runtime`, `Wire`, `Crypto`, `Supplement`, `Spqr`, `musl` memory leaves, and
`___rust_realloc` shrink). -/
structure ProtocolFullExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)) : Prop where
  ext : ProtocolExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A
  supp : ProtocolExtSupplement onExit pl ctx kyberDecaps
  memset_ok : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  memmoveCode : ctx ⊢ CodeAtomLoaded memmoveAtom pl
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide
  realloc_shrink_ok : RdlReallocShrinkOk ctx m

/-- Constructs `ProtocolFullExtDeps` directly from `MuslRustLeavesPlacement` + `MuslRustLeavesCtx`. -/
theorem ProtocolFullExtDeps.ofMusl {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (ext : ProtocolExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A)
    (supp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hmusl : MuslRustLeavesPlacement pl) (hmctx : ctx ⊢ MuslRustLeavesCtx pl)
    (hshrink : RdlReallocShrinkOk ctx m) :
    ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A :=
  { ext := ext
    supp := supp
    memset_ok := AbiCallOk.mono_ctx
      (Entails.trans hmctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
      (memset_uninit_sym_ok hmusl.sym_memset)
    memmoveCode := Entails.trans hmctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel)
    ndef_memcpy := hmusl.ndef_memcpy
    realloc_shrink_ok := hshrink }

theorem memcpy_uninit_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolFullPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.core.runtime.sym_memcpy)

theorem memmove_in_buf_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolFullPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  memmove_in_buf_in_ctx base bufBs dstOff srcOff hpl.core hrt hmemmove hpl.sym_memmove hndef_memcpy

theorem prostPrimitives_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolProstPrimitives onExit pl ctx m :=
  protocolProstPrimitives_of_carved m hpl.core (protocolFullLoadedCtx_to_carved hctx)
    deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.wire deps.ext.spqr

theorem sessionRecordCodecs_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolSessionRecordCodecs onExit pl ctx m := by
  have hprost := prostPrimitives_of_deps hpl hctx deps
  have hmext := ProtocolMergeExtDeps.ofParts hprost deps.ext.wire deps.ext.spqr
  refine ⟨hmext, ?_, ?_⟩
  · intro depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa
    exact session_structure_merge_field_carved_ok m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs pa sa hpl.core (protocolFullLoadedCtx_to_carved hctx)
      (protocolExtRoCtx_to_mergedRo hextRo) deps.ext.runtimeCtx deps.ext.mallocCtx hmext
  · intro selfPtr vecPtr bufPtr dq cap sd bs
    refine AbiCallOk.conseq
      (spec := sessionStructureEncodeRawSpec m.Block selfPtr vecPtr bufPtr dq sd cap bs)
      (by decide : 256 ≤ 320) ?_ (fun _ _ => Entails.rfl)
      (session_structure_encode_raw_ctx_ok m m.Block selfPtr vecPtr bufPtr dq sd cap bs
        hpl.core (protocolFullLoadedCtx_to_codecsCoreNoTryFrom hctx) (protocolFullLoadedCtx_to_sessionCore hctx)
        deps.ext.runtimeCtx hprost)
    intro rb
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hcap, _⟩ =>
      pure_sepConj_intro_left ⟨hx0, hx1, hcap⟩ Entails.rfl

theorem public_key_is_canonical_atom_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk) := fun pkPtr dq pk =>
  hplCanon.sym_22 ▸ public_key_is_canonical_sym_ok pkPtr dq pk hpl.core hplCanon
    (protocolFullLoadedCtx_to_pqxdhCanon hctx)
    deps.ext.crypto.mont_to_ed_ok
    (fun ptPtr dqPt pt P => deps.ext.crypto.ed_torsion_free_ok ptPtr dqPt pt P hplTf hctxTf)

/-! ## 2. `libsignal-core` & Key/Address/Display Contracts (`ProtocolCoreContracts`) -/

structure ProtocolCoreContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  public_key_eq_ok : ∀ ptrA ptrB dqA dqB pkA pkB,
    AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)
  public_key_deserialize_ok : ∀ sretPtr slicePtr dqSlice bs,
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)
  public_key_try_from_ok : ∀ sretPtr slicePtr dqSlice bs,
    AbiCallOk onExit (pl.symAddr publicKeyTryFromSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)
  public_key_serialize_ok : ∀ pkPtr dqPk pk pa sa,
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeSpec m pkPtr dqPk pk pa sa)
  private_key_serialize_ok : ∀ sretPtr skPtr dqSk sk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeSpec m sretPtr skPtr dqSk sk pa sa)
  private_key_calculate_agreement_ok : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
      (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa)
  curve_key_pair_from_pub_priv_ok : ∀ sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs,
    AbiCallOk onExit (pl.symAddr curveKeyPairFromPubPrivSym) ctx
      (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs)
  curve_key_pair_serde_from_pub_priv_ok : ∀ block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs,
    AbiCallOk onExit (pl.symAddr curveKeyPairSerdeFromPubPrivSym) ctx
      (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs)
  derive_public_key_bytes_ok : ∀ sretPtr skPtr dqSk skBs stackNeed, 1920 ≤ stackNeed →
    AbiCallOk onExit (pl.symAddr derivePublicKeyBytesSym) ctx
      (x25519PublicFromStaticCallSpec sretPtr skPtr dqSk skBs stackNeed)
  service_id_parse_ok : ∀ sretPtr strPtr dqStr str,
    AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)
  identity_key_try_from_ok : ∀ block sretPtr slicePtr dqSlice bs,
    AbiCallOk onExit (pl.symAddr identityKeyTryFromSym) ctx
      (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs)
  identity_key_decode_ok : ∀ block sretPtr slicePtr dqSlice bs,
    AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) ctx
      (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs)
  identity_key_is_same_account_ok :
    ∀ ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB,
      AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx
        (identityKeyIsSameAccountSpec m.Block ikAPtr addrAPtr ikBPtr addrBPtr
          dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB)
  kem_public_key_length_ok : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec
  kem_key_pair_from_pub_priv_ok : ∀ sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa,
    AbiCallOk onExit (pl.symAddr kemKeyPairFromPubPrivSym) ctx
      (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa)
  kem_key_pair_serde_from_pub_priv_ok : ∀ sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa,
    AbiCallOk onExit (pl.symAddr kemKeyPairSerdeFromPubPrivSym) ctx
      (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa)
  kem_ciphertext_serialize_ok : ∀ selfPtr dq ct pa sa,
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCiphertextSerializeSpec m selfPtr dq ct pa sa)
  public_key_is_canonical_ok : ∀ pkPtr dq pk,
    ProtocolPqxdhCanonPlacement pl → EdwardsTorsionFreePlacement pl →
    (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
      (publicKeyIsCanonicalSpec8k pkPtr dq pk)
  public_key_verify_sig_ok : ∀ pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed,
    9472 ≤ stackNeed →
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure m.Heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed)
  identity_key_pair_try_from_ok : ∀ sretPtr slicePtr dqSlice bs pa sa pn sn st,
    IDKP_TRY_FROM_PHYS ≤ pn → IDKP_TRY_FROM_SLOTS ≤ sn → 224 + prostDecodeSubStack m ≤ st →
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs pa sa pn sn st)
  identity_key_pair_try_from_fixed_ok : ∀ sretPtr slicePtr dqSlice bs pa sa,
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs pa sa)
  session_invalid_session_error_fmt_ok :
    ∀ {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (fdeps : ProtocolFmtDeps onExit pl ctx vt)
      selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s,
      AbiCallOk onExit (pl.symAddr sessionInvalidSessionErrorFmtSym) ctx
        (protocolFmtSpec vt fdeps.strStackNeed True
          (InvalidSessionErrorAt selfPtr strPtr rdq sdq bs) [bs] selfPtr fmtPtr dataPtr fdq flags prec s)
  sender_keys_invalid_session_error_fmt_ok :
    ∀ {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (fdeps : ProtocolFmtDeps onExit pl ctx vt)
      selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s,
      AbiCallOk onExit (pl.symAddr senderKeysInvalidSessionErrorFmtSym) ctx
        (protocolFmtSpec vt fdeps.strStackNeed True
          (InvalidSessionErrorAt selfPtr strPtr rdq sdq bs) [bs] selfPtr fmtPtr dataPtr fdq flags prec s)
  device_id_fmt_ok :
    ∀ {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (fdeps : ProtocolFmtDeps onExit pl ctx vt)
      selfPtr vdq v fmtPtr dataPtr fdq flags prec s,
      AbiCallOk onExit (pl.symAddr deviceIdFmtSym) ctx
        (protocolFmtSpec vt (deviceIdFmtStackNeed fdeps) (selfPtr.toNat + 1 ≤ 2 ^ 64)
          (ptsToU8 selfPtr vdq v) [formatDecimalNat v.toNat] selfPtr fmtPtr dataPtr fdq flags prec s)
  protocol_address_fmt_ok :
    ∀ {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (fdeps : ProtocolFmtDeps onExit pl ctx vt)
      block addrPtr dq nameBytes deviceId fmtPtr dataPtr fdq flags prec s,
      AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
        (protocolFmtSpec vt (protocolAddressFmtStackNeed fdeps) True
          (ProtocolAddressOwn block addrPtr dq nameBytes deviceId)
          (protocolAddressFmtChunks nameBytes deviceId) addrPtr fmtPtr dataPtr fdq flags prec s)

theorem protocolCoreContracts_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolCoreContracts onExit pl ctx m :=
  have hcore := protocolFullLoadedCtx_to_core hctx
  have hcanon := protocolFullLoadedCtx_to_pqxdhCanon hctx
  have halloc := protocolFullLoadedCtx_to_allocDrop hctx
  have hcodecs := protocolFullLoadedCtx_to_codecsCoreNoTryFrom hctx
  have hextra := protocolFullLoadedCtx_to_extra hctx
  have hmro := protocolExtRoCtx_to_mergedRo hextRo
  have hfmt := protocolFullLoadedCtx_to_fmtAndErr hctx hextRo
  have hmc := memcpy_uninit_of_deps hpl deps.ext.runtimeCtx
  { public_key_eq_ok := fun ptrA ptrB dqA dqB pkA pkB =>
      public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl.core hcore deps.supp.subtle_black_box_dalek_ok
    public_key_deserialize_ok := fun sretPtr slicePtr dqSlice bs =>
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl.core hcore
        deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    public_key_try_from_ok := fun sretPtr slicePtr dqSlice bs =>
      public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hpl.core hcore
        deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    public_key_serialize_ok := fun pkPtr dqPk pk pa sa =>
      public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl.core deps.ext.runtime hcore
        deps.ext.runtimeCtx deps.ext.mallocCtx
    private_key_serialize_ok := fun sretPtr skPtr dqSk sk pa sa =>
      private_key_serialize_sym_ok m sretPtr skPtr dqSk sk pa sa hpl.core deps.ext.runtime hcore
        deps.ext.runtimeCtx deps.ext.mallocCtx
    private_key_calculate_agreement_ok := fun sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa =>
      private_key_calculate_agreement_sym_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa
        hpl.core deps.ext.runtime deps.ext.crypto hcore hmro deps.ext.runtimeCtx
        deps.ext.mallocCtx deps.supp.subtle_black_box_dalek_ok
    curve_key_pair_from_pub_priv_ok := fun sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs =>
      curve_key_pair_from_public_and_private_sym_ok sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs
        hpl.core hcore deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    curve_key_pair_serde_from_pub_priv_ok := fun block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs =>
      curve_key_pair_serde_from_public_and_private_sym_ok block sretPtr pubPtr privPtr
        dqPub dqPriv pubBs privBs hpl.core hcore deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    derive_public_key_bytes_ok := fun sretPtr skPtr dqSk skBs stackNeed hst =>
      derive_public_key_bytes_crypto_ok sretPtr skPtr dqSk skBs stackNeed hst
        hpl.ext.extra hextra deps.ext.crypto
    service_id_parse_ok := fun sretPtr strPtr dqStr str =>
      service_id_parse_sym_ok sretPtr strPtr dqStr str hpl.core deps.ext.wire hcore
    identity_key_try_from_ok := fun block sretPtr slicePtr dqSlice bs =>
      identity_key_try_from_sym_ok block sretPtr slicePtr dqSlice bs hpl.core hcore
        deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    identity_key_decode_ok := fun block sretPtr slicePtr dqSlice bs =>
      identity_key_decode_sym_ok block sretPtr slicePtr dqSlice bs hpl.core hcore
        deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    identity_key_is_same_account_ok := fun ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB =>
      identity_key_is_same_account_sym_ok ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB
        ikA nameA devA ikB nameB devB hpl.core deps.ext.wire hcore deps.supp.subtle_black_box_dalek_ok
    kem_public_key_length_ok := kem_public_key_length_sym_ok hpl.core hcore
    kem_key_pair_from_pub_priv_ok := fun sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa =>
      kem_key_pair_from_public_and_private_sym_ok m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs
        pa sa hpl.core deps.ext.runtime hcore deps.ext.runtimeCtx deps.ext.mallocCtx
    kem_key_pair_serde_from_pub_priv_ok := fun sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs pa sa =>
      kem_key_pair_serde_from_public_and_private_sym_ok m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs
        pa sa hpl.core deps.ext.runtime hcore deps.ext.runtimeCtx deps.ext.mallocCtx
    kem_ciphertext_serialize_ok := fun selfPtr dq ct pa sa =>
      kem_ciphertext_serialize_sym_ok m selfPtr dq ct pa sa hpl.core deps.ext.runtime hcore
        deps.ext.runtimeCtx deps.ext.mallocCtx
    public_key_is_canonical_ok := fun pkPtr dq pk hplCanon hplTf hctxTf =>
      public_key_is_canonical_sym_ok pkPtr dq pk hpl.core hplCanon hcanon
        deps.ext.crypto.mont_to_ed_ok
        (fun ptPtr dqPt pt P => deps.ext.crypto.ed_torsion_free_ok ptPtr dqPt pt P hplTf hctxTf)
    public_key_verify_sig_ok := fun pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed hst =>
      public_key_verify_sig_sym_ok m.Heap pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs
        pa sa stackNeed hst
        hpl.core hcore hmc deps.memset_ok (deps.ext.crypto.sha512_compress_ok pa sa)
        deps.ext.crypto.mont_to_ed_ok deps.ext.crypto.ed_compress_ok deps.ext.crypto.ed_neg_ok
        deps.ext.crypto.scalar_wide_ok deps.ext.crypto.scalar_mod_ok deps.ext.crypto.ed_dsmb_ok
        deps.supp.subtle_black_box_dalek_ok
    identity_key_pair_try_from_ok := fun sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst =>
      identity_key_pair_try_from_sym_spqr_ok m sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst
        hpl.core halloc hcore hcodecs deps.ext.runtimeCtx deps.ext.mallocCtx
        deps.ext.maxLogOff hpl.log_align hpl.log_bnd deps.ext.wire deps.ext.spqr
    identity_key_pair_try_from_fixed_ok := fun sretPtr slicePtr dqSlice bs pa sa =>
      identity_key_pair_try_from_fixed_sym_spqr_ok m sretPtr slicePtr dqSlice bs pa sa
        hpl.core halloc hcore hcodecs deps.ext.runtimeCtx deps.ext.mallocCtx
        deps.ext.maxLogOff hpl.log_align hpl.log_bnd deps.ext.wire deps.ext.spqr
    session_invalid_session_error_fmt_ok := fun vt fdeps selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s =>
      session_invalid_session_error_fmt_sym_ok vt fdeps selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s
        hpl.core hpl.ext hfmt
    sender_keys_invalid_session_error_fmt_ok := fun vt fdeps selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s =>
      sender_keys_invalid_session_error_fmt_sym_ok vt fdeps selfPtr strPtr rdq sdq bs fmtPtr dataPtr fdq flags prec s
        hpl.core hpl.ext hfmt
    device_id_fmt_ok := fun vt fdeps selfPtr vdq v fmtPtr dataPtr fdq flags prec s =>
      device_id_fmt_sym_ok vt fdeps selfPtr vdq v fmtPtr dataPtr fdq flags prec s hpl.core hpl.ext hfmt
    protocol_address_fmt_ok := fun vt fdeps block addrPtr dq nameBytes deviceId fmtPtr dataPtr fdq flags prec s =>
      protocol_address_fmt_sym_ok vt fdeps block addrPtr dq nameBytes deviceId fmtPtr dataPtr fdq flags prec s
        hpl.core hpl.ext hfmt }

/-! ## 3. Wire & PreKey Codec Contracts (`ProtocolCodecContracts`) -/

structure ProtocolCodecContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) : Prop where
  pre_key_record_key_pair_ok : ∀ block sretPtr recPtr dqRec pubBs privBs preKeyId,
    AbiCallOk onExit (pl.symAddr preKeyRecordKeyPairSym) ctx
      (preKeyRecordKeyPairSpec block sretPtr recPtr dqRec pubBs privBs preKeyId 304)
  pre_key_record_deserialize_ok : ∀ sretPtr slicePtr dqSlice bs pa sa pn sn st,
    DECODE_SPK_PHYS ≤ pn → DECODE_SPK_SLOTS ≤ sn → 208 + prostDecodeSubStack m ≤ st →
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs pa sa pn sn st)
  pre_key_record_deserialize_32k_ok : ∀ sretPtr slicePtr dqSlice bs pa sa,
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs pa sa
        DECODE_SPK_PHYS DECODE_SPK_SLOTS
        (32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))))
  signal_message_verify_mac_ok :
    ∀ sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr
      dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs senderIk receiverIk macKey pa sa,
      (sm.addresses ≠ none →
        addrOwn = ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
          ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
          ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) ctx
        (signalMessageVerifyMacSpec F m sretPtr smPtr senderAddrPtr recipientAddrPtr
          senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
          sm addrOwn serializedAddrs senderIk receiverIk macKey pa sa)
  signal_message_new_ok :
    ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey serializedAddrs srk counter prevCounter
      ct pqMsg localIk remoteIk pa sa,
      AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
          ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
          ver macKey (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
          serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
          pa sa (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m))
  signal_message_try_from_full_ok : ∀ sretPtr slicePtr dqSlice bs pa sa,
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        pa sa (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length) (smTryFromStackNeed m))
  signal_message_try_from_ok : ∀ sretPtr slicePtr dqSlice bs pa sa,
    (∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none) →
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        pa sa (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length) (smTryFromStackNeed m))
  pksm_try_from_wired_ok : ∀ sretPtr slicePtr dqSlice bs pa sa pn sn st,
    pksmTryFromWiredPhysNeed bs.length ≤ pn →
    pksmTryFromWiredSlotsNeed bs.length ≤ sn →
    pksmTryFromWiredStackNeed m ≤ st →
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs pa sa pn sn st)
  pksm_new_ok :
    ∀ sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
      kyberOpt baseKey ik sm innerAddrs pa sa pn sn st,
      PksmNewBounded kyberOpt sm →
      pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ pn →
      pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ sn →
      pksmNewStackNeed m ≤ st →
      AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
        (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
          ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sn st)
  pksm_new_need_ok :
    ∀ sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
      kyberOpt baseKey ik sm innerAddrs pa sa pn sn st,
      PksmNewBounded kyberOpt sm →
      pksmNewPhysNeed kyberOpt sm ≤ pn →
      pksmNewSlotsNeed ≤ sn →
      pksmNewStackNeed m ≤ st →
      AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
        (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
          ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sn st)

theorem protocolCodecContracts_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolCodecContracts onExit pl ctx m F :=
  have hcore := protocolFullLoadedCtx_to_core hctx
  have hcrypto := protocolFullLoadedCtx_to_crypto hctx
  have hcodecs := protocolFullLoadedCtx_to_codecs hctx
  have hcodecsCore := protocolFullLoadedCtx_to_codecsCore hctx
  have hcodecsNoTf := protocolFullLoadedCtx_to_codecsCoreNoTryFrom hctx
  have halloc := protocolFullLoadedCtx_to_allocDrop hctx
  have hrat := protocolFullLoadedCtx_to_ratchetCore hctx
  have hmro := protocolExtRoCtx_to_mergedRo hextRo
  have hmc := memcpy_uninit_of_deps hpl deps.ext.runtimeCtx
  have hprost := prostPrimitives_of_deps hpl hctx deps
  have hslow := decodeVarintSlowOk_of_spqr deps.ext.spqr
  { pre_key_record_key_pair_ok := fun block sretPtr recPtr dqRec pubBs privBs preKeyId =>
      pre_key_record_key_pair_sym_ok block sretPtr recPtr dqRec pubBs privBs preKeyId
        hpl.core hcore hcodecsNoTf deps.ext.maxLogOff hpl.log_align hpl.log_bnd
    pre_key_record_deserialize_ok := fun sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst =>
      pre_key_record_deserialize_sym_ok m sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst
        hpl.core halloc hcodecsNoTf deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.wire deps.ext.spqr hprost
    pre_key_record_deserialize_32k_ok := fun sretPtr slicePtr dqSlice bs pa sa =>
      pre_key_record_deserialize_sym_32k_ok m sretPtr slicePtr dqSlice bs pa sa
        hpl.core halloc hcodecsNoTf deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.wire deps.ext.spqr hprost
    signal_message_verify_mac_ok := fun sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac sm addrOwn serializedAddrs senderIk receiverIk macKey pa sa haddr =>
      signal_message_verify_mac_sym_ok F m sretPtr smPtr senderAddrPtr recipientAddrPtr
        senderIkPtr receiverIkPtr macKeyPtr dqSm dqSik dqRik dqMac
        sm addrOwn serializedAddrs senderIk receiverIk macKey pa sa haddr
        hpl.core deps.ext.runtime deps.ext.wire hcore hcrypto hcodecs
        deps.ext.maxLogOff deps.ext.runtimeCtx deps.ext.mallocCtx
        deps.supp.subtle_black_box_hpke_ok deps.ext.crypto.sha256_compress_ok
        hmc deps.memset_ok hpl.log_align hpl.log_bnd
    signal_message_new_ok := fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa =>
      signal_message_new_sym_ok F m deps.ext.wire hprost macKeyPtr localAddrOptPtr remoteAddrPtr
        srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
        hpl.core deps.ext.runtime hcore hcrypto hcodecs deps.ext.runtimeCtx deps.ext.mallocCtx
        deps.ext.crypto.sha256_compress_ok hmc deps.memset_ok
    signal_message_try_from_full_ok := fun sretPtr slicePtr dqSlice bs pa sa =>
      signal_message_try_from_full_sym_ok m deps.ext.wire hprost sretPtr slicePtr dqSlice bs pa sa
        hpl.core hcore hcodecsCore halloc hrat hmro deps.ext.maxLogOff deps.ext.runtimeCtx
        deps.ext.mallocCtx hslow deps.realloc_shrink_ok hpl.log_align hpl.log_bnd
    signal_message_try_from_ok := fun sretPtr slicePtr dqSlice bs pa sa hno =>
      signal_message_try_from_sym_ok m deps.ext.wire hprost sretPtr slicePtr dqSlice bs pa sa hno
        hpl.core hcore hcodecsCore halloc hrat hmro deps.ext.maxLogOff deps.ext.runtimeCtx
        deps.ext.mallocCtx hslow deps.realloc_shrink_ok hpl.log_align hpl.log_bnd
    pksm_try_from_wired_ok := fun sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst =>
      pksm_try_from_wired_sym_ok m deps.ext.wire hprost sretPtr slicePtr dqSlice bs pa sa pn sn st
        hpl.core hcore hcodecsCore halloc hrat hmro deps.ext.maxLogOff deps.ext.runtimeCtx
        deps.ext.mallocCtx hslow deps.realloc_shrink_ok hpn hsn hst hpl.log_align hpl.log_bnd
    pksm_new_ok := fun sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sn st hbnd hpc hsc hst =>
      pksm_new_sym_ok m hprost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
        kyberOpt baseKey ik sm innerAddrs pa sa pn sn st hpl.core deps.ext.runtime hcore hcodecsNoTf
        deps.ext.runtimeCtx deps.ext.mallocCtx hbnd hpc hsc hst
    pksm_new_need_ok := fun sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs pa sa pn sn st hbnd hpn hsn hst =>
      pksm_new_sym_need_ok m hprost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
        kyberOpt baseKey ik sm innerAddrs pa sa pn sn st hpl.core deps.ext.runtime hcore hcodecsNoTf
        deps.ext.runtimeCtx deps.ext.mallocCtx hbnd hpn hsn hst }

end LibsignalBinary.Proofs.Protocol.BundleSpec1
