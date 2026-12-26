/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import

/-!
# Duplicate-Free Primary `Protocol` Placement & Loaded Context (`Protocol.BundleLoadedCtx`)

Packages `ProtocolFullPlacement pl` (every field defaulted via `:= by exact {}` /
`:= by constructor <;> decide` / `:= by decide` so whole-binary `{}` placement synthesis succeeds
automatically) and `ProtocolFullLoadedCtx pl` (`147` strictly distinct primary
`GeneratedLean.ProtocolAtoms` code and `.rodata` atoms) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.BundleLoadedCtx

open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memmoveAtom)
open VerifiedLibraries.Mallocng (MallocngPlacement)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom
)
open LibsignalBinary.Generated.Spqr (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom
)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym decodeVarintSlowSym ProtocolPlacementCore ProtocolPqxdhCanonPlacement
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPqxdhCanonCtx ProtocolCryptoCtx ProtocolCodecsCtx
  ProtocolSessionCoreCtx ProtocolSessionCtx protocolSessionCtx_to_core
  ProtocolRatchetPqxdhCtx ProtocolCarvedCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx ProtocolCodecsCoreCtx
  protocolCodecsCoreCtx_to_noTryFrom protocolCodecsCtx_to_core protocolCodecsCtx_to_coreNoTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRatchetCoreCtx ProtocolMkgGenCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolRootKeyCreateChainCtx ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx
  ProtocolFindRecvChainCtx ProtocolConsumeMkCtx ProtocolChainKeyMsgKeysCtx
  ProtocolChainKeyNextCtx ProtocolSetSessionStateCtx ProtocolSessionSerializeCtx
  protocolRatchetPqxdhCtx_to_core protocolRatchetPqxdhCtx_to_mkgGen
  protocolRatchetPqxdhCtx_to_handshakeKeysDerive protocolRatchetPqxdhCtx_to_rootKeyCreateChain
  protocolRatchetPqxdhCtx_to_pqxdhAccept protocolRatchetPqxdhCtx_to_initBobSession
  protocolRatchetPqxdhCtx_to_consumeMk protocolRatchetPqxdhCtx_to_ckMsgKeys
  protocolRatchetPqxdhCtx_to_ckNext protocolCarvedCtx_to_findRecvChain
  protocolCarvedCtx_to_setSessionState protocolCarvedCtx_to_sessionSerialize
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolPlacement2 ProtocolFmtPrimaryRoCtx ProtocolFmtAndErrRoCtx ProtocolExtRoCtx
  protocolFmtAndErrRoCtx_of_primary_ext
)

export LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolSessionCoreCtx protocolSessionCtx_to_core
)
export LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx ProtocolCodecsCoreCtx
  protocolCodecsCoreCtx_to_noTryFrom protocolCodecsCtx_to_core protocolCodecsCtx_to_coreNoTryFrom
)
export LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolRatchetCoreCtx ProtocolMkgGenCtx ProtocolSetSessionStateCtx
  ProtocolSessionSerializeCtx protocolRatchetPqxdhCtx_to_core
)
export LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolHandshakeKeysDeriveCtx ProtocolRootKeyCreateChainCtx
  ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx ProtocolFindRecvChainCtx
)
export LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx
  protocolRatchetPqxdhCtx_to_mkgGen protocolRatchetPqxdhCtx_to_handshakeKeysDerive
)
export LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_rootKeyCreateChain protocolRatchetPqxdhCtx_to_pqxdhAccept
  protocolRatchetPqxdhCtx_to_initBobSession protocolRatchetPqxdhCtx_to_consumeMk
  protocolRatchetPqxdhCtx_to_ckMsgKeys
)
export LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  protocolRatchetPqxdhCtx_to_ckNext protocolCarvedCtx_to_findRecvChain
  protocolCarvedCtx_to_setSessionState protocolCarvedCtx_to_sessionSerialize
)
export LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings protocolFmtAndErrRoCtx_of_primary_ext
)

/-- Complete static placement invariants for `GeneratedLean.ProtocolAtoms` and its `MuslRust` /
`Mallocng` / `Spqr.Varint` link edges. Every field carries a `:= by exact {}`,
`:= by constructor <;> decide`, or `:= by decide` default. -/
structure ProtocolFullPlacement (pl : LinkPlacement) : Prop where
  core : ProtocolPlacementCore pl := by exact {}
  ext : ProtocolPlacement2 pl := by exact {}
  mallocng : MallocngPlacement pl := by constructor <;> decide
  sym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide
  log_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide
  log_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide
  ro169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide
  ro297_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide
  ro320_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide
  sym_spqr_varint_slow :
    pl.symAddr decodeVarintSlowSym =
      pl.atomAddr
        rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom.id := by
    decide
  ven_spqr_varint_slow :
    pl.veneerAt
      rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom.id
      0x58 = none := by
    decide

/-- Duplicate-free persistent context of all `147` primary `GeneratedLean.ProtocolAtoms` code and
`.rodata` atoms (`136` in `ProtocolCarvedCtx`, `1` in `ProtocolExtraCtx`, `10` in
`ProtocolFmtPrimaryRoCtx`). -/
@[expose] def ProtocolFullLoadedCtx (pl : LinkPlacement) : SepProp :=
  ProtocolCarvedCtx pl ∗
  ProtocolExtraCtx pl ∗
  ProtocolFmtPrimaryRoCtx pl

instance instSepPersistentProtocolFullLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolFullLoadedCtx pl) := by
  unfold ProtocolFullLoadedCtx
  infer_instance

theorem protocolFullLoadedCtx_to_carved {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolCarvedCtx pl :=
  Entails.trans hctx (by unfold ProtocolFullLoadedCtx; sep_cancel)

theorem protocolFullLoadedCtx_to_allocDrop {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolAllocDropCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toAllocDrop

theorem protocolFullLoadedCtx_to_core {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolCoreCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toCore

theorem protocolFullLoadedCtx_to_pqxdhCanon {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolPqxdhCanonCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toPqxdhCanon

theorem protocolFullLoadedCtx_to_crypto {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolCryptoCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toCrypto

theorem protocolFullLoadedCtx_to_codecs {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolCodecsCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toCodecs

theorem protocolFullLoadedCtx_to_codecsCore {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolCodecsCoreCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_codecs hctx) protocolCodecsCtx_to_core

theorem protocolFullLoadedCtx_to_codecsCoreNoTryFrom {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_codecsCore hctx) protocolCodecsCoreCtx_to_noTryFrom

theorem protocolFullLoadedCtx_to_session {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolSessionCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toSession

theorem protocolFullLoadedCtx_to_sessionCore {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolSessionCoreCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_session hctx) protocolSessionCtx_to_core

theorem protocolFullLoadedCtx_to_setSessionState {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolSetSessionStateCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) protocolCarvedCtx_to_setSessionState

theorem protocolFullLoadedCtx_to_sessionSerialize {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolSessionSerializeCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) protocolCarvedCtx_to_sessionSerialize

theorem protocolFullLoadedCtx_to_findRecvChain {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolFindRecvChainCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) protocolCarvedCtx_to_findRecvChain

theorem protocolFullLoadedCtx_to_ratchetPqxdh {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolRatchetPqxdhCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_carved hctx) ProtocolCarvedCtx.toRatchetPqxdh

theorem protocolFullLoadedCtx_to_ratchetCore {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolRatchetCoreCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx) protocolRatchetPqxdhCtx_to_core

theorem protocolFullLoadedCtx_to_mkgGen {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolMkgGenCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx) protocolRatchetPqxdhCtx_to_mkgGen

theorem protocolFullLoadedCtx_to_handshakeKeysDerive {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_handshakeKeysDerive

theorem protocolFullLoadedCtx_to_rootKeyCreateChain {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolRootKeyCreateChainCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_rootKeyCreateChain

theorem protocolFullLoadedCtx_to_pqxdhAccept {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolPqxdhAcceptCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_pqxdhAccept

theorem protocolFullLoadedCtx_to_initBobSession {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolInitBobSessionCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_initBobSession

theorem protocolFullLoadedCtx_to_consumeMk {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolConsumeMkCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_consumeMk

theorem protocolFullLoadedCtx_to_ckMsgKeys {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_ckMsgKeys

theorem protocolFullLoadedCtx_to_ckNext {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolChainKeyNextCtx pl :=
  Entails.trans (protocolFullLoadedCtx_to_ratchetPqxdh hctx)
    protocolRatchetPqxdhCtx_to_ckNext

theorem protocolFullLoadedCtx_to_extra {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolExtraCtx pl :=
  Entails.trans hctx (by unfold ProtocolFullLoadedCtx; sep_cancel)

theorem protocolFullLoadedCtx_to_fmtPrimary {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl) : ctx ⊢ ProtocolFmtPrimaryRoCtx pl :=
  Entails.trans hctx (by unfold ProtocolFullLoadedCtx; sep_cancel)

theorem protocolFullLoadedCtx_to_fmtAndErr {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hext : ctx ⊢ ProtocolExtRoCtx pl) :
    ctx ⊢ ProtocolFmtAndErrRoCtx pl :=
  protocolFmtAndErrRoCtx_of_primary_ext (protocolFullLoadedCtx_to_fmtPrimary hctx) hext

theorem protocolExtRoCtx_to_mergedRo {pl : LinkPlacement} {ctx : SepProp}
    (hext : ctx ⊢ ProtocolExtRoCtx pl) : ctx ⊢ ProtocolMergedRoCtx pl :=
  Entails.trans hext (by unfold ProtocolExtRoCtx; sep_cancel)

end LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
