/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Protocol.Spec
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundlePure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve

/-!
# `libsignal-cli` Signal Protocol Subsystem Proof Entrypoint (`Protocol.Top`)

Public entrypoint for the `Protocol` subsystem in [LibsignalBinary](../../../README.md):
1. Re-exports `ProtocolFullPlacement`, `ProtocolFullLoadedCtx`, and context projections from
   `Protocol.BundleLoadedCtx`;
2. Re-exports reachable-session pure invariants (`ReachPqInvCli`, `reachPq_invCli`,
   `reachPq_senderChainClamped`, `reachPq_protocolInvs`) from `Protocol.BundlePure`;
3. Re-exports structured subsystem contract bundles (`ProtocolFullExtDeps`, `ProtocolCoreContracts`,
   `ProtocolCodecContracts`, `ProtocolSessionContracts`, `ProtocolRatchetPqxdhContracts`,
   `ProtocolPoolExtDeps`, `ProtocolPoolAllocContracts`, `ProtocolSatisfiesFull`) from
   `Protocol.BundleSpec1`, `Protocol.BundleSpec2`, and `Protocol.BundleSpec`;
4. Proves `0-sorry` top-level theorems `protocol_satisfies`, `protocol_full_satisfies`, and
   `protocol_pool_satisfies`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Top

open Arm64.Process (ProcessOutcome)
open AtomSep (GName SepProp SepPersistent)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Proofs.Protocol.Spec (
  ProtocolPlacement ProtocolLoadedCtx ProtocolSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolExtRoCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx protocolFullLoadedCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (public_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep)
open LibsignalBinary.Proofs.Protocol.BundleSpec1 (ProtocolFullExtDeps)
open LibsignalBinary.Proofs.Protocol.BundleSpec (
  ProtocolPoolExtDeps ProtocolPoolAllocContracts ProtocolSatisfiesFull
  protocolPoolAllocContracts_holds protocolSatisfiesFull_holds
)

export LibsignalBinary.Proofs.Protocol.Spec (
  ProtocolPlacement ProtocolLoadedCtx ProtocolSatisfiesModule
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx
  protocolFullLoadedCtx_to_carved protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_core
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx protocolFullLoadedCtx_to_pqxdhCanon
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolSessionCoreCtx protocolSessionCtx_to_core protocolFullLoadedCtx_to_sessionCore
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolCodecsCoreNoTryFromCtx ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolCodecsCtx_to_core protocolFullLoadedCtx_to_codecsCore
  protocolFullLoadedCtx_to_codecsCoreNoTryFrom
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolRatchetCoreCtx ProtocolMkgGenCtx ProtocolSetSessionStateCtx
  ProtocolSessionSerializeCtx ProtocolFindRecvChainCtx
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolHandshakeKeysDeriveCtx ProtocolRootKeyCreateChainCtx
  ProtocolPqxdhAcceptCtx ProtocolInitBobSessionCtx ProtocolConsumeMkCtx
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx
  protocolRatchetPqxdhCtx_to_core protocolFullLoadedCtx_to_ratchetCore
  protocolFullLoadedCtx_to_setSessionState
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_findRecvChain
  protocolFullLoadedCtx_to_mkgGen protocolFullLoadedCtx_to_handshakeKeysDerive
  protocolFullLoadedCtx_to_rootKeyCreateChain
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_pqxdhAccept protocolFullLoadedCtx_to_initBobSession
  protocolFullLoadedCtx_to_consumeMk protocolFullLoadedCtx_to_ckMsgKeys
  protocolFullLoadedCtx_to_ckNext
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_codecs
  protocolFullLoadedCtx_to_session protocolFullLoadedCtx_to_ratchetPqxdh
  protocolFullLoadedCtx_to_extra
)
export LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_fmtPrimary protocolFullLoadedCtx_to_fmtAndErr
  protocolExtRoCtx_to_mergedRo
)
export LibsignalBinary.Proofs.Protocol.BundlePure (
  ReachPqInvCli reachPq_invCli reachPq_senderChainClamped sessionOfExtras reachPq_protocolInvs
)
export LibsignalBinary.Proofs.Protocol.BundleSpec1 (
  ProtocolFullExtDeps ProtocolCoreContracts ProtocolCodecContracts
  protocolCoreContracts_holds protocolCodecContracts_holds
)
export LibsignalBinary.Proofs.Protocol.BundleSpec2 (
  ProtocolSessionContracts ProtocolRatchetPqxdhContracts
  protocolSessionContracts_holds protocolRatchetPqxdhContracts_holds
)
export LibsignalBinary.Proofs.Protocol.BundleSpec (
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore
)
export LibsignalBinary.Proofs.Protocol.BundleSpec (
  mallocngWithFrame_block mallocngWithFrame_mallocStackNeed
  mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
)
export LibsignalBinary.Proofs.Protocol.BundleSpec (
  ProtocolPoolExtDeps ProtocolPoolCodecNoTryFromContracts ProtocolPoolCodecContracts
  ProtocolPoolAllocContracts ProtocolSatisfiesFull
)
export LibsignalBinary.Proofs.Protocol.BundleSpec (
  protocolPoolCodecNoTryFromContracts_of_core protocolPoolCodecContracts_of_core
)
export LibsignalBinary.Proofs.Protocol.BundleSpec (
  session_record_serialize_pool_with_frame_ok ratchet_consume_mk_abort_loc_pool_of_ctxs
  protocolPoolAllocContracts_of_codecsCore protocolPoolAllocContracts_holds
  protocolSatisfiesFull_holds
)

/-- Module-level link interface satisfaction (`0-sorry`, matching `Protocol.Spec`). -/
theorem protocol_satisfies {pl : LinkPlacement} (hpl : ProtocolPlacement pl) :
    ProtocolSatisfiesModule pl where
  placement := hpl
  public_key_try_from_ok sretPtr slicePtr dqSlice bs hplC hctx hlog hal hbnd :=
    public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hplC
      (protocolFullLoadedCtx_to_core hctx) hlog hal hbnd
  full_ok m F Rep kyberDecaps spqrInitB2A hplF hctx hextRo deps :=
    protocolSatisfiesFull_holds m F Rep kyberDecaps spqrInitB2A hplF hctx hextRo deps

/-- Complete `Protocol` subsystem contract bundle (`0-sorry`) assembling `core`, `codecs`,
`session`, `ratchetPqxdh`, and `.gib2` `pool` contracts from `ProtocolFullPlacement`,
`ProtocolFullLoadedCtx`, `ProtocolExtRoCtx`, and `ProtocolFullExtDeps`. -/
theorem protocol_full_satisfies {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolSatisfiesFull onExit pl ctx m F Rep kyberDecaps spqrInitB2A :=
  protocolSatisfiesFull_holds m F Rep kyberDecaps spqrInitB2A hpl hctx hextRo deps

/-- Direct `.gib2` pooled `mallocng` contracts (`0-sorry`) from `ProtocolFullPlacement`,
`ProtocolFullLoadedCtx`, `ProtocolExtRoCtx`, and `ProtocolPoolExtDeps`. -/
theorem protocol_pool_satisfies {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {hplM : MallocngPlacement pl} {muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {γ : GName}
    {heapFrame : SepProp}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps) :
    ProtocolPoolAllocContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F :=
  protocolPoolAllocContracts_holds hpl hctx hextRo pdeps

end LibsignalBinary.Proofs.Protocol.Top
