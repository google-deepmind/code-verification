/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.StaticTypes
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` Signal Protocol Subsystem Specification (Live Scope)

Module-level placement, loaded-code context, and specification contract for
`GeneratedLean.ProtocolAtoms` (`libsignal-protocol`, `libsignal-core`, and `signal-crypto` in
`LibsignalBinary`).

## Live Call-Graph Scope
Only functions reachable from `libsignal-cli` `init`, `send`, `recv`, and malformed-`argv` paths
under `ElfImage.loadState` (`AT_HWCAP = 0x2319fb#64`, `.bss` `MAX_LOG_LEVEL_FILTER = 0`, `1 GiB`
physical memory budget) require contracts in `ProtocolSatisfiesModule`:
- **Pruned (`Call::Keygen`)**: `PrivateKey::calculate_signature*`, `SignedPreKeyRecord::new`,
  `KyberPreKeyRecord::new`, `PreKeyRecord::new`, and key-generation-only wrappers.
- **Pruned (`AT_HWCAP = 0x2319fb#64`)**: software fallback `aes::soft::fixslice*` (`STORAGE = 1#8`).
- **Pruned (`MAX_LOG_LEVEL_FILTER = 0`)**: `log::__private_api::log*` formatting branches under
  persistent `MaxLogOffCtx pl`.
- **Pruned (`1 GiB` no-OOM)**: `alloc::raw_vec::handle_error` / `capacity_overflow` cold paths.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Spec

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolExtRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep)
open LibsignalBinary.Proofs.Protocol.CoreCurve (publicKeyTryFromSym publicKeyDeserializeSpec)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx
)
open LibsignalBinary.Proofs.Protocol.BundleSpec1 (ProtocolFullExtDeps)
open LibsignalBinary.Proofs.Protocol.BundleSpec (ProtocolSatisfiesFull)

export LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx ProtocolKeygenContracts
)

/-- Static placement invariants for the `ProtocolAtoms` subsystem (`libsignal-protocol`,
`libsignal-core`, `signal-crypto`). -/
structure ProtocolPlacement (pl : LinkPlacement) : Prop where
  wf : pl = pl := rfl

/-- Persistent code and `.rodata` context required by the `ProtocolAtoms` subsystem
(`147` primary `GeneratedLean.ProtocolAtoms` code and `.rodata` atoms). -/
@[expose] def ProtocolLoadedCtx (pl : LinkPlacement) : SepProp :=
  ProtocolFullLoadedCtx pl

instance instSepPersistentProtocolLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolLoadedCtx pl) := by
  unfold ProtocolLoadedCtx
  infer_instance

/-- Module-level `SatisfiesModule` contract for the Signal protocol subsystem (`libsignal-protocol`,
`libsignal-core`, `signal-crypto` in `LibsignalBinary`). -/
structure ProtocolSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : ProtocolPlacement pl
  public_key_try_from_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)),
      ProtocolPlacementCore pl →
      (ctx ⊢ ProtocolLoadedCtx pl) →
      (ctx ⊢ MaxLogOffCtx pl) →
      (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 →
      (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr publicKeyTryFromSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)
  full_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (F : ShaCompress) (Rep : EdPointRep)
      (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
      (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)),
      ProtocolFullPlacement pl →
      (ctx ⊢ ProtocolLoadedCtx pl) →
      (ctx ⊢ ProtocolExtRoCtx pl) →
      ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A →
      ProtocolSatisfiesFull onExit pl ctx m F Rep kyberDecaps spqrInitB2A

end LibsignalBinary.Proofs.Protocol.Spec
