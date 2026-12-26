/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst8
import LibsignalBinary.Proofs.Protocol.CodecsProst12

/-!
# `libsignal-protocol` `prost::encoding` Primitive Bundle Discharge (`Protocol.CodecsProst`)

Assembles the 6 `0-sorry` `prost::encoding` primitive contracts (`P038`, `P039`, `P042`, `P044`,
`P050`, `P051`) into `ProtocolProstPrimitives` (`protocolProstPrimitives_ok`) for wire and
session storage codec proofs in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCarvedCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx protocolCodecsCtx_to_coreNoTryFrom
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (
  DecodeVarintSlowOk decodeVarintSlowOk_of_spqr
  prost_int32_merge_atom_ok prost_uint64_merge_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProst8 (prost_skip_field_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst12 (prost_bytes_merge_vec_atom_ok)

/-- Turnkey discharge of `ProtocolProstPrimitives` from `ProtocolCodecsCoreNoTryFromCtx`,
`ProtocolAllocDropCtx`, `RuntimeLoadedCtx`, `ProtocolExtWire`, and `DecodeVarintSlowOk`. -/
theorem protocolProstPrimitives_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    ProtocolProstPrimitives onExit pl ctx m where
  decode_varint_slice_ok sretPtr dataPtr dq bs pa sa :=
    decode_varint_slice_atom_ok m sretPtr dataPtr dq bs pa sa hpl hcodecs hwire
  int32_merge_ok wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa :=
    prost_int32_merge_atom_ok m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa
      hpl hcodecs hwire hslow
  uint64_merge_ok wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa :=
    prost_uint64_merge_atom_ok m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa
      hpl hcodecs hwire hslow
  bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa :=
    prost_bytes_merge_vec_atom_ok m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa
      hpl hcodecs halloc hrt hm hwire hslow
  skip_field_ok wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa :=
    prost_skip_field_atom_ok m wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa
      hpl hcodecs hwire hslow
  encode_varint_cap_ok val vecPtr bufPtr cap bs :=
    prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap bs hcodecs

/-- Convenience corollary discharging `ProtocolProstPrimitives` directly from `ProtocolCarvedCtx`
and `ProtocolExtSpqr`. -/
theorem protocolProstPrimitives_of_carved {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolPlacementCore pl) (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    ProtocolProstPrimitives onExit pl ctx m :=
  protocolProstPrimitives_ok m hpl
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toCodecs) protocolCodecsCtx_to_coreNoTryFrom)
    (Entails.trans hcarved (by unfold ProtocolCarvedCtx; sep_cancel))
    hrt hm hwire (decodeVarintSlowOk_of_spqr hspqr)

end LibsignalBinary.Proofs.Protocol.CodecsProst
