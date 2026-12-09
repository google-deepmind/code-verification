/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmtPath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.ParseFmtAddrText
import LibsignalBinary.Proofs.Cli.ParseProstDecode

/-!
# `libsignal_cli` Parsing, Formatting, & Prost Decoding Subsystem (`Cli.Parse`)

Top-level assembly module for `LibsignalBinary`
exporting `0-sorry`
`AbiCallOk` contracts for:
- `stores::{decimal, path, address_text, decode_kyber_pre_key}`,
- `<SignedPreKeyRecordStructure as prost::Message>::decode`,
- `libsignal_cli::address` and `<kem::Key<Public>>::{deserialize, serialize}`,
- `RawVecInner::{finish_grow, do_reserve_and_handle, try_allocate_in}`,
  `RawVec<(String, Vec<u8>)>::grow_one`, `<str as ToOwned>::to_owned`, and
  `<[&[u8]] as Concat<u8>>::concat` (2-slice and 3-slice).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Parse

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (
  finishGrowFreshSpec finishGrowReallocSpec doReserveFreshSpec doReserveGrowSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliFinishGrowAtom cliDoReserveAtom growOneDirEntryAtom cliTryAllocateInAtom strToOwnedAtom
  rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec cliTryAllocateInFreshSpec strToOwnedSpec
  cli_finish_grow_fresh_atom_ok cli_finish_grow_realloc_atom_ok
  cli_do_reserve_fresh_atom_ok cli_do_reserve_grow_atom_ok
  grow_one_dir_entry_fresh_atom_ok grow_one_dir_entry_grow_atom_ok
  cli_try_allocate_in_fresh_atom_ok str_to_owned_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliSliceConcat2Spec cli_slice_concat2_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseConcat (
  cliSliceConcat3Spec cli_slice_concat3_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decimalAtom stores_decimal_atom_ok stores_decimal_stores_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (
  cliKemPubDeserializeAtom cliKemPubSerializeAtom handshakeKemPubSerializeAtom
  kemPublicKeyDeserializeSpec kemPublicKeySerializeSpec
  kem_public_key_deserialize_atom_ok
  kem_public_key_serialize_cli_atom_ok kem_public_key_serialize_handshake_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt (
  addressAtom cliAddressSpec cli_address_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  pathAtom storesPathSpec stores_path_atom_ok stores_path_stores_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtAddrText (
  addressTextAtom stores_address_text_atom_ok stores_address_text_stores_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom cliDecodeKyberPreKeyAtom
  signedPreKeyDecodeSpec decodeKyberPreKeyFullSpec
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode (
  signed_pre_key_decode_atom_ok
  decode_kyber_pre_key_full_atom_ok decode_kyber_pre_key_nonempty_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  decimalSpec addressTextSpec decodeKyberPreKeySpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx
)

/-! ## 1. `stores::{decimal, path, address_text}` (`CliParse*` & `CliStores*` Contexts) -/

theorem decimal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  stores_decimal_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

theorem decimal_stores_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  stores_decimal_stores_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

theorem path_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) :=
  stores_path_atom_ok m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
    hpl hctx hrt hm

theorem path_stores_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) :=
  stores_path_stores_atom_ok m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
    physAvail slotsAvail hpl hctx hrt hm

theorem address_text_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) :=
  stores_address_text_atom_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
    hpl hctx hrt hm

theorem address_text_stores_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) :=
  stores_address_text_stores_atom_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
    hpl hctx hrt hm

/-! ## 2. `SignedPreKeyRecordStructure::decode` & `stores::decode_kyber_pre_key` -/

theorem signed_pre_key_decode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx
      (signedPreKeyDecodeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  signed_pre_key_decode_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

theorem decode_kyber_pre_key_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  decode_kyber_pre_key_full_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    hpl hctx hext

theorem decode_kyber_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hne : bs ≠ [])
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  decode_kyber_pre_key_nonempty_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    hne hpl hctx hext

/-! ## 3. `libsignal_cli::address` & `<kem::Key<Public>>` Serde -/

theorem cli_address_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dqStr bs physAvail slotsAvail) :=
  cli_address_atom_ok m sretPtr strPtr dqStr bs physAvail slotsAvail hpl hctx hext

theorem kem_public_key_deserialize_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  kem_public_key_deserialize_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    hpl hctx hext

theorem kem_public_key_serialize_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_cli_atom_ok m rawPtr dq rawBs physAvail slotsAvail hpl hctx hrt hm

theorem kem_public_key_serialize_handshake_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_handshake_atom_ok m rawPtr dq rawBs physAvail slotsAvail hpl hctx hrt hm

/-! ## 4. `RawVecInner`, `grow_one`, `ToOwned`, & `slice::Concat` Helpers (`MainExecParse*`) -/

theorem cli_finish_grow_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  cli_finish_grow_fresh_atom_ok m outPtr physAvail slotsAvail hpl hctx hrt hm

theorem cli_finish_grow_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  cli_finish_grow_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail hpl hctx hrt hm

theorem cli_do_reserve_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_do_reserve_fresh_atom_ok m selfPtr oldPtr elemAlign elemSize physAvail slotsAvail
    hpl hctx hrt hm

theorem cli_do_reserve_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  cli_do_reserve_grow_atom_ok m selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail
    hpl hctx hrt hm

theorem grow_one_dir_entry_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail
        m.mallocStackNeed) :=
  grow_one_dir_entry_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm

theorem grow_one_dir_entry_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  grow_one_dir_entry_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm

theorem cli_try_allocate_in_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliTryAllocateInAtom.id) ctx
      (cliTryAllocateInFreshSpec m.Heap m.Block sretPtr cap elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_try_allocate_in_fresh_atom_ok m sretPtr cap elemAlign elemSize physAvail slotsAvail
    hpl hctx hrt hm

theorem str_to_owned_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dq bs physAvail slotsAvail
        m.mallocStackNeed) :=
  str_to_owned_atom_ok m sretPtr srcPtr dq bs physAvail slotsAvail hpl hctx hrt hm

theorem cli_slice_concat2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat2Spec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_slice_concat2_atom_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 physAvail slotsAvail
    hpl hctx hrt hm

theorem cli_slice_concat3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3Spec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_slice_concat3_atom_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
    physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Cli.Parse
