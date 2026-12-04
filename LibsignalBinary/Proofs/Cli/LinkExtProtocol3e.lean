/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.CodecsPksm3
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f4
import LibsignalBinary.Proofs.Protocol.PoolAlloc4g
import LibsignalBinary.Proofs.Protocol.PoolAlloc4h1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.SessionRecord6a
import LibsignalBinary.Proofs.Protocol.Top
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3a

/-!
# Direct `.gib2` Pooled Codecs, `Parse`, `Stores`, & `Iface` Wiring (`Cli.LinkExtProtocol3e`)

Constructs `ProtocolPoolExtDeps`, `ProtocolPoolAllocContracts`, and `ProtocolProstPrimitives`
directly from `LibsignalCliStaticLoaded` with **zero** `Spqr` subsystem hypotheses, then proves all
`Parse`, `Stores`, pooled wire-decode, and allocator-polymorphic `Iface` contracts (`0` `sorry`),
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3e

open Arm64 (FsEntry FsPath)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp
  pure_elim pure_intro pure_sepConj_intro_left
  sepConj_elim_left sepConj_mono_left sepExists_intro
)
open Carbon.ObjLink (LinkPlacement)
open Carbon.Process (execveAuxvPtr)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_cliAll libsignalCliStaticLoaded_to_protocolExtRo
  libsignalCliStaticLoaded_to_protocolFull libsignalCliStaticLoaded_to_spqrFull
  libsignalCliStaticLoaded_to_wire
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentAuxvEntries transparentRandomAddr)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_codecs
  protocolFullLoadedCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  public_key_deserialize_sym_ok public_key_eq_sym_ok public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (identity_key_decode_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.BundleSpec (ProtocolPoolAllocContracts ProtocolPoolExtDeps)
open LibsignalBinary.Proofs.Protocol.Top (protocol_pool_satisfies)
open LibsignalBinary.Proofs.Cli.Io (read_file_existing_sym_ok read_file_missing_sym_ok)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParseExtDeps kemPublicKeyLengthSpec kemPublicKeyLengthSym
  serviceIdParseSpec serviceIdParseSym
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresExtDeps identityKeyDecodeSpec identityKeyDecodeSym
  identityKeyPairTryFromSpec identityKeyPairTryFromSym
  preKeyRecordDeserializeSpec preKeyRecordDeserializeSym
  publicKeyEqSpec publicKeyEqSym publicKeySerializeSpec publicKeySerializeSym
  sessionRecordDeserializeSpec sessionRecordDeserializeSym
  sessionRecordSerializeSpec sessionRecordSerializeSym
)
open LibsignalBinary.Proofs.Cli.Stores1 (abiCallOk_of_pre_false)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (hrm_to_io)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  growOneProtoMessageKeySym pksmTryFromSym publicKeyDeserializeSym signalMessageTryFromSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  pksmTryFromSpec publicKeyDeserializeSpec signalMessageTryFromSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  grow_one_mk_iface_of_protocol rawVecGrowOneExactSpec
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement cliInputs0 cliMuslAllocDepsGib2
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink (rdlReallocShrinkOk_cliMkMallocngGib2Raw)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memset_uninit_ok staticLoaded_to_memmove_memcpy staticLoaded_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  cliExtMal_gib2_holds cliExtMal_holds
  mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_static
  protocolExtWire_of_loaded spqrFullLoadedCtx_to_varintSlow
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3a (
  cliProtocolExtCrypto_raw_holds cliProtocolExtSupplement_holds
)

/-! ## 1. Direct `ProtocolPoolExtDeps`, `ProtocolPoolAllocContracts`, & `ProtocolProstPrimitives` -/

/-- Assembles `ProtocolPoolExtDeps` on `CliMainStartupCtx` with zero `Spqr` hypotheses. -/
theorem cliProtocolPoolExtDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolPoolExtDeps onExit pl mainCtx hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno)
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes 0#8 γ
      (cliShaHwStorageInv pl) realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hrt_ctx := staticLoaded_to_runtime hstatic
  have hm_raw : mainCtx ⊢ (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Ctx := mainCtx_to_mCtx
  have hw_ctx := libsignalCliStaticLoaded_to_wire hstatic
  have hpwire_raw := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx
    (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ) hm_raw (show 64 ≤ 4960 by decide)
  have hrealloc_raw :=
    rdlReallocShrinkOk_cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ hrt_ctx hm_raw
  dsimp only [cliMkMallocngGib2Raw] at hm_raw hpwire_raw hrealloc_raw
  exact
    { runtimeCtx := hrt_ctx
      mallocCtx := hm_raw
      maxLogOff := mainCtx_to_maxLogOff
      wireMod := hwire
      wireCtx := hw_ctx
      wire := hpwire_raw
      varintSlowCode := spqrFullLoadedCtx_to_varintSlow (libsignalCliStaticLoaded_to_spqrFull hstatic)
      realloc_shrink_ok := hrealloc_raw
      crypto := cliProtocolExtCrypto_raw_holds hpl hload
      supp := cliProtocolExtSupplement_holds hpl hwire hload
      memset_ok := cli_memset_uninit_ok hpl.full hstatic
      memmoveCode := (staticLoaded_to_memmove_memcpy hstatic).trans (sepConj_elim_left _ _)
      ndef_memcpy := hpl.full.ndef_memcpy }

/-- Direct `.gib2` pooled `ProtocolPoolAllocContracts` with zero `Spqr` hypotheses. -/
theorem cliProtocolPoolGib2_direct_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolPoolAllocContracts onExit pl mainCtx hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno)
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes 0#8 γ (cliShaHwStorageInv pl) realCrypto.F := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact protocol_pool_satisfies hpl.full.protocolFull
    (libsignalCliStaticLoaded_to_protocolFull hstatic)
    (libsignalCliStaticLoaded_to_protocolExtRo hstatic)
    (cliProtocolPoolExtDeps_holds hpl hrt hwire hload)

/-- Direct `ProtocolProstPrimitives` on `CliMainStartupCtx` with zero `Spqr` hypotheses. -/
theorem cliProtocolProstPrimitives_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolProstPrimitives onExit pl mainCtx m := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hrt_ctx := staticLoaded_to_runtime hstatic
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hpwire := protocolExtWire_of_loaded hrt hrt_ctx hwire
    (libsignalCliStaticLoaded_to_wire hstatic) m hm_ctx (show 64 ≤ 4960 by decide)
  exact protocolProstPrimitives_ok m hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_codecs hpfull) (protocolFullLoadedCtx_to_allocDrop hpfull)
    hrt_ctx hm_ctx hpwire
    (decodeVarintSlowOk_of_atom hpwire
      (spqrFullLoadedCtx_to_varintSlow (libsignalCliStaticLoaded_to_spqrFull hstatic))
      hpl.full.protocolFull.sym_spqr_varint_slow hpl.full.protocolFull.ven_spqr_varint_slow)

/-! ## 2. Standalone `Parse`, `Stores`, Pooled Wire-Decode, & `Iface` Contracts -/

theorem cli_kem_pub_key_len_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) mainCtx kemPublicKeyLengthSpec :=
  (cliExtMal_gib2_holds hpl hrt hwire (mainCtx_to_static hload) mainCtx_to_mCtx).1

theorem cli_service_id_parse_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr serviceIdParseSym) mainCtx
      (serviceIdParseSpec sretPtr strPtr dqStr str) :=
  (cliExtMal_gib2_holds hpl hrt hwire (mainCtx_to_static hload) mainCtx_to_mCtx).2.1
    sretPtr strPtr dqStr str

theorem cli_protocolExtWire_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolExtWire onExit pl mainCtx m :=
  (cliExtMal_gib2_holds hpl hrt hwire (mainCtx_to_static hload) mainCtx_to_mCtx).2.2.1

theorem cli_decode_varint_slow_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (outerPtr sliceCellPtr dataPtr : BitVec 64) (dqOuter dqData : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) mainCtx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))) :=
  (cliExtMal_gib2_holds hpl hrt hwire (mainCtx_to_static hload) mainCtx_to_mCtx).2.2.2
    outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail

theorem cli_decode_varint_slow_iface_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ∀ (m' : MallocngIface onExit pl),
      (mainCtx ⊢ m'.Ctx) → 64 ≤ m'.reallocStackNeed →
      ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
        AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) mainCtx
          (decodeVarintSlowCallSpec (96 + m'.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
            (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m'.Heap physAvail slotsAvail)
            (fun kindBs boxPtr =>
              ProstDecodeErrorInnerOwn m'.Block boxPtr kindBs 0 [] ∗
              m'.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))) := by
  intro onExit m mainCtx m' hm' h64
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact (cliExtMal_holds hpl.full hrt hwire m' hstatic hm' h64).2.2.2

theorem cli_grow_one_mk_iface_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ∀ (m' : MallocngIface onExit pl),
      (mainCtx ⊢ m'.Ctx) →
      ∀ hdrPtr oldBuf cap used pa sa,
        AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) mainCtx
          (rawVecGrowOneExactSpec 104 m'.Heap m'.Block hdrPtr oldBuf cap used pa sa
            (112 + Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed))) := by
  intro onExit m mainCtx m' hm' hdrPtr oldBuf cap used pa sa
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact grow_one_mk_iface_of_protocol hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_allocDrop (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) m' hm' hdrPtr oldBuf cap used pa sa

theorem cli_public_key_eq_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr publicKeyEqSym) mainCtx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (cliProtocolExtSupplement_holds hpl hwire hload).subtle_black_box_dalek_ok

theorem cli_public_key_deserialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) mainCtx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact public_key_deserialize_sym_ok sretPtr slicePtr dq bs hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    mainCtx_to_maxLogOff hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

theorem cli_public_key_serialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) mainCtx
      (publicKeySerializeSpec m pkPtr dq pk pa sa) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact public_key_serialize_sym_ok m pkPtr dq pk pa sa hpl.full.protocolFull.core hrt
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_identity_key_decode_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) mainCtx
      (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact identity_key_decode_sym_ok m.Block sretPtr slicePtr dq bs hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hstatic))
    mainCtx_to_maxLogOff hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd

theorem cli_identity_key_pair_try_from_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) mainCtx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots) := by
  intro onExit m mainCtx
  have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
  refine abiCallOk_conseq
    (pool.identity_key_pair_try_from_pool_32k_ok sretPtr slicePtr dq bs pa sa
      cliKeyCodecPhys cliKeyCodecSlots (Nat.le_refl _) (Nat.le_refl _))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ (pa - cliKeyCodecPhys))
  refine Entails.trans ?_ (sepExists_intro _ (sa - cliKeyCodecSlots))
  exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.refl _)

theorem cli_pre_key_record_deserialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) mainCtx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa cliKeyCodecPhys cliKeyCodecSlots) := by
  intro onExit m mainCtx
  have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
  refine abiCallOk_conseq
    (pool.pre_key_record_deserialize_pool_32k_ok sretPtr slicePtr dq bs pa sa
      cliKeyCodecPhys cliKeyCodecSlots (Nat.le_refl _) (Nat.le_refl _))
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ (pa - cliKeyCodecPhys))
  refine Entails.trans ?_ (sepExists_intro _ (sa - cliKeyCodecSlots))
  exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.refl _)

theorem cli_session_record_deserialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) mainCtx
      (sessionRecordDeserializeSpec m cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessDeserBounded
        sretPtr slicePtr dq bs pa sa cliSessCodecPhys cliSessCodecSlots) := by
  intro onExit m mainCtx
  by_cases hbnd : PoolDeserializeBounded bs
  · have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
      (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
    refine abiCallOk_conseq
      (pool.session_record_deserialize_pool_ok sretPtr slicePtr dq bs pa sa
        cliSessCodecPhys cliSessCodecSlots hbnd (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, _, h7, h8⟩ =>
      pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans
        (pure_elim fun ⟨_, _, _, _, _, _, hb, _, _⟩ => pure_intro (hbnd hb))

theorem cli_session_record_serialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) mainCtx
      (sessionRecordSerializeSpec m cliStoresSpqrOps.sessEnc cliStoresSpqrOps.sessSerBounded
        sretPtr recPtr dq prev curr pa sa cliSessCodecPhys cliSessCodecSlots) := by
  intro onExit m mainCtx
  by_cases hbnd : PoolSerializeBounded prev curr
  · have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
      (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
    refine abiCallOk_conseq
      (pool.session_record_serialize_pool_ok sretPtr recPtr dq prev curr pa sa
        cliSessCodecPhys cliSessCodecSlots hbnd (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, _, h4, h5⟩ =>
      pure_intro ⟨h1, h2, h3, h4, h5⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, hb, _, _⟩ => pure_intro (hbnd hb))

theorem cli_signal_msg_try_from_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) mainCtx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
  exact pool.signal_message_try_from_full_cap_pool_ok sretPtr slicePtr dq bs pa sa
    cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
    (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.PoolAlloc4h1.SM_POOL_PHYS,
      LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_PHYS]; decide)
    (by dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.PoolAlloc4h1.SM_POOL_SLOTS,
      LibsignalBinary.Proofs.Protocol.PoolAlloc4a.TRY_FROM_POOL_SLOTS]; decide)
    (by
      have hm1 : (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2 hpl.full.mallocng
        (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ).mallocStackNeed = 4880 := rfl
      have hm2 : (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2 hpl.full.mallocng
        (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ).reallocStackNeed = 4960 := rfl
      have hm3 : (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2 hpl.full.mallocng
        (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ).freeStackNeed = 1680 := rfl
      dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smTryFromStackNeed,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smSubStackNeed]
      rw [hm1, hm2, hm3]; decide)

theorem cli_pksm_try_from_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) mainCtx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have pool := cliProtocolPoolGib2_direct_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hrt hwire hload
  exact pool.pksm_try_from_cap_pool_ok sretPtr slicePtr dq bs pa sa
    cliProtocolOps.tryFromPhys cliProtocolOps.tryFromSlots cliProtocolOps.callStack
    (Nat.le_refl 67108864)
    (Nat.le_refl 8192)
    (by
      have hm1 : (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2 hpl.full.mallocng
        (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ).mallocStackNeed = 4880 := rfl
      have hm2 : (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2 hpl.full.mallocng
        (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ).reallocStackNeed = 4960 := rfl
      have hm3 : (VerifiedLibraries.Mallocng.mkMallocngIfaceGib2 hpl.full.mallocng
        (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno) (execveAuxvPtr sp0 (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ).freeStackNeed = 1680 := rfl
      dsimp only [cliProtocolOps, LibsignalBinary.Proofs.Protocol.CodecsPksm3.pksmTryFromWiredStackNeed,
        LibsignalBinary.Proofs.Protocol.CodecsPksm2a.pksmTryFromStackNeed,
        LibsignalBinary.Proofs.Protocol.CodecsPksm2a.pksmSubStackNeed,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smTryFromStackNeed,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smSubStackNeed]
      rw [hm1, hm2, hm3]; decide)

/-- Unconditional `CliParseExtDeps` on `CliMainStartupCtx` (`0` seam hypotheses). -/
theorem cliParseExtDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    CliParseExtDeps onExit pl mainCtx m := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hio_ctx := hrm_to_io (libsignalCliStaticLoaded_to_cliAll hstatic)
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  exact
    { runtime := hrt
      runtimeCtx := staticLoaded_to_runtime hstatic
      mallocCtx := hm_ctx
      wire := cli_protocolExtWire_holds hpl hrt hwire hload
      decode_varint_slow_ok := cli_decode_varint_slow_ok hpl hrt hwire hload
      kem_pub_key_len_ok := cli_kem_pub_key_len_ok hpl hrt hwire hload
      service_id_parse_ok := cli_service_id_parse_ok hpl hrt hwire hload
      read_file_missing_ok := fun sretPtr pathPtr dqFs dqPath entries pathBytes =>
        read_file_missing_sym_ok sretPtr pathPtr dqFs dqPath entries pathBytes hpl.cliAll.io hio_ctx
      read_file_existing_ok := fun sretPtr pathPtr dqFs dqPath entries pathBytes content pa sa =>
        read_file_existing_sym_ok m sretPtr pathPtr dqFs dqPath entries pathBytes content pa sa
          hpl.cliAll.io hio_ctx hm_ctx }

/-- Unconditional `CliStoresExtDeps` on `CliMainStartupCtx` (`0` `sorry`, `0` seam hypotheses). -/
theorem cliStoresCodecs_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    CliStoresExtDeps onExit pl mainCtx m
      cliStoresSpqrOps.sessDec cliStoresSpqrOps.sessEnc
      cliStoresSpqrOps.sessDeserBounded cliStoresSpqrOps.sessSerBounded
      cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hio_ctx := hrm_to_io (libsignalCliStaticLoaded_to_cliAll hstatic)
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  exact
    { runtime := hrt
      runtimeCtx := staticLoaded_to_runtime hstatic
      mallocCtx := hm_ctx
      read_file_missing_ok := fun sretPtr pathPtr dqFs dqPath entries pathBytes =>
        read_file_missing_sym_ok sretPtr pathPtr dqFs dqPath entries pathBytes hpl.cliAll.io hio_ctx
      read_file_existing_ok := fun sretPtr pathPtr dqFs dqPath entries pathBytes content pa sa =>
        read_file_existing_sym_ok m sretPtr pathPtr dqFs dqPath entries pathBytes content pa sa
          hpl.cliAll.io hio_ctx hm_ctx
      identity_key_decode_ok := cli_identity_key_decode_ok hpl hload
      public_key_eq_ok := cli_public_key_eq_ok hpl hwire hload
      public_key_serialize_ok := cli_public_key_serialize_ok hpl hrt hload
      identity_key_pair_try_from_ok := cli_identity_key_pair_try_from_ok hpl hrt hwire hload
      session_record_deserialize_ok := cli_session_record_deserialize_ok hpl hrt hwire hload
      session_record_serialize_ok := cli_session_record_serialize_ok hpl hrt hwire hload
      pre_key_record_deserialize_ok := cli_pre_key_record_deserialize_ok hpl hrt hwire hload }

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3e
