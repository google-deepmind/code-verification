/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDrops3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug16.StoreSession -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import

/-!
# `Synthetic/Bug16` `message_decrypt_prekey::{closure#0}` Sub-Atoms & Dependencies

Defines the sub-atom windows (`b16Win*Atom`), future layout (`Bug16MdpFutureInitOwn`),
sub-atom lifting helpers (`reaches_with_b16Sub`, `exit_b16_to`), and dependency record
(`Bug16MdpDeps`) for `Bug16`'s mutated `message_decrypt_prekey::{closure#0}` (`14460` B).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.Bug16.DecryptPrekey0

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded RODataAtomLoaded
  Reaches emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  loadSessionFutVtAtom storeSessionFutVtAtom isTrustedIdentityFutVtAtom
  getSignedPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  loadSessionPollAtom isTrustedIdentityPollAtom getSignedPreKeyPollAtom
  getKyberPreKeyPollAtom getIdentityKeyPairPollAtom getLocalRegistrationIdPollAtom
  cliDropGlueGetIdentityClosureAtom
  loadSessionSym storeSessionSym isTrustedIdentitySym getSignedPreKeySym
  getKyberPreKeySym getIdentityKeyPairSym getLocalRegistrationIdSym
  DynFutureVtableLoaded noopRetSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec loadSessionPollSpec isTrustedIdentitySpec isTrustedIdentityPollSpec
  getSignedPreKeySpec getSignedPreKeyPollSpec getKyberPreKeySpec getKyberPreKeyPollSpec
  getIdentityKeyPairSpec getIdentityKeyPairPollSpec
  getLocalRegistrationIdSpec getLocalRegistrationIdPollSpec storeSessionSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers shiftAtomAddr
  checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec tryDecryptFromRecordClosureSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ProtoChainCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs HasCtx StripMdpSub
)
open BugInjection.Proofs.Computational.Bug16.StoreSession (
  bug16StoreSessionPollAtom bug16StoreSessionPollSpec
)
open CryptoVerification.BugInjection.MutantAtoms (
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
  lanon_f338034f43cf1bed19add95adef97012_1AtomId
  lanon_f338034f43cf1bed19add95adef97012_17AtomId
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_89AtomId
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20AtomId
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30AtomId
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30Atom
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40AtomId
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
)

abbrev bug16MdpClosureAtom :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug16DecryptPrekeyAtom :=
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev b16Cst16Off20Atom :=
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20Atom
abbrev b16Cst16Off30Atom :=
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30Atom
abbrev b16Cst16Off40Atom :=
  libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40Atom
abbrev b16Lanon89Atom := lanon_f338034f43cf1bed19add95adef97012_89Atom
abbrev b16Lanon20Atom := lanon_f338034f43cf1bed19add95adef97012_20Atom

abbrev b16DropPpiAtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
abbrev b16DropSpeAtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
abbrev b16DropSsAtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
abbrev b16TryDecClosureAtomId :=
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
abbrev b16ChainCloneAtomId :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

/-! ## 1. Future Layout, Validity, & Sub-Atom Lifting Helpers -/

/-- Pointer validity for `Bug16`'s `0x7e8`-byte `message_decrypt_prekey` future. -/
@[expose] def Bug16MdpArgsValid (a : MdpFrontArgs) : Prop :=
  a.pollSretPtr ≠ 0#64 ∧ a.pollSretPtr.toNat % 8 = 0 ∧ a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
  a.futPtr ≠ 0#64 ∧ a.futPtr.toNat % 16 = 0 ∧ a.futPtr.toNat + 0x7e8 ≤ 2 ^ 64 ∧
  a.cxPtr ≠ 0#64 ∧ a.cxPtr.toNat % 8 = 0 ∧ a.cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
  a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧ a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
  a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
  a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
  a.sessionStorePtr ≠ 0#64 ∧ a.sessionStorePtr.toNat % 8 = 0 ∧
  a.identityStorePtr ≠ 0#64 ∧ a.identityStorePtr.toNat % 8 = 0 ∧
  a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  a.preKeyStorePtr ≠ 0#64 ∧ a.preKeyStorePtr.toNat % 8 = 0 ∧
  a.signedPreKeyStorePtr ≠ 0#64 ∧ a.signedPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr ≠ 0#64 ∧ a.kyberPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 ∧ a.csprngPtr ≠ 0#64

/-- Initial `0x7e8`-byte state-`0` stack layout of `Bug16`'s `message_decrypt_prekey::{closure#0}`
(state byte at `+0x2d0`). -/
@[expose] def Bug16MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr : BitVec 64) :
    SepProp :=
  ptsToU64 futPtr .full ctPtr ∗ ptsToU64 (futPtr + 0x08#64) .full remotePtr ∗
  ptsToU64 (futPtr + 0x10#64) .full localPtr ∗ ptsToU64 (futPtr + 0x18#64) .full sessPtr ∗
  ptsToU64 (futPtr + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x28#64) .full idPtr ∗
  ptsToU64 (futPtr + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x38#64) .full opkPtr ∗
  ptsToU64 (futPtr + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x48#64) .full spkPtr ∗
  ptsToU64 (futPtr + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x58#64) .full kpkPtr ∗
  ptsToU64 (futPtr + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (futPtr + 0x68#64) .full csprngPtr ∗
  ptsToUninit (futPtr + 0x70#64) 0x260 ∗
  ptsToU8 (futPtr + 0x2d0#64) .full 0#8 ∗
  ptsToUninit (futPtr + 0x2d1#64) 0x517

/-- `process_prekey_impl` closure environment slots in `Bug16`'s future (`+0x2d8..+0x498`). -/
@[expose] def Bug16PpiEnv (pl : LinkPlacement) (a : MdpFrontArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2d8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x340#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x348#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x398#64) .full (a.ctPtr + 200#64) ∗
  ptsToU8 (a.futPtr + 0x3a0#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x3a1#64) 7 ∗
  ptsToU64 (a.futPtr + 0x408#64) .full a.kyberPreKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x410#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x418#64) .full a.preKeyStorePtr ∗
  ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (a.futPtr + 0x428#64) .full a.identityStorePtr ∗
  ptsToU64 (a.futPtr + 0x430#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToUninit (a.futPtr + 0x438#64) 0x40 ∗
  ptsToU64 (a.futPtr + 0x478#64) .full a.ctPtr ∗
  ptsToU64 (a.futPtr + 0x480#64) .full a.remoteAddrPtr ∗
  ptsToU64 (a.futPtr + 0x488#64) .full a.localAddrPtr ∗
  ptsToU64 (a.futPtr + 0x490#64) .full (a.futPtr + 0xe0#64)

theorem liftB16SymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftB16AtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl bug16MdpClosureAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_b16Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded bug16MdpClosureAtom pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hok : checkSubCodeAtom bug16MdpClosureAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl bug16MdpClosureAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr bug16MdpClosureAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hvenSub : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := bug16MdpClosureAtom.id) (subId := subAtom.id)
      (startOff := startOff) hven
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hvenSub)

theorem exit_b16Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64}
    (targetOff : BitVec 64) (hpc : pcSub = pl.atomAddr bug16MdpClosureAtom.id + targetOff)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr bug16MdpClosureAtom.id + targetOff) (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

macro "exit_b16_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_b16Sub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))

/-! ## 2. Self-Contained Dependency Bundle for `Bug16`'s `message_decrypt_prekey` -/

/-- Heap budget for cloning one `ProtoChainData` via `SmallClonePool` entry/exit. -/
@[expose] def bug16ChainClonePhys (ch : ProtoChainData) : Nat :=
  SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys ch

/-- Slot budget for cloning one `ProtoChainData` via `SmallClonePool` entry/exit. -/
@[expose] def bug16ChainCloneSlots (ch : ProtoChainData) : Nat :=
  SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots ch

/-- `AbiSpec` for `b16ChainCloneAtom` backed by `SmallClonePool` entry/exit on `m.Heap`. -/
@[expose] def bug16ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧ bug16ChainClonePhys ch ≤ physAvail ∧
      bug16ChainCloneSlots ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - bug16ChainClonePhys ch) (slotsAvail - bug16ChainCloneSlots ch)

#derive_abi_frames bug16ChainCloneSpec

/-- Exact callee, vtable, and `.rodata` dependencies required along `Bug16`'s single witness path
through `message_decrypt_prekey::{closure#0}` and `decrypt_prekey` (zero dependency on
`CliHrmLoadedCtx` or `CliStoresLoadedCtx`). -/
structure Bug16MdpDeps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  mdp_code : ctx ⊢ CodeAtomLoaded bug16MdpClosureAtom pl
  dec_code : ctx ⊢ CodeAtomLoaded bug16DecryptPrekeyAtom pl
  max_log_off : ctx ⊢ MaxLogOffCtx pl
  -- ROData atoms used on the witness path
  cst16_20_ro : ctx ⊢ RODataAtomLoaded b16Cst16Off20Atom pl
  cst16_30_ro : ctx ⊢ RODataAtomLoaded b16Cst16Off30Atom pl
  lanon_89_ro : ctx ⊢ RODataAtomLoaded b16Lanon89Atom pl
  cst16_40_ro : ctx ⊢ RODataAtomLoaded b16Cst16Off40Atom pl
  lanon_20_ro : ctx ⊢ RODataAtomLoaded b16Lanon20Atom pl
  -- Trait vtable slots (7 slots used on our path)
  vt_sess_load : ctx ⊢
    ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym)
  vt_sess_store : ctx ⊢
    ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym)
  vt_id_kp : ctx ⊢
    ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym)
  vt_id_reg : ctx ⊢
    ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym)
  vt_id_trusted : ctx ⊢
    ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym)
  vt_spk_get : ctx ⊢
    ptsToU64 (pl.atomAddr signedPreKeyStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getSignedPreKeySym)
  vt_kpk_get : ctx ⊢
    ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getKyberPreKeySym)
  -- Boxed future vtables (7 futures used on our path)
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  vt_is_trusted_id : ctx ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32
  vt_get_spk : ctx ⊢ DynFutureVtableLoaded pl getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom 16
  vt_get_kpk : ctx ⊢ DynFutureVtableLoaded pl getKyberPreKeyFutVtAtom getKyberPreKeyPollAtom 16
  vt_get_id_kp : ctx ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16
  vt_get_local_reg : ctx ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16
  vt_store_session : ctx ⊢ DynFutureVtableLoaded pl storeSessionFutVtAtom bug16StoreSessionPollAtom 32
  -- Store methods & polls
  noop_drop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  is_trusted_id_ok : ∀ s a k d pa sa,
    AbiCallOk onExit (pl.symAddr isTrustedIdentitySym) ctx (isTrustedIdentitySpec m s a k d pa sa)
  poll_is_trusted_id_ok : ∀ sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  get_spk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getSignedPreKeySym) ctx (getSignedPreKeySpec m s id pa sa)
  poll_get_spk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.spkPollPhys sops.spkPollSlots sops.pollStack)
  get_kpk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getKyberPreKeySym) ctx (getKyberPreKeySpec m s id pa sa)
  poll_get_kpk_ok : ∀ sr fp sp id d1 d2 d3 e c1 c2 pa sa,
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2
        pa sa sops.kpkPollPhys sops.kpkPollSlots sops.pollStack)
  get_id_kp_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getIdentityKeyPairSym) ctx (getIdentityKeyPairSpec m s pa sa)
  poll_get_id_kp_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  get_local_reg_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getLocalRegistrationIdSym) ctx (getLocalRegistrationIdSpec m s pa sa)
  poll_get_local_reg_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  store_session_ok : ∀ s a r pa sa,
    AbiCallOk onExit (pl.symAddr storeSessionSym) ctx (storeSessionSpec m s a r pa sa)
  bug16_poll_store_session_ok : ∀ sr fp sp pp ap rp dqD dqA dqR e dBs nm dv pr cu ser pa sa,
    AbiCallOk onExit (pl.atomAddr bug16StoreSessionPollAtom.id) ctx
      (bug16StoreSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp pp ap rp
        dqD dqA dqR e dBs nm dv pr cu ser pa sa sops.sessPollPhys sops.sessPollSlots)
  -- Runtime & local handshake helpers
  memcpy_uninit_ok : ∀ dq bs,
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec
  alloc_ok : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
  dealloc_ok : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
  drop_ppi_noop_ok : ∀ selfPtr dq st,
    AbiCallOk onExit (pl.atomAddr b16DropPpiAtomId) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st)
  try_dec_closure_ok :
    AbiCallOk onExit (pl.atomAddr b16TryDecClosureAtomId) ctx tryDecryptFromRecordClosureSpec
  chain_clone_ok : ∀ sr src dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr b16ChainCloneAtomId) ctx
      (bug16ChainCloneSpec m.Heap m.Block m.Block sr src dq ch pa sa m.mallocStackNeed)
  drop_ss_ok : ∀ p sd pa sa,
    AbiCallOk onExit (pl.atomAddr b16DropSsAtomId) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block p sd pa sa m.freeStackNeed)
  drop_spe_ok : ∀ p pa sa,
    AbiCallOk onExit (pl.atomAddr b16DropSpeAtomId) ctx
      (dropGlueSpeAnySpec m.Heap m.Block p pa sa m.freeStackNeed)
  -- Clean protocol contracts
  hp : CliExtProtocol onExit pl ctx m F K pops abortPre

/-! ## 3. Sub-Atom Windows of `bug16MdpClosureAtom` (`34` Straight-Line Windows) -/

@[expose] def b16Win0000Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x0 }, align := 4,
    bytes := [
      0x6db923e9#32, 0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32, 0xa90557f6#32,
      0xa9064ff4#32, 0x910043fd#32, 0xd13283ff#32, 0xf90003ff#32, 0xaa0203fb#32, 0xaa0103f3#32,
      0x394b4028#32, 0xaa0003f4#32, 0x910e83f9#32, 0x910843fc#32, 0x7100151f#32, 0x5400014c#32,
      0x71000d1f#32, 0x910b627a#32, 0x540004ec#32, 0x340009c8#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win0000Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0000Atom 0x0 = true := by decide

@[expose] def b16Win018cAtom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x18c }, align := 4,
    bytes := [
      0xad400660#32, 0x3dc01a63#32, 0xf9400661#32, 0xf9400e60#32, 0x3d803663#32, 0xad038660#32,
      0xad410a60#32, 0xad048a60#32, 0xad420a61#32, 0x9e660008#32, 0xad058a61#32, 0xf9400d08#32,
      0xd63f0100#32, 0xf9016e60#32, 0xf9017261#32, 0xf9400c29#32, 0x911043e8#32, 0xaa1b03e1#32,
      0x911043f5#32, 0xd63f0120#32, 0xf9420bf8#32, 0xb1000f1f#32, 0x540000a1#32, 0x92800048#32,
      0xf9000288#32, 0x52800068#32, 0x14000d27#32, 0x3cc84320#32, 0x3cc94321#32, 0x910363e0#32,
      0xb94447e8#32, 0xb94423f6#32, 0x9100e2a1#32, 0xf9420ff7#32, 0x52802702#32, 0xad000780#32,
      0xb90233e8#32, 0x94000000#32, 0xf9417279#32, 0xf9416e75#32, 0xf9400328#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf9400721#32, 0xb4000081#32, 0xf9400b22#32, 0xaa1503e0#32,
      0x94000000#32, 0xb1000b1f#32, 0x54001381#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xc0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win018cAtom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win018cAtom 0x18c = true := by decide

@[expose] def b16Win04c4Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x4c4 }, align := 4,
    bytes := [
      0xb100071f#32, 0x91038275#32, 0x54000580#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win04c4Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win04c4Atom 0x4c4 = true := by decide

@[expose] def b16Win057cAtom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x57c }, align := 4,
    bytes := [
      0x90000008#32, 0xaa1f03f8#32, 0x52800117#32, 0x3dc00100#32, 0x3d803e60#32, 0x3dc01e60#32,
      0x3cca8261#32, 0xf9404268#32, 0x3ccb8262#32, 0xa90e5e78#32, 0x3d800340#32, 0x3cc98260#32,
      0xf9017668#32, 0xad010740#32, 0x3ccc8260#32, 0xf9017a75#32, 0xad020342#32, 0x910e827a#32,
      0x390e827f#32, 0xad570660#32, 0x52800023#32, 0xf9416e68#32, 0xf9419a69#32, 0xf9417e60#32,
      0xad1a0660#32, 0xad580662#32, 0xf9019e68#32, 0x91032102#32, 0x9e660001#32, 0xf901ca69#32,
      0xad1b0662#32, 0x3dc0ca61#32, 0x9e660048#32, 0xf901ce62#32, 0x3d80e261#32, 0xf9401908#32,
      0xd63f0100#32, 0xf901d660#32, 0xf901da61#32, 0xf9400c29#32, 0x911043e8#32, 0xaa1b03e1#32,
      0xf9005bfb#32, 0xd63f0120#32, 0xf9420bf8#32, 0xb1000f1f#32, 0x54000061#32, 0x52800068#32,
      0x140003fd#32, 0x910e83e8#32, 0xf941da7c#32, 0xa909d3fa#32, 0x7847d119#32, 0xb8479117#32,
      0xb9442be8#32, 0x395063f6#32, 0x39507ffa#32, 0xf94213f4#32, 0xf90063e8#32, 0xb9442fe8#32,
      0xf9421be9#32, 0xf9421ffb#32, 0xf941d675#32, 0xf90057e8#32, 0xf9400388#32, 0xf9005fe9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400781#32, 0xb4000081#32, 0xf9400b82#32,
      0xaa1503e0#32, 0x94000000#32, 0xb1000b1f#32, 0x54000481#32, 0x910843fc#32, 0x360007d6#32,
      0xf941be77#32, 0xf941c27a#32, 0x910ea271#32, 0xf941c668#32, 0xf941ca6a#32, 0x912b03fc#32,
      0xf941b66b#32, 0xf941ba6d#32, 0xf941ae6f#32, 0xf941b270#32, 0xf9419e69#32, 0xf941a26c#32,
      0xf941a66e#32, 0xf941aa76#32, 0xf9405bfb#32, 0xf94053f4#32, 0xf90043f1#32, 0x91140a71#32,
      0xf9021e77#32, 0xf902227a#32, 0xf9022668#32, 0xf9022a6a#32, 0xf9022e6b#32, 0xf902326d#32,
      0xf902366f#32, 0xf9023a70#32, 0xf9025269#32, 0xf902566c#32, 0xf9025a6e#32, 0xf9025e76#32,
      0xf90057f1#32, 0x39140a7f#32, 0x14000041#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x0, kind := .adrpHi21, target := .atom libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20AtomId 0, addend := 0 },
      { offset := 0xc, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off20AtomId 0, addend := 0 },
      { offset := 0x124, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win057cAtom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win057cAtom 0x57c = true := by decide

@[expose] def b16Win0838Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x838 }, align := 4,
    bytes := [
      0x3914067f#32, 0x9102a120#32, 0xf9023e69#32, 0xf902426c#32, 0xf902466e#32, 0xf9024a76#32,
      0xf9020668#32, 0xf9020a6a#32, 0xf9020e6b#32, 0xf902126d#32, 0xf902166f#32, 0xf9021a70#32,
      0x3943c139#32, 0x94000000#32, 0xaa0003f5#32, 0xaa0103f8#32, 0x911043e8#32, 0xaa1603e0#32,
      0x2a1903e1#32, 0xaa1503e2#32, 0xaa1803e3#32, 0x94000000#32, 0xf9420bf6#32, 0xf9005bfb#32,
      0xb4000316#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x34, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win0838Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0838Atom 0x838 = true := by decide

@[expose] def b16Win08f8Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x8f8 }, align := 4,
    bytes := [
      0x395063e8#32, 0x360007a8#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win08f8Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win08f8Atom 0x8f8 = true := by decide

@[expose] def b16Win09f0Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x9f0 }, align := 4,
    bytes := [
      0xb40000b8#32, 0xaa1503e0#32, 0xaa1803e1#32, 0x52800022#32, 0x94000000#32, 0xf9423e68#32,
      0x3943c109#32, 0x71000d3f#32, 0x54002681#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win09f0Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win09f0Atom 0x9f0 = true := by decide

@[expose] def b16Win0ee0Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0xee0 }, align := 4,
    bytes := [
      0xb940ed01#32, 0xf9400f48#32, 0xaa1703e0#32, 0xd63f0100#32, 0xf9404ffa#32, 0xf94057f7#32,
      0x910e83f9#32, 0xf94043f5#32, 0xf9028660#32, 0xf9028a61#32, 0xf9400c29#32, 0x911043e8#32,
      0xaa1b03e1#32, 0xd63f0120#32, 0xf9420bf6#32, 0xb1000adf#32, 0x54000081#32, 0x52800068#32,
      0x390002e8#32, 0x140001c0#32, 0xf9420fe8#32, 0xf90057f7#32, 0xf9428a77#32, 0xf9421beb#32,
      0xf94223e9#32, 0xf94213ea#32, 0xa907d7e8#32, 0xf94217e8#32, 0xf9421ff8#32, 0xa90bafe9#32,
      0xf94227e9#32, 0xf9428675#32, 0xf9004fe8#32, 0xf94002e8#32, 0xa905abe9#32, 0xb4000068#32,
      0xaa1503e0#32, 0xd63f0100#32, 0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32, 0xaa1503e0#32,
      0x94000000#32, 0xb10006df#32, 0x54001d00#32, 0xf9403fe0#32, 0xf94033e1#32, 0x912b03e8#32,
      0xf94063e2#32, 0xaa1803e3#32, 0x94000000#32, 0x396b03e8#32, 0x912583ec#32, 0x7100051f#32,
      0x54001d61#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0xa8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win0ee0Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0ee0Atom 0xee0 = true := by decide

@[expose] def b16Win1364Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1364 }, align := 4,
    bytes := [
      0xb94ac7e8#32, 0xb8401389#32, 0xf9457fea#32, 0xf94043f5#32, 0xf94573eb#32, 0x3cc08380#32,
      0xb8003188#32, 0x396c03e8#32, 0x3cc28381#32, 0xb90963e9#32, 0x2a0903e9#32, 0xf94057f7#32,
      0x391063e8#32, 0xb8403188#32, 0x910b626c#32, 0xf9020bea#32, 0xf9456fea#32, 0xb90002a9#32,
      0x910f7e69#32, 0xb80032a8#32, 0xf80e718a#32, 0xf9420be8#32, 0x395063ea#32, 0x3c8d7180#32,
      0xf80ef18b#32, 0x3c8f7181#32, 0xf9000128#32, 0x390f9e6a#32, 0xb40000b6#32, 0xf9403fe0#32,
      0xaa1603e1#32, 0x52800022#32, 0x94000000#32, 0xf9404fe1#32, 0xb4000081#32, 0xf94063e0#32,
      0x52800022#32, 0x94000000#32, 0xf9405fe1#32, 0xb4000081#32, 0xf9402fe0#32, 0x52800022#32,
      0x94000000#32, 0xf9423e68#32, 0xf9404909#32, 0xb4010709#32, 0xf9420a69#32, 0xb940a101#32,
      0xf9420660#32, 0xf9400d28#32, 0xd63f0100#32, 0xf9028660#32, 0xf9028a61#32, 0x17fffd4e#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x80, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xa8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win1364Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1364Atom 0x1364 = true := by decide

@[expose] def b16Win0970Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x970 }, align := 4,
    bytes := [
      0xf9400c29#32, 0x911043e8#32, 0xaa1b03e1#32, 0xd63f0120#32, 0xf9420bf6#32, 0xb1000adf#32,
      0x540012e1#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win0970Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0970Atom 0x970 = true := by decide

@[expose] def b16Win0be4Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0xbe4 }, align := 4,
    bytes := [
      0xf90057f7#32, 0xf9428a77#32, 0xf94217e8#32, 0xf9421beb#32, 0xf94223e9#32, 0xf90043f5#32,
      0xf9420fea#32, 0xf94213fc#32, 0xf9004fe8#32, 0xf94002e8#32, 0xf9421ff8#32, 0xa90bafe9#32,
      0xf94227e9#32, 0xf9428675#32, 0xa905abe9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
      0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32, 0xaa1503e0#32, 0x94000000#32, 0xb10006df#32,
      0xf9005bfb#32, 0x54003860#32, 0xf94033e0#32, 0xf94063e2#32, 0x912b03e8#32, 0xf94057f7#32,
      0xaa1c03e1#32, 0xaa1803e3#32, 0x94000000#32, 0xf94563e8#32, 0xf94567e9#32, 0xf9456bf5#32,
      0xf9456ffb#32, 0xf94573f8#32, 0xb100091f#32, 0x54003f21#32, 0x52800028#32, 0xf901f669#32,
      0x39140668#32, 0xf901fa75#32, 0xf901fe7b#32, 0xf9020278#32, 0xb40000b6#32, 0xf94033e0#32,
      0xaa1603e1#32, 0x52800022#32, 0x94000000#32, 0xa94b57fb#32, 0xf9404fe1#32, 0xb4000081#32,
      0xf94063e0#32, 0x52800022#32, 0x94000000#32, 0xb40000b5#32, 0xf9402fe0#32, 0xaa1503e1#32,
      0x52800022#32, 0x94000000#32, 0xf9423e75#32, 0xf8490eb6#32, 0x94000000#32, 0x528002a0#32,
      0x52800021#32, 0x94000000#32, 0xb4015be0#32, 0x90000008#32, 0x91000108#32, 0x52800069#32,
      0x3dc00100#32, 0xf840d108#32, 0x3910c3e9#32, 0x90000009#32, 0xaa0003ea#32, 0xf90213e0#32,
      0x3d800000#32, 0x3dc00120#32, 0xf800d008#32, 0x528002a8#32, 0xf90217e8#32, 0x3d801f20#32,
      0xb4014c36#32, 0x911043e0#32, 0x94000000#32, 0xf9423e68#32, 0xf9024e75#32, 0x9000000a#32,
      0x294f5509#32, 0xf9400148#32, 0x7100053f#32, 0x54014c81#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x58, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x80, kind := .call26, target := .sym "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private" false, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xe0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xf4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x100, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x10c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x114, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_89AtomId 0, addend := 0 },
      { offset := 0x118, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_89AtomId 0, addend := 0 },
      { offset := 0x12c, kind := .adrpHi21, target := .atom libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30AtomId 0, addend := 0 },
      { offset := 0x13c, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off30AtomId 0, addend := 0 },
      { offset := 0x158, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x164, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x16c, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win0be4Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0be4Atom 0xbe4 = true := by decide

@[expose] def b16Win36e8Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x36e8 }, align := 4,
    bytes := [
      0xf100051f#32, 0x540002c9#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win36e8Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win36e8Atom 0x36e8 = true := by decide

@[expose] def b16Win3744Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x3744 }, align := 4,
    bytes := [
      0xf94043f5#32, 0x3913027f#32, 0xf9421a68#32, 0xf9421660#32, 0xf90057f7#32, 0xf9400d08#32,
      0xd63f0100#32, 0xf9028660#32, 0xf9028a61#32, 0x17fff404#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win3744Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win3744Atom 0x3744 = true := by decide

@[expose] def b16Win0778Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x778 }, align := 4,
    bytes := [
      0xf9400c29#32, 0x911043e8#32, 0xaa1b03e1#32, 0xd63f0120#32, 0x395043fc#32, 0x71000b9f#32,
      0x54001641#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win0778Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0778Atom 0x778 = true := by decide

@[expose] def b16Win0a58Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0xa58 }, align := 4,
    bytes := [
      0xb8471328#32, 0xb94417e9#32, 0xf94227ea#32, 0xf9428a77#32, 0xf94213f6#32, 0xf9421ff8#32,
      0xb903fbe8#32, 0x395143e8#32, 0xb805b329#32, 0xf9420fe9#32, 0x381783a8#32, 0xf94217e8#32,
      0xf81703aa#32, 0xf9004fe8#32, 0xf9421be8#32, 0xa907d7e9#32, 0xf94223e9#32, 0xf9428675#32,
      0xf90063e8#32, 0xf94002e8#32, 0xa90b27fb#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32,
      0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32, 0xaa1503e0#32, 0x94000000#32, 0x36002f9c#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x70, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win0a58Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0a58Atom 0xa58 = true := by decide

@[expose] def b16Win10bcAtom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x10bc }, align := 4,
    bytes := [
      0xb943fbe8#32, 0x910b626b#32, 0xa947dfea#32, 0xf9404fec#32, 0x91135d69#32, 0xb907aa68#32,
      0x91137d68#32, 0xf9424661#32, 0xf9000116#32, 0x91139d68#32, 0x912583f6#32, 0xf900012a#32,
      0xb845b329#32, 0x911ea26a#32, 0xf900010c#32, 0xa94bb7ec#32, 0xb8003149#32, 0x9113bd69#32,
      0x9113dd68#32, 0xf9000118#32, 0xf85703a8#32, 0x912b03f8#32, 0xf900012d#32, 0x9113fd69#32,
      0x385783ab#32, 0xad400540#32, 0xf900012c#32, 0x911f7e69#32, 0x391f9e6b#32, 0xf9424263#32,
      0xf9000128#32, 0x39540268#32, 0x911ea260#32, 0xad0006c0#32, 0xad410940#32, 0xf9423e69#32,
      0xf9424e75#32, 0xad010ac0#32, 0x91032122#32, 0xad4102e1#32, 0xad400ee2#32, 0x391143e8#32,
      0x910fa268#32, 0x3914067f#32, 0xad010301#32, 0x3dc13660#32, 0x3dc13a61#32, 0xad000f02#32,
      0x3dc13262#32, 0xad040720#32, 0x3dc13e60#32, 0x3d801f22#32, 0x3ccc8122#32, 0x3d802b20#32,
      0xad400500#32, 0xad0f8720#32, 0x3ccd8120#32, 0x3cca8121#32, 0xad198322#32, 0x3ccb8122#32,
      0x3d811f21#32, 0x3d812322#32, 0x94000000#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0xf8, kind := .call26, target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win10bcAtom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win10bcAtom 0x10bc = true := by decide

@[expose] def b16Win11b8Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x11b8 }, align := 4,
    bytes := [
      0xad4006c0#32, 0x9119a268#32, 0x911aa269#32, 0x3dc02b23#32, 0x391e4660#32, 0x9119a260#32,
      0xaa1703e1#32, 0xf903a675#32, 0xad000500#32, 0xad410ac0#32, 0x3d81e263#32, 0xad010900#32,
      0xad400700#32, 0x395143e8#32, 0xad000520#32, 0xad410302#32, 0x391e4268#32, 0x911ca268#32,
      0xad010122#32, 0xad440720#32, 0x3dc01f22#32, 0x3d81da60#32, 0x3d81de61#32, 0xad4f8720#32,
      0x3d81d662#32, 0xad000500#32, 0xad598720#32, 0x911ba268#32, 0xad000500#32, 0x3dc12320#32,
      0x3dc11f21#32, 0x911c2268#32, 0xad000101#32, 0x911043e8#32, 0x94000000#32, 0xf9420bf5#32,
      0xf9420ff8#32, 0xf94213f6#32, 0xf94217fc#32, 0xf9421bfb#32, 0xf9421fe9#32, 0xb10006bf#32,
      0xf94223f7#32, 0x540018c0#32, 0x911043e8#32, 0x912b03e0#32, 0x52802402#32, 0x9100e101#32,
      0xf9005fe9#32, 0x94000000#32, 0xf9405fe8#32, 0x91150260#32, 0x912b03e1#32, 0x52802402#32,
      0xf9028675#32, 0xf9028a78#32, 0xf9028e76#32, 0xf902927c#32, 0xf902967b#32, 0xf9029a68#32,
      0xf9029e77#32, 0x94000000#32, 0xf9421a68#32, 0x91142269#32, 0xf9421660#32, 0xf9033269#32,
      0xf9401108#32, 0xd63f0100#32, 0xa94aeff7#32, 0xf94043f5#32, 0xf903ce60#32, 0xf903d261#32,
      0x17fffdbc#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x88, kind := .call26, target := .sym "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_session" false, addend := 0 },
      { offset := 0xc4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xf4, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win11b8Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win11b8Atom 0x11b8 = true := by decide

@[expose] def b16Win09c8Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x9c8 }, align := 4,
    bytes := [
      0xf9400c29#32, 0x911043e8#32, 0xaa1b03e1#32, 0xf9005bfb#32, 0xd63f0120#32, 0xf9420be8#32,
      0xb1000d1f#32, 0x54000861#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win09c8Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win09c8Atom 0x9c8 = true := by decide

@[expose] def b16Win0af0Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0xaf0 }, align := 4,
    bytes := [
      0xf90057f7#32, 0xf943d277#32, 0xb9441bf6#32, 0xa907d7e8#32, 0xb9441ffb#32, 0xf94213fc#32,
      0xf94217ea#32, 0xf94002e8#32, 0xf9421bf8#32, 0xf9421fe9#32, 0xf943ce75#32, 0xa90babe9#32,
      0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf94006e1#32, 0xb4000081#32, 0xf9400ae2#32,
      0xaa1503e0#32, 0x94000000#32, 0xf9403fe8#32, 0xb100091f#32, 0x54003ca1#32, 0xf9433268#32,
      0x911043e0#32, 0x91142261#32, 0x52802b02#32, 0xb9015516#32, 0xf9423e68#32, 0xf9424a75#32,
      0xb940e908#32, 0xb9065a68#32, 0x94000000#32, 0x911043e1#32, 0xaa1503e0#32, 0x94000000#32,
      0xf9423e68#32, 0xf9439a61#32, 0xf9404909#32, 0xb940ed0a#32, 0xb940a11c#32, 0x294f6d16#32,
      0xf100013f#32, 0xf90063ea#32, 0x1a9f07f7#32, 0xb4000081#32, 0xf9439660#32, 0x52800022#32,
      0x94000000#32, 0xf943a261#32, 0xb4000081#32, 0xf9439e60#32, 0x52800022#32, 0x94000000#32,
      0xaa1703ea#32, 0xf94057f7#32, 0xaa1f03f8#32, 0xaa1f03f5#32, 0x3914067f#32, 0x9280002b#32,
      0x1400028f#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x4c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x80, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state" false, addend := 0 },
      { offset := 0xc0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win0af0Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win0af0Atom 0xaf0 = true := by decide

@[expose] def b16Win161cAtom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x161c }, align := 4,
    bytes := [
      0x52800028#32, 0xb1000d7f#32, 0x390002e8#32, 0x540000e1#32, 0x52800088#32, 0x39000348#32,
      0x92800048#32, 0xf9000288#32, 0x52800088#32, 0x14000814#32, 0xb3607f8a#32, 0xf94043e0#32,
      0x2a1603e9#32, 0xf90053f4#32, 0xaa1b8137#32, 0xaa0b03fa#32, 0xaa0a03f4#32, 0x94000000#32,
      0xd348fee8#32, 0xaa1a03e9#32, 0xb1000b5f#32, 0x540000c1#32, 0xf941a278#32, 0xf941ce7b#32,
      0x910843fc#32, 0xf94063ea#32, 0x14000005#32, 0xa94babfb#32, 0xb378deb8#32, 0x910843fc#32,
      0xd360fd4c#32, 0xb378dd16#32, 0x52800028#32, 0xb100093f#32, 0xf9012a69#32, 0x390e8268#32,
      0xf9012e76#32, 0xf9013274#32, 0xb9026a6a#32, 0xb9026e6c#32, 0xf9013a78#32, 0xf9013e7b#32,
      0x54000b61#32, 0x91096268#32, 0x910aa269#32, 0xf9014278#32, 0x3dc00100#32, 0xb9401108#32,
      0xf901467b#32, 0xf9403e61#32, 0x91038262#32, 0x3d800120#32, 0xa948a660#32, 0xb902ba68#32,
      0xf9401128#32, 0xd63f0100#32, 0xf9405bfb#32, 0xf94053f4#32, 0xf9016e60#32, 0xf9017261#32,
      0xf9400c29#32, 0x911043e8#32, 0xaa1b03e1#32, 0xd63f0120#32, 0xf9420bf7#32, 0xb1000eff#32,
      0x540000a1#32, 0x92800048#32, 0xf9000288#32, 0x528000a8#32, 0x140007d7#32, 0xf9417278#32,
      0x3cc7c320#32, 0x3cc8c321#32, 0xb9443fe9#32, 0xb9441bf6#32, 0xf9416e75#32, 0xf9400308#32,
      0xad020780#32, 0xb90273e9#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32,
      0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb1000aff#32, 0x54000501#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x44, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x15c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win161cAtom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win161cAtom 0x161c = true := by decide

@[expose] def b16Win1784Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1784 }, align := 4,
    bytes := [
      0x52800068#32, 0x910f73e9#32, 0xaa1303eb#32, 0x390f73e8#32, 0xa947226a#32, 0xf901f3e9#32,
      0xf9404269#32, 0xf901ffff#32, 0xf901ebe8#32, 0x910f43e8#32, 0xf901fbe8#32, 0xf84f8d68#32,
      0xf901f7ea#32, 0xf9004fea#32, 0x3941c14a#32, 0xb100051f#32, 0xf9003fe9#32, 0x52800109#32,
      0xd1006168#32, 0xb900abea#32, 0xf90203e9#32, 0xa90523eb#32, 0xf90207ff#32, 0xf9005bfb#32,
      0x54003880#32, 0xf9408677#32, 0xb942427c#32, 0xb4000b37#32, 0xf9408275#32, 0x94000000#32,
      0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb4010100#32, 0xaa1503e1#32, 0xaa1703e2#32,
      0xf90063e0#32, 0x94000000#32, 0x14000050#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x74, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x80, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win1784Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1784Atom 0x1784 = true := by decide

@[expose] def b16Win195cAtom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x195c }, align := 4,
    bytes := [
      0xf9409278#32, 0x912583f6#32, 0xb4000198#32, 0xf9408e75#32, 0x94000000#32, 0xaa1803e0#32,
      0x52800021#32, 0x94000000#32, 0xb400f500#32, 0xaa1503e1#32, 0xaa1803e2#32, 0xf9005fe0#32,
      0x94000000#32, 0x14000003#32, 0x52800028#32, 0xf9005fe8#32, 0xf9409e7a#32, 0xb400019a#32,
      0xf9409a75#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400f2c0#32,
      0xaa1503e1#32, 0xaa1a03e2#32, 0xf9001fe0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32,
      0xf9001fe8#32, 0xf940c668#32, 0xb9424669#32, 0xb100051f#32, 0xb90047e9#32, 0x54000200#32,
      0x911043e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98320#32, 0x3cca8321#32, 0x3ccb8322#32,
      0xf9420be8#32, 0xad0106c0#32, 0x3ccc8320#32, 0x3cc78321#32, 0xf9001be8#32, 0xad0202c2#32,
      0x3cc88320#32, 0xad0002c1#32, 0x14000002#32, 0xf9001be8#32, 0xf940aa7b#32, 0xf90033f7#32,
      0xb90083fc#32, 0xf90027fa#32, 0xb40004fb#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x4c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x58, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x6c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .atom rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win195cAtom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win195cAtom 0x195c = true := by decide

@[expose] def b16Win1ad8Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1ad8 }, align := 4,
    bytes := [
      0x52800117#32, 0xf940fa68#32, 0xb100051f#32, 0x54000260#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win1ad8Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1ad8Atom 0x1ad8 = true := by decide

@[expose] def b16Win1b30Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1b30 }, align := 4,
    bytes := [
      0x92800016#32, 0x14000005#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win1b30Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1b30Atom 0x1b30 = true := by decide

@[expose] def b16Win1b48Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1b48 }, align := 4,
    bytes := [
      0xf9411268#32, 0xf90017f8#32, 0xb100051f#32, 0x54000200#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win1b48Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1b48Atom 0x1b48 = true := by decide

@[expose] def b16Win1b94Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1b94 }, align := 4,
    bytes := [
      0x92800018#32, 0x14000003#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win1b94Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1b94Atom 0x1b94 = true := by decide

@[expose] def b16Win1ba4Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1ba4 }, align := 4,
    bytes := [
      0xf940b67a#32, 0xfd412668#32, 0xf90053f4#32, 0xb400019a#32, 0xf940b275#32, 0x94000000#32,
      0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400e240#32, 0xaa1503e1#32, 0xaa1a03e2#32,
      0xaa0003fc#32, 0x94000000#32, 0x14000002#32, 0x5280003c#32, 0xf940c279#32, 0xb4000219#32,
      0xaa1b03f4#32, 0xaa1603fb#32, 0xf940be76#32, 0x94000000#32, 0xaa1903e0#32, 0x52800021#32,
      0x94000000#32, 0xb400e1c0#32, 0xaa1603e1#32, 0xaa1903e2#32, 0xaa0003f5#32, 0x94000000#32,
      0xaa1b03f6#32, 0xaa1403fb#32, 0x14000002#32, 0x52800035#32, 0x912583e9#32, 0x912b03e8#32,
      0xf94053f4#32, 0xad410520#32, 0xf90587fb#32, 0xf9058bf7#32, 0xf9058ffb#32, 0x3c8b8100#32,
      0x3c8c8101#32, 0xad420520#32, 0xf90593fa#32, 0xf90597fc#32, 0x3c8d8100#32, 0x3c8e8101#32,
      0xad400520#32, 0xa94babe9#32, 0xf9059bfa#32, 0xf9059ff9#32, 0x3c898100#32, 0x3c8a8101#32,
      0xf94033e8#32, 0xf90573e9#32, 0xf9401fe9#32, 0xf90563e8#32, 0xf9056be8#32, 0xf94017e8#32,
      0xf9057fe9#32, 0xf9056fe8#32, 0xf90577e8#32, 0xf94027e8#32, 0xf90567ea#32, 0xf9057be8#32,
      0xf90583e8#32, 0xf9401be8#32, 0xf905a3f5#32, 0xf905abe8#32, 0xf9400be8#32, 0xf905a7f9#32,
      0xf905e3e8#32, 0x294423e9#32, 0xf905dff6#32, 0xf905e7f6#32, 0xb90bd7e8#32, 0xf94007e8#32,
      0xb90bd3e9#32, 0xb94083e9#32, 0xf905efe8#32, 0xb9401fe8#32, 0x7100013f#32, 0xb90c0be9#32,
      0xb90be3e8#32, 0xf94003e8#32, 0xf905f7f8#32, 0xf905fbe8#32, 0xb9401be8#32, 0xf905fff8#32,
      0xb90c03e8#32, 0x52800048#32, 0x1a890108#32, 0xb94047e9#32, 0xfd060be8#32, 0xb90c0fe9#32,
      0xb940abe9#32, 0x6b09011f#32, 0x54000aa1#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x14, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x20, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x34, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x74, kind := .call26, target := .sym "memcpy" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win1ba4Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1ba4Atom 0x1ba4 = true := by decide

@[expose] def b16Win1e80Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x1e80 }, align := 4,
    bytes := [
      0xd28000c8#32, 0x90000001#32, 0x91000021#32, 0xf2f00008#32, 0x910f83e0#32, 0x912b03e3#32,
      0x911043e4#32, 0x528000e2#32, 0xb9041be9#32, 0xf9020be8#32, 0x94000000#32, 0xf94207f5#32,
      0xf941ffe8#32, 0xeb0802bf#32, 0x54000061#32, 0x910fe3e0#32, 0x94000000#32, 0x52800608#32,
      0xf94203e9#32, 0x9b0826a8#32, 0x910e83e9#32, 0xad438520#32, 0x3dc02522#32, 0x910006a9#32,
      0xad000500#32, 0x3d800902#32, 0xf90207e9#32, 0x912b03e0#32, 0x94000000#32, 0xf9407a68#32,
      0x92800009#32, 0xf9020be9#32, 0xb4007548#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_17AtomId 0, addend := 0 },
      { offset := 0x8, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_17AtomId 0, addend := 0 },
      { offset := 0x28, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win1e80Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win1e80Atom 0x1e80 = true := by decide

@[expose] def b16Win2da8Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x2da8 }, align := 4,
    bytes := [
      0xf9405bfb#32, 0x910843fc#32, 0x910e83f9#32, 0xf9420be8#32, 0xb100051f#32, 0x54001b60#32
    ].flatMap leBytes32,
    relocs := [] }
set_option maxRecDepth 100000 in
theorem b16Win2da8Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win2da8Atom 0x2da8 = true := by decide

@[expose] def b16Win3128Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x3128 }, align := 4,
    bytes := [
      0xf9402be8#32, 0x90000015#32, 0xf9400109#32, 0xf94002a8#32, 0xb100053f#32, 0x540001c0#32,
      0xb4001128#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xc, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win3128Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win3128Atom 0x3128 = true := by decide

@[expose] def b16Win3364Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x3364 }, align := 4,
    bytes := [
      0xf94002a8#32, 0xb4000748#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x0, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win3364Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win3364Atom 0x3364 = true := by decide

@[expose] def b16Win3450Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x3450 }, align := 4,
    bytes := [
      0x94000000#32, 0x52800220#32, 0x52800021#32, 0x94000000#32, 0xb4001fc0#32, 0x52800c89#32,
      0x90000008#32, 0x91000108#32, 0x39004009#32, 0x52800229#32, 0x3dc00100#32, 0x90000008#32,
      0xf9015fe9#32, 0xd28000c9#32, 0x3dc00101#32, 0x394f73e8#32, 0xf2f00009#32, 0x91004937#32,
      0x3d800000#32, 0x3d802781#32, 0xf9015be0#32, 0x390b03e8#32, 0xf94207f8#32, 0xf94203f6#32,
      0xb40006b8#32, 0xaa1603f5#32, 0xaa1503e0#32, 0x94000000#32, 0xf1000718#32, 0x9100c2b5#32,
      0x54ffff81#32, 0x1400002e#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x18, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_20AtomId 0, addend := 0 },
      { offset := 0x1c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_20AtomId 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .atom libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40AtomId 0, addend := 0 },
      { offset := 0x38, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_cst16_off40AtomId 0, addend := 0 },
      { offset := 0x6c, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win3450Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win3450Atom 0x3450 = true := by decide

@[expose] def b16Win3584Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x3584 }, align := 4,
    bytes := [
      0xf941ffe8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32, 0x52800102#32, 0xd37ced01#32,
      0x94000000#32, 0x3cc9c380#32, 0xb942bfe8#32, 0xb1000aff#32, 0xb942abf6#32, 0x3d801f80#32,
      0xb90293e8#32, 0x540001e1#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x18, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win3584Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win3584Atom 0x3584 = true := by decide

@[expose] def b16Win35f4Atom : CodeAtom :=
  { id := { unit := "__b16_mdp", idx := 0x35f4 }, align := 4,
    bytes := [
      0x3dc01f80#32, 0xb94293e8#32, 0x3dc02f81#32, 0x3d800320#32, 0xb903b3e8#32, 0x3c814321#32,
      0xaa1303e0#32, 0xf84f8c08#32, 0xb100051f#32, 0x54000040#32, 0x94000000#32, 0xa94ee275#32,
      0xb4000198#32, 0x910022b9#32, 0x14000004#32, 0xf1000718#32, 0x91006339#32, 0x540000e0#32,
      0xf85f8321#32, 0xb4ffff81#32, 0xf9400320#32, 0x52800022#32, 0x94000000#32, 0x17fffff8#32,
      0xf9407268#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32,
      0x94000000#32, 0xad4c8780#32, 0x52800028#32, 0xb943c3e9#32, 0xf9000297#32, 0xb9000a96#32,
      0x3c80c280#32, 0x3c81c281#32, 0xb9002e89#32, 0x390b4268#32, 0x913283ff#32, 0xa9464ff4#32,
      0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32, 0x6cc723e9#32,
      0xd65f03c0#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x28, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x58, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x78, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }
set_option maxRecDepth 100000 in
theorem b16Win35f4Atom_ok : checkSubCodeAtom bug16MdpClosureAtom b16Win35f4Atom 0x35f4 = true := by decide

end BugInjection.Proofs.Computational.Bug16.DecryptPrekey0
