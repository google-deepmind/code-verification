/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute

/-!
# Narrow `try_decrypt_with_state<Coins>` Transfer for `Synthetic/Bug12` (`SynRatchet.Bug12TryDecryptNarrow`)

Transports `HandshakeTryDecrypt.try_decrypt_with_state_of_narrow_ctx` onto clean
`RatchetDefs.tryDecryptWithStateAtom` from ONLY the 6 narrow atoms (`tryDecryptWithStateAtom`,
`dropChainAtom`, `memcpyAtom`, `memmoveAtom`, `CoinsCodeCtx`, and
`lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom`) — with ZERO `CliHrmLoadedCtx` or clean
`decryptSignalAtom` dependency — and specializes `tryDecryptWithStateSpec` to
`synTryDecryptHappySpec` for `Synthetic/Bug12` (`allowSetSessionState := False`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp
  ptsTo sepConj_mono sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left sepConj_emp)
open AtomSep.ObjLink (AtomId TargetRef RelocSite CodeAtom ObjDataAtom LinkPlacement
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit dataAtomRealizesBytes dataAtomRealizesSlice
  relocSiteAt)
open VerifiedLibraries.MuslRust (memcpyAtom memmoveAtom MuslRustAbortPlacement
  MuslRustAbortCtx raiseCodeCtx blockAppSigsCodeCtx)
open VerifiedLibraries.RustStd (RustStdPanicAbortLinked RustStdPanicAbortCtx
  rustStartPanicCodeCtx rustAbortCodeCtx stdProcessAbortCodeCtx abortInternalCodeCtx)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (IdentityKey MessageType ShaCompress SignalMessage TripleRatchet)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open CryptoVerification.SessionModel (ChainsOk)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (allocFmtFormatInnerStrSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliStoresSpqrOps CliExtStoresSpqr protocolAddressFmtSpec
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  remapAtomId remapTarget remapReloc rebindPlAtoms remapTargetInj codeAtomLoaded_rebindAtoms
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (pers_pair)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk SpqrRecvPanicOk)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_narrow_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  dropChainAtom evalDhRatchetStep evalTryDecryptWithState tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  TryDecryptWithStateBounded applyTrProto_trSessionAfter_eq evalTryDecryptWithStateGen
  evalTryDecryptWithStateGen_whisper_eq tryDecryptWithStateSpec
)
open LibsignalBinary.Generated.Cli (
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  libsignal_cli_handshake_cst16_off0Atom libsignal_cli_ratchet_cst16_off70Atom
  libsignal_cli_handshake_cst16_off10Atom libsignal_cli_ratchet_cst16_off80Atom
  str1_1_off319Atom str1_1_off682Atom
  cst8_off0Atom libsignal_cli_ratchet_cst8_off18Atom
  lanon_f338034f43cf1bed19add95adef97012_16Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39Atom
  str1_1_off9fAtom str1_1_off2beAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  lanon_f338034f43cf1bed19add95adef97012_115Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom
  lanon_f338034f43cf1bed19add95adef97012_57Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom
  lanon_f338034f43cf1bed19add95adef97012_2Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom
  str1_1_off2faAtom str1_1_off5a8Atom
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom
  lanon_f338034f43cf1bed19add95adef97012_54Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  str1_1_off89Atom str1_1_off24fAtom
  str1_1_off35Atom str1_1_off1fbAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  lanon_f338034f43cf1bed19add95adef97012_9Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26Atom
  lanon_f338034f43cf1bed19add95adef97012_8Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom
  rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom
  lanon_f338034f43cf1bed19add95adef97012_116Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162Atom
  lanon_f338034f43cf1bed19add95adef97012_95Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_130Atom
  lanon_f338034f43cf1bed19add95adef97012_118Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_164Atom
  lanon_f338034f43cf1bed19add95adef97012_4Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  synProtocolOps synTryHappyDom
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (synTryDecryptHappySpec)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (synProtocolOpsSet)

/-! ## 1. Narrow 6-Atom Context & 27-Pair `LinkPlacement` Remap -/

/-- Narrow 6-atom persistent context sufficient for clean `RatchetDefs.tryDecryptWithStateAtom`
(no `decryptSignalAtom`, no `CliHrmLoadedCtx`). -/
@[expose] def RatchetTryDecryptNarrowCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded tryDecryptWithStateAtom pl ∗
  CodeAtomLoaded dropChainAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CoinsCodeCtx pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom pl

instance instSepPersistentRatchetTryDecryptNarrowCtx (pl : LinkPlacement) :
    SepPersistent (RatchetTryDecryptNarrowCtx pl) := by
  unfold RatchetTryDecryptNarrowCtx; infer_instance

private def tryDecPairs : List (AtomId × AtomId) :=
  [ (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id,
     rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id),
    (rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (libsignal_cli_handshake_cst16_off0Atom.id, libsignal_cli_ratchet_cst16_off70Atom.id),
    (libsignal_cli_handshake_cst16_off10Atom.id, libsignal_cli_ratchet_cst16_off80Atom.id),
    (str1_1_off319Atom.id, str1_1_off682Atom.id),
    (cst8_off0Atom.id, libsignal_cli_ratchet_cst8_off18Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_16Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39Atom.id),
    (str1_1_off9fAtom.id, str1_1_off2beAtom.id),
    (rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (lanon_f338034f43cf1bed19add95adef97012_115Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_57Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_2Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom.id),
    (str1_1_off2faAtom.id, str1_1_off5a8Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_5Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_54Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom.id),
    (rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (str1_1_off89Atom.id, str1_1_off24fAtom.id),
    (str1_1_off35Atom.id, str1_1_off1fbAtom.id),
    (rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (lanon_f338034f43cf1bed19add95adef97012_9Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_8Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom.id),
    (rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id,
     rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom.id),
    (lanon_f338034f43cf1bed19add95adef97012_10Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_116Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_95Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_130Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_118Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_164Atom.id),
    (lanon_f338034f43cf1bed19add95adef97012_4Atom.id, lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21Atom.id) ]

private def notHsAtom (id : AtomId) : Bool := id.unit != "libsignal_cli_handshake"

private def notHsTarget : TargetRef → Bool
  | .atom id _ => notHsAtom id
  | .sym _ _ => true

private def notHsRelocs (rs : List RelocSite) : Bool := rs.all (fun r => notHsTarget r.target)

private theorem tryDecPairs_all_hs :
    tryDecPairs.all (fun p => p.1.unit == "libsignal_cli_handshake") = true := by decide

private theorem list_find?_none_of_false {α : Type} (l : List α) (f : α → Bool)
    (h : ∀ x ∈ l, f x = false) : l.find? f = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?, h a List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem remapAtomId_notHs {id : AtomId} (h : notHsAtom id = true) :
    remapAtomId tryDecPairs id = id := by
  have hne : id.unit ≠ "libsignal_cli_handshake" := by unfold notHsAtom at h; simpa using h
  have hfind : tryDecPairs.find? (fun p => p.1 == id) = none := by
    refine list_find?_none_of_false _ _ fun p hp => ?_
    have hpu : p.1.unit = "libsignal_cli_handshake" :=
      beq_iff_eq.mp ((List.all_eq_true.mp tryDecPairs_all_hs) p hp)
    exact beq_false_of_ne fun heq => hne (heq ▸ hpu)
  simp [remapAtomId, hfind]

private theorem remapTarget_notHs {t : TargetRef} (h : notHsTarget t = true) :
    remapTarget tryDecPairs t = t := by
  cases t with
  | atom id off => simp [remapTarget, remapAtomId_notHs h]
  | sym _ _ => rfl

private theorem map_remapReloc_notHs {rs : List RelocSite} (h : notHsRelocs rs = true) :
    rs.map (remapReloc tryDecPairs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [notHsRelocs, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, remapReloc, remapTarget_notHs h.1, ih h.2]

private theorem remapTargetInj_notHs {rs : List RelocSite} (h : notHsRelocs rs = true) :
    remapTargetInj tryDecPairs rs = true := by
  unfold remapTargetInj; rw [List.all_eq_true]; intro r1 hr1; rw [List.all_eq_true]; intro r2 hr2
  have h1 : notHsTarget r1.target = true := (List.all_eq_true.mp h) r1 hr1
  have h2 : notHsTarget r2.target = true := (List.all_eq_true.mp h) r2 hr2
  rw [remapTarget_notHs h1, remapTarget_notHs h2]; cases (r1.target == r2.target) <;> rfl

private theorem relocSiteAt_map_remap (pairs : List (AtomId × AtomId)) (rs : List RelocSite) (off : Nat) :
    relocSiteAt (rs.map (remapReloc pairs)) off = (relocSiteAt rs off).map (remapReloc pairs) := by
  unfold relocSiteAt
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.find?, remapReloc]; cases (r.offset == off) <;> [exact ih; rfl]

private theorem rebindPlAtoms_atomAddr (pl : LinkPlacement) (pairs : List (AtomId × AtomId)) (id : AtomId) :
    (rebindPlAtoms pl pairs).atomAddr id = pl.atomAddr (remapAtomId pairs id) := rfl

private theorem dataAtomRealizesBytes_rebindAtoms (a1 a2 : ObjDataAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId)) (base : BitVec 64)
    (hsize : a1.size = a2.size) (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs)) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes a2 (rebindPlAtoms pl pairs) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes a1 pl base fuel off atomRest sliceRest
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsize]
  | fuel + 1, off, atomRest, sliceRest => by
    unfold dataAtomRealizesBytes; rw [hsize]
    by_cases hge : off ≥ a2.size
    · simp [hge]
    · simp only [hge, ↓reduceIte, hrelocs, relocSiteAt_map_remap]
      cases relocSiteAt a2.relocs off with
      | none =>
        simp only [Option.map_none]
        rw [dataAtomRealizesBytes_rebindAtoms a1 a2 pl pairs base hsize hrelocs fuel (off + 1) atomRest.tail sliceRest.tail]
      | some r =>
        have hres : (rebindPlAtoms pl pairs).resolveTarget r.target r.addend =
            pl.resolveTarget (remapTarget pairs r.target) r.addend := by cases r.target <;> rfl
        simp only [Option.map_some, remapReloc, hres]
        cases r.kind <;> simp only [dataAtomRealizesBytes_rebindAtoms a1 a2 pl pairs base hsize hrelocs]

private theorem dataAtomRealizesSlice_rebindAtoms (a1 a2 : ObjDataAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId))
    (hself : remapAtomId pairs a2.id = a1.id)
    (hsize : a1.size = a2.size) (hbytes : a1.bytes = a2.bytes)
    (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (halign : Nat.max a1.align 1 % Nat.max a2.align 1 = 0)
    (slice : List (BitVec 8)) (hreal : dataAtomRealizesSlice a1 pl slice = true) :
    dataAtomRealizesSlice a2 (rebindPlAtoms pl pairs) slice = true := by
  unfold dataAtomRealizesSlice at hreal ⊢
  simp only [rebindPlAtoms_atomAddr, hself, Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  rcases hreal with ⟨hslen, halign1, hbnd, hbytes_ok⟩
  refine ⟨by rwa [← hsize],
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero halign) (Nat.dvd_of_mod_eq_zero halign1)),
    by rwa [← hsize], ?_⟩
  rw [dataAtomRealizesBytes_rebindAtoms a1 a2 pl pairs (pl.atomAddr a1.id) hsize hrelocs, ← hsize, ← hbytes]
  exact hbytes_ok

private theorem roDataAtomLoaded_rebindAtoms (a1 a2 : ObjDataAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId))
    (hself : remapAtomId pairs a2.id = a1.id)
    (hsize : a1.size = a2.size) (hbytes : a1.bytes = a2.bytes)
    (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (halign : Nat.max a1.align 1 % Nat.max a2.align 1 = 0) :
    RODataAtomLoaded a1 pl ⊢ RODataAtomLoaded a2 (rebindPlAtoms pl pairs) := by
  unfold RODataAtomLoaded
  refine sepExists_mono fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine pure_sepConj_intro_left
    (dataAtomRealizesSlice_rebindAtoms a1 a2 pl pairs hself hsize hbytes hrelocs halign slice hreal) ?_
  show ptsTo (pl.atomAddr a1.id) .discarded slice ⊢ ptsTo (pl.atomAddr (remapAtomId pairs a2.id)) .discarded slice
  rw [hself]; exact Entails.rfl

private theorem codeAtomLoaded_rebind_id (a : CodeAtom) (pl : LinkPlacement)
    (h1 : notHsAtom a.id = true := by decide) (h2 : notHsRelocs a.relocs = true := by decide) :
    CodeAtomLoaded a pl ⊢ CodeAtomLoaded a (rebindPlAtoms pl tryDecPairs) :=
  codeAtomLoaded_rebindAtoms a a pl tryDecPairs (remapAtomId_notHs h1) rfl
    (map_remapReloc_notHs h2).symm (Nat.mod_self _) (remapTargetInj_notHs h2)

private theorem roDataAtomLoaded_rebind_id (a : ObjDataAtom) (pl : LinkPlacement)
    (h1 : notHsAtom a.id = true := by decide) (h2 : notHsRelocs a.relocs = true := by decide) :
    RODataAtomLoaded a pl ⊢ RODataAtomLoaded a (rebindPlAtoms pl tryDecPairs) :=
  roDataAtomLoaded_rebindAtoms a a pl tryDecPairs (remapAtomId_notHs h1) rfl rfl
    (map_remapReloc_notHs h2).symm (Nat.mod_self _)

private theorem rwDataAtomInit_rebind_eq (a : ObjDataAtom) (pl : LinkPlacement)
    (h1 : notHsAtom a.id = true := by decide) (h2 : notHsRelocs a.relocs = true := by decide) :
    RWDataAtomInit a (rebindPlAtoms pl tryDecPairs) = RWDataAtomInit a pl := by
  unfold RWDataAtomInit
  have hid : remapAtomId tryDecPairs a.id = a.id := remapAtomId_notHs h1
  have hrel : a.relocs = a.relocs.map (remapReloc tryDecPairs) := (map_remapReloc_notHs h2).symm
  congr 1; funext slice
  have hdat : dataAtomRealizesSlice a (rebindPlAtoms pl tryDecPairs) slice = dataAtomRealizesSlice a pl slice := by
    unfold dataAtomRealizesSlice; simp only [rebindPlAtoms_atomAddr, hid]
    rw [dataAtomRealizesBytes_rebindAtoms a a pl tryDecPairs (pl.atomAddr a.id) rfl hrel]
  simp only [rebindPlAtoms_atomAddr, hid, hdat]

private def rebindMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : MallocngIface onExit (rebindPlAtoms pl tryDecPairs) :=
  ⟨m.Ctx, m.Heap, m.HeapCore, m.Block, m.heap_eq_errno_sep, m.Heap_mono, m.HeapCore_mono,
    m.mallocStackNeed, m.reallocStackNeed, m.freeStackNeed, m.mallocStackNeed_le,
    m.reallocStackNeed_le, m.freeStackNeed_le, m.malloc_ok, m.libc_malloc_impl_ok,
    m.realloc_null_ok, m.libc_realloc_null_ok, m.realloc_ok, m.libc_realloc_ok,
    m.free_ok, m.libc_free_ok⟩

private def unbindMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit (rebindPlAtoms pl tryDecPairs)) : MallocngIface onExit pl :=
  ⟨m.Ctx, m.Heap, m.HeapCore, m.Block, m.heap_eq_errno_sep, m.Heap_mono, m.HeapCore_mono,
    m.mallocStackNeed, m.reallocStackNeed, m.freeStackNeed, m.mallocStackNeed_le,
    m.reallocStackNeed_le, m.freeStackNeed_le, m.malloc_ok, m.libc_malloc_impl_ok,
    m.realloc_null_ok, m.libc_realloc_null_ok, m.realloc_ok, m.libc_realloc_ok,
    m.free_ok, m.libc_free_ok⟩

private theorem runtimePlacement_rebind {pl : LinkPlacement} (h : RuntimePlacement pl) :
    RuntimePlacement (rebindPlAtoms pl tryDecPairs) := by
  cases h; constructor
  all_goals first
    | assumption
    | (cases ‹RustStdPanicAbortLinked pl›; constructor; all_goals first
        | assumption
        | (cases ‹MuslRustAbortPlacement pl›; constructor <;> assumption))

private theorem cliHrmPlacement_rebind {pl : LinkPlacement} (hpl : CliHrmPlacement pl) :
    CliHrmPlacement (rebindPlAtoms pl tryDecPairs) := by
  have h70 := hpl.shf_libsignal_cli_ratchet_cst16_off70
  have h80 := hpl.shf_libsignal_cli_ratchet_cst16_off80
  cases hpl; constructor
  all_goals first
    | rfl
    | assumption
    | (cases ‹LibsignalBinary.Proofs.Cli.Base.CliPlacement pl›; constructor <;> assumption)
    | (cases ‹LibsignalBinary.Proofs.Cli.IoBase.IoPlacement pl›; constructor;
        exact runtimePlacement_rebind ‹_›; all_goals assumption)
    | (cases ‹LibsignalBinary.Proofs.Cli.Coins.CoinsPlacement pl›; constructor <;> assumption)
    | exact runtimePlacement_rebind ‹_›
    | (cases ‹LibsignalBinary.Proofs.Crypto.Spec.CryptoSampleNttPlacement pl›; constructor <;> assumption)
    | (intro id off; exact ‹∀ id off, pl.veneerAt id off = none› _ off)
    | exact Eq.trans ‹_› h70.symm
    | exact Eq.trans ‹_› h80.symm

set_option maxRecDepth 4096 in
private theorem runtimeLoadedCtx_rebind (pl : LinkPlacement) :
    RuntimeLoadedCtx pl ⊢ RuntimeLoadedCtx (rebindPlAtoms pl tryDecPairs) := by
  unfold RuntimeLoadedCtx RustStdPanicAbortCtx rustStartPanicCodeCtx rustAbortCodeCtx
    stdProcessAbortCodeCtx abortInternalCodeCtx MuslRustAbortCtx raiseCodeCtx blockAppSigsCodeCtx
  repeat (first | refine sepConj_mono ?_ ?_ | exact codeAtomLoaded_rebind_id _ _ | exact roDataAtomLoaded_rebind_id _ _ | exact Entails.rfl)

private theorem coinsCodeCtx_rebind (pl : LinkPlacement) :
    CoinsCodeCtx pl ⊢ CoinsCodeCtx (rebindPlAtoms pl tryDecPairs) := by
  unfold CoinsCodeCtx
  refine sepConj_mono (codeAtomLoaded_rebind_id _ _) (sepConj_mono (codeAtomLoaded_rebind_id _ _)
    (sepConj_mono (codeAtomLoaded_rebind_id _ _) (sepConj_mono (codeAtomLoaded_rebind_id _ _)
      (sepConj_mono (codeAtomLoaded_rebind_id _ _) (sepConj_mono (codeAtomLoaded_rebind_id _ _)
        (codeAtomLoaded_rebind_id _ _))))))

private theorem spqrOnceStorageInv_rebind_eq (pl : LinkPlacement) :
    SpqrOnceStorageInv (rebindPlAtoms pl tryDecPairs) = SpqrOnceStorageInv pl := by
  unfold SpqrOnceStorageInv; apply congrArg AtomSep.sepExists; funext b; cases b
  · change SpqrWritableInit (rebindPlAtoms pl tryDecPairs) = SpqrWritableInit pl
    unfold SpqrWritableInit; exact rwDataAtomInit_rebind_eq _ pl
  · rfl

private theorem cliHwStorageInv_rebind_eq (pl : LinkPlacement) :
    CliHwStorageInv (rebindPlAtoms pl tryDecPairs) = CliHwStorageInv pl := by
  unfold CliHwStorageInv AesHwStorageInv; rw [spqrOnceStorageInv_rebind_eq]; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
private theorem narrowTryDecryptLoadedCtx_rebind {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ RatchetTryDecryptNarrowCtx pl) :
    ctx ⊢ TryDecryptLoadedCtx (rebindPlAtoms pl tryDecPairs) := by
  have htd : ctx ⊢ CodeAtomLoaded
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
      (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (Entails.trans hctx (by unfold RatchetTryDecryptNarrowCtx; sep_cancel))
      (codeAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl (by decide) (by decide) (by decide) (by decide))
  have hdc : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
      (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (Entails.trans hctx (by unfold RatchetTryDecryptNarrowCtx; sep_cancel))
      (codeAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl (by decide) (by decide) (by decide) (by decide))
  have hmc : ctx ⊢ CodeAtomLoaded memcpyAtom (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (Entails.trans hctx (by unfold RatchetTryDecryptNarrowCtx; sep_cancel))
      (codeAtomLoaded_rebind_id _ _)
  have hmm : ctx ⊢ CodeAtomLoaded memmoveAtom (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (Entails.trans hctx (by unfold RatchetTryDecryptNarrowCtx; sep_cancel))
      (codeAtomLoaded_rebind_id _ _)
  have hco : ctx ⊢ CoinsCodeCtx (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (Entails.trans hctx (by unfold RatchetTryDecryptNarrowCtx; sep_cancel))
      (coinsCodeCtx_rebind pl)
  have hro5 : ctx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_5Atom
      (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (Entails.trans hctx (by unfold RatchetTryDecryptNarrowCtx; sep_cancel))
      (roDataAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl (by decide) (by decide) (by decide) (by decide))
  unfold TryDecryptLoadedCtx
  exact pers_pair htd (pers_pair hdc (pers_pair hmc (pers_pair hmm (pers_pair hco hro5))))

private theorem cliExtProtocol_rebind {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hpl : CliHrmPlacement pl) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) :
    CliExtProtocol onExit (rebindPlAtoms pl tryDecPairs) ctx (rebindMallocng m) F K pops abortPre := by
  have hwire : LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProtocolExtWire onExit
      (rebindPlAtoms pl tryDecPairs) ctx (rebindMallocng m) :=
    ⟨pext.wire.uuid_try_parse_ok, pext.wire.prost_err_from_ok,
      pext.wire.prost_err_push_ok, pext.wire.bytes_empty_and_even⟩
  have hfail := Entails.trans pext.aesDecFailedErr (roDataAtomLoaded_rebind_id _ _)
  have hbad := Entails.trans pext.aesDecBadLenErr (roDataAtomLoaded_rebind_id _ _)
  have herr := pext.alloc_format_inner_err_ok
  have hstr := pext.alloc_format_inner_str_ok
  have hgrow := pext.grow_one_mk_iface_ok
  have hvar := pext.decode_varint_slow_iface_ok
  cases pext; constructor
  all_goals first
    | exact hwire | exact hfail | exact hbad | assumption
    | (intro m' hm' hdrPtr oldBuf cap used pa sa;
       exact hgrow (unbindMallocng m') hm' hdrPtr oldBuf cap used pa sa)
    | (intro m' hm' hre outerPtr sliceCellPtr dataPtr dqO dqD bs pa sa;
       exact hvar (unbindMallocng m') hm' hre outerPtr sliceCellPtr dataPtr dqO dqD bs pa sa)
    | (intro hfmt piecesPtr argsPtr errPtr sretPtr dqErr err pa sa hp;
       exact herr hfmt piecesPtr argsPtr errPtr sretPtr dqErr err pa sa
         (hp.elim Or.inl fun h => Or.inr (h.trans hpl.shf_str1_1_off5a8)))
    | (intro hfmt piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr dqVal dqStr strBs pa sa hp;
       have hraw := hstr hfmt piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr
         dqVal dqStr strBs pa sa (hp.trans hpl.shf_str1_1_off24f);
       refine AbiCallOk.conseq
         (spec := allocFmtFormatInnerStrSpec pl m.Heap m.Block piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr
           dqVal dqStr strBs pa sa pops.callPhys pops.callSlots pops.callStack)
         (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hraw;
       dsimp only [allocFmtFormatInnerStrSpec];
       refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hfmt, hrest⟩ => ?_;
       exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
         Or.inr (hfmt.elim id id), hrest⟩ Entails.rfl)

private theorem protocolAddrFmtOk_rebind {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    (hfmt : ProtocolAddrFmtOk onExit pl ctx m pops) :
    ProtocolAddrFmtOk onExit (rebindPlAtoms pl tryDecPairs) ctx (rebindMallocng m) pops := by
  intro addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa
  refine AbiCallOk.conseq
    (spec := protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
      nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (hfmt addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa)
  dsimp only [protocolAddressFmtSpec]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, hvt, hrest⟩ => ?_
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, Or.inl (hvt.elim id id), hrest⟩ Entails.rfl

private theorem spqrRecvPanicOk_rebind {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hspqr : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre) :
    SpqrRecvPanicOk onExit (rebindPlAtoms pl tryDecPairs) ctx (rebindMallocng m) F K pops abortPre := by
  intro rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap
  rw [spqrOnceStorageInv_rebind_eq]
  exact hspqr rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap

private theorem evalTryDecrypt_hs_eq_gen
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (sNm : List (BitVec 8)) (sDv : BitVec 32) (rNm : List (BitVec 8)) (rDv : BitVec 32)
    (tape : List (BitVec 8))
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] }) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape =
      match evalTryDecryptWithStateGen F K pops sd sm msgType sNm sDv rNm rDv tape with
      | .panic => .panic
      | .err => .err
      | .ok (pt, sd'', _) => .ok (pt, sd'') := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState evalTryDecryptWithStateGen
  have hself : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend sd rNm sNm =
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend sd rNm sNm := rfl
  rw [hself]; dsimp only
  cases pops.trExtract sd (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalIsSelfSend sd rNm sNm) with
  | error _ => rfl
  | ok tr =>
    dsimp only
    cases (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
    | none => rfl
    | some opt =>
      cases opt with
      | some ck =>
        dsimp only
        cases hmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet with
        | mk mkRes rs2 =>
          simp only [hmk]
          cases mkRes with
          | error e => cases e <;> rfl
          | ok mkg =>
            dsimp only
            cases CryptoVerification.LibsignalSpqrV1.recv (CryptoVerification.LibsignalSpqrV1.spqrDeps F K)
                (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F) tr.pqrState sm.pqRatchet with
            | error e => cases e <;> rfl
            | ok spqrOut =>
              dsimp only
              cases CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? spqrOut.key with
              | none => rfl
              | some salt =>
                dsimp only; split
                · rfl
                · cases CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                      (CryptoVerification.LibsignalAesCbc.bytesToKey (CryptoGames.HMAC.keyToBytes32
                        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
                      (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE
                        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).iv))
                      sm.ciphertext with
                  | none => rfl
                  | some pt => simp only [applyTrProto_trSessionAfter_eq _ sd hafter]
      | none =>
        dsimp only
        have hdh : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape =
            evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape := rfl
        rw [hdh]
        cases evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with
        | none => rfl
        | some p =>
          rcases p with ⟨rs1, ck⟩; dsimp only
          cases hmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType rs1 with
          | mk mkRes rs2 =>
            simp only [hmk]
            cases mkRes with
            | error e => cases e <;> rfl
            | ok mkg =>
              dsimp only
              cases CryptoVerification.LibsignalSpqrV1.recv (CryptoVerification.LibsignalSpqrV1.spqrDeps F K)
                  (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F) tr.pqrState sm.pqRatchet with
              | error e => cases e <;> rfl
              | ok spqrOut =>
                dsimp only
                cases CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? spqrOut.key with
                | none => rfl
                | some salt =>
                  dsimp only; split
                  · rfl
                  · cases CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                        (CryptoVerification.LibsignalAesCbc.bytesToKey (CryptoGames.HMAC.keyToBytes32
                          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
                        (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE
                          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).iv))
                        sm.ciphertext with
                    | none => rfl
                    | some pt => simp only [applyTrProto_trSessionAfter_eq _ sd hafter]

/-! ## 2. Narrow `try_decrypt_with_state<Coins>` Contract & Happy-Path Specialization -/

/-- Narrow-context AAPCS64 contract for clean `RatchetDefs.tryDecryptWithStateAtom` (zero
`CliHrmLoadedCtx` / `decryptSignalAtom` dependency). -/
theorem ratchet_try_decrypt_with_state_narrow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ RatchetTryDecryptNarrowCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
        tape physAvail slotsAvail) := by
  have hhs := try_decrypt_with_state_of_narrow_ctx
    (rebindMallocng m) F K pops abortPre
    (cliHrmPlacement_rebind hpl) hndef_mc
    (narrowTryDecryptLoadedCtx_rebind hctx)
    (Entails.trans hrt (runtimeLoadedCtx_rebind pl))
    hm
    (cliExtProtocol_rebind hpl pext)
    (protocolAddrFmtOk_rebind sdeps.protocol_addr_fmt_ok)
    (spqrRecvPanicOk_rebind sdeps.spqr_recv_panic)
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem
  have heval := evalTryDecrypt_hs_eq_gen F K pops sd sm msgType
    senderName senderDev32 recipientName recipientDev32 tape (pext.tr_session_after_eq sd)
  have hpan : (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape).isPanic =
      (evalTryDecryptWithStateGen F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape).isPanic := by
    rw [heval]
    cases evalTryDecryptWithStateGen F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape <;> rfl
  refine AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.tryDecryptWithStateSpec (rebindMallocng m) F K pops abortPre
      sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hhs
  · dsimp only [tryDecryptWithStateSpec, LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.tryDecryptWithStateSpec]
    rw [cliHwStorageInv_rebind_eq, hpan]; exact Entails.rfl
  · dsimp only [tryDecryptWithStateSpec, LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.tryDecryptWithStateSpec]
    rw [heval, cliHwStorageInv_rebind_eq]
    cases evalTryDecryptWithStateGen F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape with
    | panic => exact Entails.rfl
    | err => exact Entails.rfl
    | ok v => rcases v with ⟨pt, sd'', _⟩; exact Entails.rfl

private theorem trExtract_selfS_eq_ratchet {sd : ProtoSessionData} {selfS : Bool}
    {tr0 tr1 : TripleRatchet (List (BitVec 8))}
    (h0 : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd false = .ok tr0)
    (h1 : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfS = .ok tr1) :
    tr1.ratchet.rootKey = tr0.ratchet.rootKey ∧
    tr1.ratchet.senderChain = tr0.ratchet.senderChain ∧
    tr1.ratchet.receiverChains = tr0.ratchet.receiverChains ∧
    tr1.ratchet.previousCounter = tr0.ratchet.previousCounter ∧
    tr1.pqrState = tr0.pqrState := by
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at h0 h1
  split at h0
  · rename_i hlen; simp only [hlen, ↓reduceIte] at h1
    cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode sd.senderChain with
    | error _ => rw [hsc] at h0; nomatch h0
    | ok optSc =>
      rw [hsc] at h0 h1; dsimp only at h0 h1
      cases hlik : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey sd.localIdentityPublic with
      | error _ => rw [hlik] at h0; nomatch h0
      | ok lik =>
        rw [hlik] at h0 h1; dsimp only at h0 h1
        cases hrik : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode sd.remoteIdentityPublic with
        | error _ => rw [hrik] at h0; nomatch h0
        | ok opt =>
          cases opt with
          | none => rw [hrik] at h0; nomatch h0
          | some rik =>
            rw [hrik] at h0 h1; dsimp only at h0 h1
            injection h0 with h0'; injection h1 with h1'
            rw [← h0', ← h1']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · nomatch h0

private theorem evalDhRatchetStep_of_fields_eq {pops : CliProtocolModelOps}
    {rs1 rs0 : CryptoGames.LibsignalSession.RatchetState}
    {ek : CryptoGames.LibsignalSession.PublicKey} {tape : List (BitVec 8)}
    (hrk : rs1.rootKey = rs0.rootKey)
    (hsc : rs1.senderChain = rs0.senderChain)
    (hrcs : rs1.receiverChains = rs0.receiverChains)
    (hr' : CryptoGames.LibsignalSession.RatchetState) (ck : CryptoGames.LibsignalSession.ChainKey)
    (hstep : evalDhRatchetStep pops rs1 ek tape = some (hr', ck)) :
    ∃ hr0', evalDhRatchetStep pops rs0 ek tape = some (hr0', ck) ∧
      hr'.receiverChains = hr0'.receiverChains := by
  unfold evalDhRatchetStep at hstep ⊢
  rw [hrk, hsc, hrcs] at hstep
  cases hsc0 : rs0.senderChain with
  | none => rw [hsc0] at hstep; cases hstep
  | some oldSc =>
    rw [hsc0] at hstep; dsimp only at hstep ⊢
    cases hc1 : pops.createChainEval (CryptoGames.HMAC.keyToBytes32 rs0.rootKey) ek oldSc.ratchetKey.privateKey with
    | error _ => rw [hc1] at hstep; cases hstep
    | ok p1 =>
      rcases p1 with ⟨rk1Bs, recvCk⟩; rw [hc1] at hstep; dsimp only at hstep ⊢
      split at hstep
      · rename_i h32; simp only [h32, ↓reduceDIte]
        cases hc2 : pops.createChainEval rk1Bs ek ⟨CryptoGames.Ratchet.clampScalar ⟨tape.take 32, h32⟩⟩ with
        | error _ => rw [hc2] at hstep; cases hstep
        | ok p2 =>
          rcases p2 with ⟨rk2Bs, sendCk⟩; rw [hc2] at hstep; dsimp only at hstep ⊢
          injection hstep with hpair
          rcases Prod.mk.inj hpair with ⟨h1, h2⟩
          subst h1; subst h2
          exact ⟨_, rfl, rfl⟩
      · cases hstep

/-- Specializes `ratchet_try_decrypt_with_state_narrow_ok` directly to `synTryDecryptHappySpec`
for `Bug12DecryptSignal.bug12_decrypt_signal_happy_ok` (parameterized by `allowSet`). -/
theorem ratchet_try_decrypt_happy_of_narrow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {allowSet : Prop}
    (m : MallocngIface onExit pl) (abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ RatchetTryDecryptNarrowCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K (synProtocolOpsSet allowSet) abortPre)
    (sdeps : CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K (synProtocolOpsSet allowSet)
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (recipientDev : BitVec 8)
    (tape pt : List (BitVec 8)) (rik : IdentityKey) (physAvail slotsAvail : Nat)
    (hsd : senderDev32.truncate 8 = senderDev) (hrd : recipientDev32.truncate 8 = recipientDev)
    (hev : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (synTryDecryptHappySpec m synProtocolOps sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sdAfter sm smAddrs senderName senderDev32 recipientName recipientDev32
        tape pt physAvail slotsAvail) := by
  have hraw := ratchet_try_decrypt_with_state_narrow_ok m realCrypto.F realPqxdhPrims.K
    (synProtocolOpsSet allowSet) LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps abortPre
    hpl hndef_mc hctx hrt hm pext sdeps sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
    dqS dqR dqSm dqTape sd sm smAddrs .whisper 0#64 senderName senderDev32 recipientName recipientDev32
    tape physAvail slotsAvail
  have hev_gen : evalTryDecryptWithStateGen realCrypto.F realPqxdhPrims.K (synProtocolOpsSet allowSet)
      sd sm .whisper senderName senderDev32 recipientName recipientDev32 tape =
      .ok (pt, sdAfter, rik) := by
    rw [evalTryDecryptWithStateGen_whisper_eq _ _ _ _ _ _ _ _ _ _ _ _ hsd hrd]
    exact hev
  refine AbiCallOk.conseq
    (spec := tryDecryptWithStateSpec m realCrypto.F realPqxdhPrims.K (synProtocolOpsSet allowSet)
      abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs .whisper 0#64 senderName senderDev32 recipientName recipientDev32
      tape physAvail slotsAvail)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hraw
  · dsimp only [synTryDecryptHappySpec, tryDecryptWithStateSpec]
    rw [hev_gen]; dsimp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
    simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      hdom, hpa, hsa⟩ => ?_
    have hbnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K (synProtocolOpsSet allowSet)
        sd sm senderName recipientName tape := by
      obtain ⟨hdom_tr, localIk, remoteIk, hloc, hrem, hsame, tr0, htr0⟩ := hdom
      obtain ⟨hrem_ne, _, hrcs_map, hch0, hmaxj0, hstep0, _, hpqr_len0, hpqr_val0, hlen0,
        hseed0, hfind0, _, _, htape32, hpqr_gr0⟩ := hdom_tr tr0 htr0
      refine ⟨h13, h14, h15, h16, h17, h18, h19, h20, h21, ?_⟩
      intro selfS tr1 htr1
      obtain ⟨hrk_eq, hsc_eq, hrcs_eq, _, hpqr_eq⟩ := trExtract_selfS_eq_ratchet htr0 htr1
      have hevalSelf : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend sd recipientName senderName = false := by
        unfold LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
        rw [hloc]
        have hne_f : sd.remoteIdentityPublic.isEmpty = false := by
          cases h : sd.remoteIdentityPublic with | nil => exact absurd (by simp [h]) hrem_ne | cons _ _ => rfl
        simp [hne_f, hrem, hsame]
      refine ⟨hrcs_map, by unfold ChainsOk; rw [hrcs_eq]; exact hch0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        trivial, trivial, trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      · intro hss; rw [hss, hevalSelf] at htr1
        have hEq : tr1 = tr0 := by
          have : Except.ok tr1 = Except.ok tr0 := htr1.symm.trans htr0
          injection this
        rw [hEq]; exact hmaxj0
      · intro rs1 ck hst
        obtain ⟨rs0', hst0, hrc'⟩ := evalDhRatchetStep_of_fields_eq hrk_eq hsc_eq hrcs_eq rs1 ck hst
        unfold ChainsOk; rw [hrc']; exact hstep0 rs0' ck hst0
      · rw [hpqr_eq]; exact hpqr_len0
      · rw [hpqr_eq]; exact hpqr_val0
      · rw [hrcs_eq]; omega
      · rw [hrcs_eq]; exact hseed0
      · intro _; exact htape32
      · right; rw [hpqr_eq]; exact hpqr_gr0
    exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hbnd, trivial, hpa, hsa⟩ Entails.rfl
  · dsimp only [synTryDecryptHappySpec, tryDecryptWithStateSpec]
    rw [hev_gen]; exact Entails.rfl

end BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow
