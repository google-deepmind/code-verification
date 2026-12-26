/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import GeneratedLean.CliAtoms

/-!
# `try_decrypt_with_state<Coins>` Clone-Transfer Proof (`Cli.RatchetTryDecrypt`)

Proves `ratchet_try_decrypt_with_state_ok` on `RatchetDefs.tryDecryptWithStateAtom` directly by
transporting `HandshakeTryDecrypt.try_decrypt_with_state_of_narrow_ctx` across a 27-pair
`rebindPlAtoms` placement remap: both `try_decrypt_with_state<Coins>` monomorphizations are
byte-for-byte identical (`3,296` bytes, `106/106` identical relocation offsets/kinds/addends),
differing only in 26 crate-local target `AtomId`s (8 of which are already `SHF_MERGE`-aliased).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetTryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo sepConj_mono sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (AtomId TargetRef RelocSite CodeAtom ObjDataAtom LinkPlacement
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit dataAtomRealizesBytes dataAtomRealizesSlice
  relocSiteAt)
open VerifiedLibraries.MuslRust (memcpyAtom memmoveAtom MuslRustAbortPlacement
  MuslRustAbortCtx raiseCodeCtx blockAppSigsCodeCtx)
open VerifiedLibraries.RustStd (RustStdPanicAbortLinked RustStdPanicAbortCtx
  rustStartPanicCodeCtx rustAbortCodeCtx stdProcessAbortCodeCtx abortInternalCodeCtx)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage MessageType)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliTryDecryptCodeCtx CliRatchetDataCtx CliRatchetDataCtxPart2
)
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
  tryDecryptWithStateAtom ctx_try_decrypt_code ctx_drop_chain_code
  ctx_memcpy_code ctx_memmove_code ctx_coins_code ctx_ratchet_data
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  evalTryDecryptWithStateGen applyTrProto_trSessionAfter_eq tryDecryptWithStateSpec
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

/-! ## 1. 27-Pair `LinkPlacement` Remap & Data-Atom Transfer -/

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

private def notHsAtom (id : AtomId) : Bool :=
  id.unit != "libsignal_cli_handshake"

private def notHsTarget : TargetRef → Bool
  | .atom id _ => notHsAtom id
  | .sym _ _ => true

private def notHsRelocs (rs : List RelocSite) : Bool :=
  rs.all (fun r => notHsTarget r.target)

private def notRatchetAtom (id : AtomId) : Bool :=
  id.unit != "libsignal_cli_ratchet"

private def notRatchetTarget : TargetRef → Bool
  | .atom id _ => notRatchetAtom id
  | .sym _ _ => true

private def notRatchetRelocs (rs : List RelocSite) : Bool :=
  rs.all (fun r => notRatchetTarget r.target)

private theorem tryDecPairs_all_hs :
    tryDecPairs.all (fun p => p.1.unit == "libsignal_cli_handshake") = true := rfl

private theorem tryDecPairs_all_ratchet :
    tryDecPairs.all (fun p => p.2.unit == "libsignal_cli_ratchet") = true := rfl

private def tryDecPairsInj : Bool :=
  tryDecPairs.all fun p1 => tryDecPairs.all fun p2 =>
    !(p1.2 == p2.2) || (p1.1 == p2.1)

private theorem tryDecPairsInj_true : tryDecPairsInj = true := rfl

private theorem remapAtomId_inj_of_notRatchet {id1 id2 : AtomId}
    (h1 : notRatchetAtom id1 = true) (h2 : notRatchetAtom id2 = true)
    (heq : remapAtomId tryDecPairs id1 = remapAtomId tryDecPairs id2) : id1 = id2 := by
  unfold remapAtomId at heq
  cases hf1 : tryDecPairs.find? (fun p => p.1 == id1) with
  | none =>
    cases hf2 : tryDecPairs.find? (fun p => p.1 == id2) with
    | none => simpa [hf1, hf2] using heq
    | some p2 =>
      simp only [hf1, hf2] at heq
      have hp2m : p2 ∈ tryDecPairs := List.mem_of_find?_eq_some hf2
      have hru : p2.2.unit = "libsignal_cli_ratchet" :=
        beq_iff_eq.mp ((List.all_eq_true.mp tryDecPairs_all_ratchet) p2 hp2m)
      have hne1 : id1.unit ≠ "libsignal_cli_ratchet" := by unfold notRatchetAtom at h1; simpa using h1
      exact absurd (heq ▸ hru) hne1
  | some p1 =>
    cases hf2 : tryDecPairs.find? (fun p => p.1 == id2) with
    | none =>
      simp only [hf1, hf2] at heq
      have hp1m : p1 ∈ tryDecPairs := List.mem_of_find?_eq_some hf1
      have hru : p1.2.unit = "libsignal_cli_ratchet" :=
        beq_iff_eq.mp ((List.all_eq_true.mp tryDecPairs_all_ratchet) p1 hp1m)
      have hne2 : id2.unit ≠ "libsignal_cli_ratchet" := by unfold notRatchetAtom at h2; simpa using h2
      exact absurd (heq.symm ▸ hru) hne2
    | some p2 =>
      simp only [hf1, hf2] at heq
      have hp1m : p1 ∈ tryDecPairs := List.mem_of_find?_eq_some hf1
      have hp2m : p2 ∈ tryDecPairs := List.mem_of_find?_eq_some hf2
      have hp1e : p1.1 = id1 := beq_iff_eq.mp (List.find?_some (p := fun p : AtomId × AtomId => p.1 == id1) hf1)
      have hp2e : p2.1 = id2 := beq_iff_eq.mp (List.find?_some (p := fun p : AtomId × AtomId => p.1 == id2) hf2)
      have hinj := List.all_eq_true.mp (List.all_eq_true.mp tryDecPairsInj_true p1 hp1m) p2 hp2m
      rw [heq, beq_self_eq_true, Bool.not_true, Bool.false_or] at hinj
      exact hp1e.symm.trans ((beq_iff_eq.mp hinj).trans hp2e)

private theorem remapTargetInj_of_notRatchet {rs : List RelocSite}
    (h : notRatchetRelocs rs = true) : remapTargetInj tryDecPairs rs = true := by
  unfold remapTargetInj
  rw [List.all_eq_true]; intro r1 hr1
  rw [List.all_eq_true]; intro r2 hr2
  have h1 : notRatchetTarget r1.target = true := (List.all_eq_true.mp h) r1 hr1
  have h2 : notRatchetTarget r2.target = true := (List.all_eq_true.mp h) r2 hr2
  cases hbm : (remapTarget tryDecPairs r1.target == remapTarget tryDecPairs r2.target) with
  | false => rfl
  | true =>
    have heq := beq_iff_eq.mp hbm
    have hteq : r1.target = r2.target := by
      cases ht1 : r1.target <;> cases ht2 : r2.target
      · simp only [ht1, ht2, remapTarget] at heq h1 h2
        injection heq with hid hoff
        rw [remapAtomId_inj_of_notRatchet h1 h2 hid, hoff]
      · simp only [ht1, ht2, remapTarget] at heq; cases heq
      · simp only [ht1, ht2, remapTarget] at heq; cases heq
      · simp only [ht1, ht2, remapTarget] at heq; exact heq
    rw [hteq, beq_self_eq_true]; rfl

private theorem list_find?_none_of_false {α : Type} (l : List α) (f : α → Bool)
    (h : ∀ x ∈ l, f x = false) : l.find? f = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?, h a List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem remapAtomId_notHs {id : AtomId} (h : notHsAtom id = true) :
    remapAtomId tryDecPairs id = id := by
  have hne : id.unit ≠ "libsignal_cli_handshake" := by
    unfold notHsAtom at h; simpa using h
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
  | sym s w => rfl

private theorem map_remapReloc_notHs {rs : List RelocSite} (h : notHsRelocs rs = true) :
    rs.map (remapReloc tryDecPairs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [notHsRelocs, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, remapReloc, remapTarget_notHs h.1, ih h.2]

private theorem remapTargetInj_notHs {rs : List RelocSite} (h : notHsRelocs rs = true) :
    remapTargetInj tryDecPairs rs = true := by
  unfold remapTargetInj
  rw [List.all_eq_true]
  intro r1 hr1
  rw [List.all_eq_true]
  intro r2 hr2
  have h1 : notHsTarget r1.target = true := (List.all_eq_true.mp h) r1 hr1
  have h2 : notHsTarget r2.target = true := (List.all_eq_true.mp h) r2 hr2
  rw [remapTarget_notHs h1, remapTarget_notHs h2]
  cases (r1.target == r2.target) <;> rfl

private theorem relocSiteAt_map_remap (pairs : List (AtomId × AtomId)) (rs : List RelocSite) (off : Nat) :
    relocSiteAt (rs.map (remapReloc pairs)) off = (relocSiteAt rs off).map (remapReloc pairs) := by
  unfold relocSiteAt
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?, remapReloc]
    cases (r.offset == off) <;> [exact ih; rfl]

private theorem rebindPlAtoms_atomAddr (pl : LinkPlacement) (pairs : List (AtomId × AtomId)) (id : AtomId) :
    (rebindPlAtoms pl pairs).atomAddr id = pl.atomAddr (remapAtomId pairs id) := rfl

private theorem dataAtomRealizesBytes_rebindAtoms (a1 a2 : ObjDataAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId)) (base : BitVec 64)
    (hsize : a1.size = a2.size) (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs)) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes a2 (rebindPlAtoms pl pairs) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes a1 pl base fuel off atomRest sliceRest
  | 0, off, _, _ => by simp [dataAtomRealizesBytes, hsize]
  | fuel + 1, off, atomRest, sliceRest => by
    unfold dataAtomRealizesBytes
    rw [hsize]
    by_cases hge : off ≥ a2.size
    · simp [hge]
    · simp only [hge, ↓reduceIte, hrelocs, relocSiteAt_map_remap]
      cases relocSiteAt a2.relocs off with
      | none =>
        simp only [Option.map_none]
        rw [dataAtomRealizesBytes_rebindAtoms a1 a2 pl pairs base hsize hrelocs fuel (off + 1) atomRest.tail sliceRest.tail]
      | some r =>
        have hres : (rebindPlAtoms pl pairs).resolveTarget r.target r.addend =
            pl.resolveTarget (remapTarget pairs r.target) r.addend := by
          cases r.target <;> rfl
        simp only [Option.map_some, remapReloc, hres]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindAtoms a1 a2 pl pairs base hsize hrelocs]

private theorem dataAtomRealizesSlice_rebindAtoms (a1 a2 : ObjDataAtom) (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId))
    (hself : remapAtomId pairs a2.id = a1.id)
    (hsize : a1.size = a2.size) (hbytes : a1.bytes = a2.bytes)
    (hrelocs : a1.relocs = a2.relocs.map (remapReloc pairs))
    (halign : Nat.max a1.align 1 % Nat.max a2.align 1 = 0)
    (slice : List (BitVec 8))
    (hreal : dataAtomRealizesSlice a1 pl slice = true) :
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
    unfold dataAtomRealizesSlice
    simp only [rebindPlAtoms_atomAddr, hid]
    rw [dataAtomRealizesBytes_rebindAtoms a a pl tryDecPairs (pl.atomAddr a.id) rfl hrel]
  simp only [rebindPlAtoms_atomAddr, hid, hdat]

/-! ## 2. Context, Placement, & Contract Transport under `rebindPlAtoms pl tryDecPairs` -/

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
  repeat (first
    | refine sepConj_mono ?_ ?_
    | exact codeAtomLoaded_rebind_id _ _
    | exact roDataAtomLoaded_rebind_id _ _
    | exact Entails.rfl)

private theorem coinsCodeCtx_rebind (pl : LinkPlacement) :
    CoinsCodeCtx pl ⊢ CoinsCodeCtx (rebindPlAtoms pl tryDecPairs) := by
  unfold CoinsCodeCtx
  refine sepConj_mono (codeAtomLoaded_rebind_id _ _) (sepConj_mono (codeAtomLoaded_rebind_id _ _)
    (sepConj_mono (codeAtomLoaded_rebind_id _ _) (sepConj_mono (codeAtomLoaded_rebind_id _ _)
      (sepConj_mono (codeAtomLoaded_rebind_id _ _) (sepConj_mono (codeAtomLoaded_rebind_id _ _)
        (codeAtomLoaded_rebind_id _ _))))))

private theorem spqrOnceStorageInv_rebind_eq (pl : LinkPlacement) :
    SpqrOnceStorageInv (rebindPlAtoms pl tryDecPairs) = SpqrOnceStorageInv pl := by
  unfold SpqrOnceStorageInv
  apply congrArg AtomSep.sepExists
  funext b; cases b
  · change SpqrWritableInit (rebindPlAtoms pl tryDecPairs) = SpqrWritableInit pl
    unfold SpqrWritableInit
    exact rwDataAtomInit_rebind_eq _ pl
  · rfl

private theorem cliHwStorageInv_rebind_eq (pl : LinkPlacement) :
    CliHwStorageInv (rebindPlAtoms pl tryDecPairs) = CliHwStorageInv pl := by
  unfold CliHwStorageInv AesHwStorageInv
  rw [spqrOnceStorageInv_rebind_eq]; rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
private theorem tryDecryptLoadedCtx_rebind {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl) :
    ctx ⊢ TryDecryptLoadedCtx (rebindPlAtoms pl tryDecPairs) := by
  have htd : ctx ⊢ CodeAtomLoaded
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
      (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (ctx_try_decrypt_code htry)
      (codeAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl rfl rfl rfl (remapTargetInj_of_notRatchet rfl))
  have hdc : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
      (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (ctx_drop_chain_code hctx)
      (codeAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl rfl rfl rfl (remapTargetInj_of_notRatchet rfl))
  have hmc : ctx ⊢ CodeAtomLoaded memcpyAtom (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (ctx_memcpy_code hctx) (codeAtomLoaded_rebind_id _ _)
  have hmm : ctx ⊢ CodeAtomLoaded memmoveAtom (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (ctx_memmove_code hctx) (codeAtomLoaded_rebind_id _ _)
  have hco : ctx ⊢ CoinsCodeCtx (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (ctx_coins_code hctx) (coinsCodeCtx_rebind pl)
  have hro5 : ctx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_5Atom
      (rebindPlAtoms pl tryDecPairs) :=
    Entails.trans (ctx_ratchet_data hctx)
      (Entails.trans (by unfold CliRatchetDataCtx CliRatchetDataCtxPart2; sep_cancel)
        (roDataAtomLoaded_rebindAtoms _ _ pl tryDecPairs rfl rfl rfl rfl rfl))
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

/-! ## 3. Evaluator Bridge & Headline `ratchet_try_decrypt_with_state_ok` -/

private theorem evalDhRatchetStep_hs_eq (pops : CliProtocolModelOps)
    (rs : CryptoGames.LibsignalSession.RatchetState)
    (theirEk : CryptoGames.LibsignalSession.PublicKey) (tape : List (BitVec 8)) :
    HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape =
      RatchetDefs.evalDhRatchetStep pops rs theirEk tape := by
  unfold HandshakeTryDecrypt0.evalDhRatchetStep RatchetDefs.evalDhRatchetStep
  rfl

private theorem evalTryDecrypt_hs_eq_gen
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (sNm : List (BitVec 8)) (sDv : BitVec 32) (rNm : List (BitVec 8)) (rDv : BitVec 32)
    (tape : List (BitVec 8))
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] }) :
    HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape =
      match evalTryDecryptWithStateGen F K pops sd sm msgType sNm sDv rNm rDv tape with
      | .panic => .panic
      | .err => .err
      | .ok (pt, sd'', _) => .ok (pt, sd'') := by
  unfold HandshakeTryDecrypt0.evalTryDecryptWithState evalTryDecryptWithStateGen
  have hself : RatchetTryDecrypt0.evalIsSelfSend sd rNm sNm =
      HandshakeTryDecrypt0.evalIsSelfSend sd rNm sNm := rfl
  rw [hself]
  dsimp only
  cases pops.trExtract sd (HandshakeTryDecrypt0.evalIsSelfSend sd rNm sNm) with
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
              dsimp only
              split
              · rfl
              · cases CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                    (CryptoVerification.LibsignalAesCbc.bytesToKey
                      (CryptoGames.HMAC.keyToBytes32
                        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
                    (CryptoGames.CBC.bytesToBlock
                      (CryptoGames.CBC.blockToBytesLE
                        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).iv))
                    sm.ciphertext with
                | none => rfl
                | some pt => simp only [applyTrProto_trSessionAfter_eq _ sd hafter]
      | none =>
        dsimp only
        rw [evalDhRatchetStep_hs_eq]
        cases RatchetDefs.evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with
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
                dsimp only
                split
                · rfl
                · cases CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                      (CryptoVerification.LibsignalAesCbc.bytesToKey
                        (CryptoGames.HMAC.keyToBytes32
                          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
                      (CryptoGames.CBC.bytesToBlock
                        (CryptoGames.CBC.blockToBytesLE
                          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).iv))
                      sm.ciphertext with
                  | none => rfl
                  | some pt => simp only [applyTrProto_trSessionAfter_eq _ sd hafter]

/-- End-to-end AAPCS64 proof for `try_decrypt_with_state<Coins>` (`RatchetDefs.tryDecryptWithStateAtom`). -/
theorem ratchet_try_decrypt_with_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  have hhs := try_decrypt_with_state_of_narrow_ctx
    (rebindMallocng m) F K pops abortPre
    (cliHrmPlacement_rebind hpl) hndef_mc
    (tryDecryptLoadedCtx_rebind hctx htry)
    (Entails.trans hrt (runtimeLoadedCtx_rebind pl))
    hm
    (cliExtProtocol_rebind hpl pext)
    (protocolAddrFmtOk_rebind sdeps.protocol_addr_fmt_ok)
    (spqrRecvPanicOk_rebind sdeps.spqr_recv_panic)
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem
  have heval := evalTryDecrypt_hs_eq_gen F K pops sd sm msgType
    senderName senderDev32 recipientName recipientDev32 tape (pext.tr_session_after_eq sd)
  have hpan : (HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape).isPanic =
      (evalTryDecryptWithStateGen F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape).isPanic := by
    rw [heval]
    cases evalTryDecryptWithStateGen F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape <;> rfl
  refine AbiCallOk.conseq
    (spec := HandshakeTryDecrypt0.tryDecryptWithStateSpec (rebindMallocng m) F K pops abortPre
      sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hhs
  · dsimp only [tryDecryptWithStateSpec, HandshakeTryDecrypt0.tryDecryptWithStateSpec]
    rw [cliHwStorageInv_rebind_eq, hpan]
    exact Entails.rfl
  · dsimp only [tryDecryptWithStateSpec, HandshakeTryDecrypt0.tryDecryptWithStateSpec]
    rw [heval, cliHwStorageInv_rebind_eq]
    cases evalTryDecryptWithStateGen F K pops sd sm msgType
      senderName senderDev32 recipientName recipientDev32 tape with
    | panic => exact Entails.rfl
    | err => exact Entails.rfl
    | ok v => rcases v with ⟨pt, sd'', _⟩; exact Entails.rfl

end LibsignalBinary.Proofs.Cli.RatchetTryDecrypt
