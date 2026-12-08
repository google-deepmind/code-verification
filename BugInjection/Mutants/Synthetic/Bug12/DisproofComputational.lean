/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
public meta import GeneratedLean.BugInjectionMutant
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
import BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow
import BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal
import BugInjection.Proofs.Computational.SynRatchet.Bug12Carve

/-!
# Computational Disproof of `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-decrypt-clone-not-persisted` (`try_decrypt_from_record` drops the mutated session clone
instead of calling `record.set_session_state(current_state)`, leaving the pre-decrypt state on
disk).

## Proof Structure
1. **Static ELF64 carving (`SynRatchet.Bug12Carve`):** carves `mutantCliElfBytes` against the
   mutant `place-elf` placement `bug12Pl`, discharging `LibsignalCliFullPlacement`,
   `CliNonProtocolLoaded`, clean `Protocol` sub-contexts (without dead-code-eliminated
   `set_session_state`), `StoresTraitVtablesLoaded`, `RatchetTryDecryptNarrowCtx`,
   `bug12DecryptSignalAtom`, `bug12ChainCloneAtom`, and `LibsignalCliStaticWritable`.
2. **Patched machine-code contract (`SynRatchet.Bug12TryDecryptNarrow` + `Bug12DecryptSignal`):**
   transfers clean `try_decrypt_with_state<Coins>` onto `bug12Pl` from the narrow 6-atom context
   and composes it with `bug12_decrypt_signal_happy_ok` for `persistMut := fun sd _ => sd`.
3. **Whole-process whisper-`recv` execution (`SynRatchet.MainRecvRunner` + `SpqrRecvGreater`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `synRecvInp`
   with `allowSet := False` and refutes `CliPqxdhElfCorrect` via
   `WhisperRefute.bug12_recv_exec_and_ne`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug12.DisproofComputational

open Arm64
open AtomSep (AbiCallOk Entails emp)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  dropChainAtom dropSessionStructureAtom evalTryDecryptWithState tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memcpy_uninit_of_nonProtocol nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  bug12_recv_exec_and_ne synProtocolOps synRecvInp trExtract_ok_remoteIk
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (
  synProtocolOpsSet syn_recv_binaryRefinementRefuted_set
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12TryDecryptNarrow (
  RatchetTryDecryptNarrowCtx ratchet_try_decrypt_happy_of_narrow
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12DecryptSignal (
  Bug12DecryptDeps Bug12SmallPool bug12ChainCloneAtom bug12DecryptSignalAtom bug12TryDecryptAtom
  bug12SmallPool_of_code bug12SmallPool_withFrame bug12_decrypt_signal_happy_ok
)
open BugInjection.Proofs.Computational.SynRatchet.Bug12Carve (
  bug12FullPlacement bug12LoadedCtx bug12Pl bug12TlsLayout bug12WritableInit
  bug12_carve_static bug12_cliStoresDirPut_ok bug12_edwardsTorsionFree_ok bug12_findRecvChain_ok
  bug12_nonProtocol_loaded_ok bug12_parse_ok bug12_pqxdhCanon_ok
  bug12_protocolCodecsCore_ok bug12_protocolCodecs_loaded_ok bug12_protocolCoreSubCtxs_ok
  bug12_protocolRatchetPqxdh_ok bug12_protocolSession_ok bug12_ratchetNarrow_loaded_ok
  bug12_ratchetPanicLoc_ok bug12_sessionSerialize_ok bug12_storesTraitVtables_ok
  bug12_writable_ok
)

-- Guard against building against any image or ELF other than `synthetic-decrypt-clone-not-persisted`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-decrypt-clone-not-persisted"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

private theorem evalTryDecryptClean_rik :
    ∀ sd sm0 rNm rDv lNm lDv tp pt sd' rik,
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
        sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik) →
      sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        sd.remoteIdentityPublic = .ok rik := by
  intro sd sm0 rNm rDv lNm lDv tp pt sd' rik hev
  obtain ⟨tr, htr, hrik_tr, hrem_sd'⟩ :=
    LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalTryDecryptWithState_ok_trExtract hev
  have hdec := trExtract_ok_remoteIk htr
  rw [hrik_tr] at hdec
  exact ⟨hrem_sd', hdec⟩

private theorem bug12_decrypt_signal_main_ok
    (Q0 : CryptoVerification.SignalSession.Outcome → Prop)
    (s0 : Arm64.State) (γ : AtomSep.GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, Q0 o ∧ CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
      (bug12Pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
    let hplStart := LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full bug12FullPlacement
    let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
      hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
    let mainCtx := LibsignalBinary.Proofs.Cli.MainExecStartup2.CliMainStartupCtx
      m (bug12LoadedCtx ∗ emp) s0.sp synRecvInp 0x200040#64 0x241aa0#64 tp 9 lseFlag featWord
    let abortTidEnv := LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortTidEnv
      bug12Pl Q0 tp mutantCliBinPtTlsInitBytes
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol onExit bug12Pl mainCtx m
      realCrypto.F realPqxdhPrims.K (synProtocolOpsSet False True)
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) →
    LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliExtStoresSpqr onExit bug12Pl mainCtx m
      realCrypto.F realPqxdhPrims.K (synProtocolOpsSet False True)
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) →
    (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      AbiCallOk onExit (bug12Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.protocolAddressFmtSym)
        mainCtx
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.protocolAddressFmtSpec
          bug12Pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa
          synProtocolOps.callPhys synProtocolOps.callSlots synProtocolOps.callStack)) →
    ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
      entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
    AbiCallOk onExit (bug12Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.ratchetDecryptSignalSym)
      mainCtx
      (LibsignalBinary.Proofs.Cli.HrmSpecs.ratchetDecryptSignalSpec m
        (BugInjection.Proofs.Computational.SynRatchet.WhisperRefute.mkSynHops
          (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps) (fun sd _ => sd))
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape pa sa) := by
  intro onExit tp hplStart m mainCtx abortTidEnv hproto hs _hfmt_ok
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug12_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrn : mainCtx ⊢ _ := mainCtx_to_loaded bug12_ratchetNarrow_loaded_ok
  have hcode_dec : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded bug12DecryptSignalAtom bug12Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_cc : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded bug12ChainCloneAtom bug12Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_dss : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded dropSessionStructureAtom bug12Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_dch : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded dropChainAtom bug12Pl :=
    Entails.trans hrn (by sep_cancel)
  have hrat_narrow : mainCtx ⊢ RatchetTryDecryptNarrowCtx bug12Pl :=
    Entails.trans hrn (by sep_cancel)
  have hmemcpy := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) bug12FullPlacement hnp
  have hpool : Bug12SmallPool onExit bug12Pl mainCtx m :=
    bug12SmallPool_withFrame
      (bug12SmallPool_of_code bug12FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        bug12FullPlacement.cliAll.hrm.no_veneers bug12FullPlacement.runtime
        hcode_cc hmemcpy (nonProtocol_to_runtime hnp) hm_ctx)
      (cliShaHwStorageInv bug12Pl)
  have hdec_deps : Bug12DecryptDeps onExit bug12Pl mainCtx m :=
    { no_veneers := bug12FullPlacement.cliAll.hrm.no_veneers
      sym_decrypt_signal := by decide
      addr_waker_vt := by decide
      addr_drop_ss := by decide
      runtime := bug12FullPlacement.runtime
      code_dec := hcode_dec
      code_drop_ss := hcode_dss
      code_drop_ch := hcode_dch
      memcpy := hmemcpy
      vt_stores := mainCtx_to_loaded bug12_storesTraitVtables_ok
      rt := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx }
  have htd_addr : bug12Pl.atomAddr bug12TryDecryptAtom.id =
      bug12Pl.atomAddr tryDecryptWithStateAtom.id := by decide
  intro sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
  exact bug12_decrypt_signal_happy_ok m hpool realCrypto.F realPqxdhPrims.K
    (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps)
    (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
    hdec_deps mainCtx_to_maxLogOff hproto.session_state_remote_ik_ok hs evalTryDecryptClean_rik
    (fun sretP stP sP rP smP nP dS dR dSm dTp sd0 sdA sm0 smA sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA hsd hrd hev => by
      rw [htd_addr]
      exact ratchet_try_decrypt_happy_of_narrow m _ bug12FullPlacement.cliAll.hrm (by decide)
        hrat_narrow (nonProtocol_to_runtime hnp) hm_ctx hproto hs
        sretP stP sP rP smP nP dS dR dSm dTp sd0 sdA sm0 smA sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA
        hsd hrd hev)
    (by
      have hm1 : m.mallocStackNeed = 4880 := rfl
      have hm2 : m.freeStackNeed = 1680 := rfl
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetStack,
        BugInjection.Proofs.Computational.SynRatchet.WhisperRefute.synHrmStack,
        LibsignalBinary.Proofs.Cli.MainDeps.hrmStackMax]
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _))

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug12`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug12_parse_ok
  exact syn_recv_binaryRefinementRefuted_set False True
    (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps) (fun sd _ => sd)
    hparse hwf hentry hphdr hphent hphnum hbrk bug12FullPlacement bug12TlsLayout
    (fun hl => bug12_carve_static hparse hl)
    bug12_nonProtocol_loaded_ok bug12_cliStoresDirPut_ok {} {} bug12_protocolCoreSubCtxs_ok bug12_protocolCodecsCore_ok
    bug12_protocolSession_ok bug12_pqxdhCanon_ok bug12_edwardsTorsionFree_ok
    bug12_protocolRatchetPqxdh_ok
    (fun h => False.elim h) bug12_sessionSerialize_ok bug12_findRecvChain_ok
    (fun _ => bug12_ratchetPanicLoc_ok) bug12_protocolCodecs_loaded_ok bug12_writable_ok
    bug12_recv_exec_and_ne
    fun s0 γ lseFlag featWord => bug12_decrypt_signal_main_ok _ s0 γ lseFlag featWord

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug12.DisproofComputational
