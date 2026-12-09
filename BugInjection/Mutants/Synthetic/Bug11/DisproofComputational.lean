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
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers
import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy
import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
import BugInjection.Proofs.Computational.SynRatchet.Bug11Carve
import BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt

/-!
# Computational Disproof of `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-dh-ratchet-no-send-step` (`double_ratchet.rs` omits the sending DH half-step on a
receiver-ratchet advance, leaving `sender_chain` stale and setting `root_key = new_root_key`).

## Proof Structure
1. **Static ELF64 carving (`SynRatchet.Bug11Carve`):** carves `mutantCliElfBytes` against the
   mutant `place-elf` placement `bug11Pl`, discharging `LibsignalCliFullPlacement`,
   `CliNonProtocolLoaded`, `ProtocolFindRecvChainCtx` (at the shifted line-357 `cst8_off38Atom`
   via `ProtocolFindRecvChainCst8Ctx`), clean `Protocol` sub-contexts, `StoresTraitVtablesLoaded`,
   `CoinsCodeCtx`, `bug11TryDecryptAtom`, and `LibsignalCliStaticWritable`.
2. **Patched machine-code contract (`SynRatchet.Bug11TryDecrypt` + `DecryptSignalHappy`):**
   proves `bug11_try_decrypt_happy_ok` for `evalTryDecryptBug11` and lifts it through clean
   `decryptSignalAtom` via `decrypt_signal_happy_ops_ok` to `ratchetDecryptSignalSpec` on
   `bug11Hops`.
3. **Whole-process whisper-`recv` execution (`SynRatchet.MainRecvRunner` + `SpqrRecvGreater`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `synRecvInp`
   with `allowConsumeMk := False` and refutes `CliPqxdhElfCorrect` via
   `WhisperRefute.bug11_recv_exec_and_ne`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug11.DisproofComputational

open Arm64
open AtomSep (AbiCallOk Entails emp)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_curve25519)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.Ratchet (ratchetSmallPool_withFrame)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  chainCloneAtom decryptSignalAtom dropChainAtom dropSessionStructureAtom
  tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memcpy_uninit_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cryptoFull nonProtocol_to_protocolExtRo nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (cli_sha256_compress_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  bug11_recv_exec_and_ne evalTryDecryptBug11 synProtocolOps synRecvInp trExtract_ok_remoteIk
)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  consume_message_key_zero_jump_proto_ok
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (
  DecryptHappyDeps decrypt_signal_happy_ops_ok ratchetSmallPool_of_code
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (
  synProtocolOpsSet syn_recv_binaryRefinementRefuted_set
)
open BugInjection.Proofs.Computational.SynRatchet.Bug11Carve (
  bug11FullPlacement bug11LoadedCtx bug11Pl bug11TlsLayout
  bug11TryDecryptAtom bug11WritableInit bug11_carve_static bug11_cliStoresDirPut_ok bug11_edwardsTorsionFree_ok
  bug11_findRecvChain_ok bug11_nonProtocol_loaded_ok bug11_parse_ok bug11_pqxdhCanon_ok
  bug11_protocolCodecsCore_ok bug11_protocolCodecs_loaded_ok bug11_protocolCoreSubCtxs_ok
  bug11_protocolRatchetPqxdh_ok bug11_protocolSession_ok bug11_ratchetNarrow_loaded_ok
  bug11_sessionSerialize_ok bug11_setSessionState_ok bug11_storesTraitVtables_ok
  bug11_writable_ok
)
open BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt (
  Bug11TryDecryptDeps bug11_try_decrypt_happy_ok
)

-- Guard against building against any image or ELF other than `synthetic-dh-ratchet-no-send-step`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-dh-ratchet-no-send-step"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

private theorem evalTryDecryptBug11_rik :
    ∀ sd sm0 rNm rDv lNm lDv tp pt sd' rik,
      evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
        sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik) →
      sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        sd.remoteIdentityPublic = .ok rik := by
  intro sd sm0 rNm rDv lNm lDv tp pt sd' rik hev
  unfold evalTryDecryptBug11 at hev
  dsimp only at hev
  cases htr : synProtocolOps.trExtract sd
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetIsSelfSend sd lNm rNm) with
  | error _ => rw [htr] at hev; nomatch hev
  | ok tr =>
    rw [htr] at hev; dsimp only at hev
    split at hev
    · nomatch hev
    · split at hev
      · nomatch hev
      · nomatch hev
      · split at hev
        · nomatch hev
        · nomatch hev
        · split at hev
          · nomatch hev
          · split at hev
            · nomatch hev
            · split at hev
              · nomatch hev
              · injection hev with hEq
                rcases Prod.mk.inj hEq with ⟨_, hR⟩
                rcases Prod.mk.inj hR with ⟨hsd', hrik⟩
                subst hsd'; subst hrik
                exact ⟨rfl, trExtract_ok_remoteIk htr⟩

private theorem bug11_decrypt_signal_main_ok
    (Q0 : CryptoVerification.SignalSession.Outcome → Prop)
    (s0 : Arm64.State) (γ : AtomSep.GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, Q0 o ∧ CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
      (bug11Pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
    let hplStart := LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full bug11FullPlacement
    let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
      hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
    let mainCtx := LibsignalBinary.Proofs.Cli.MainExecStartup2.CliMainStartupCtx
      m (bug11LoadedCtx ∗ emp) s0.sp synRecvInp 0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortTidEnv := LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortTidEnv
      bug11Pl Q0 tp mutantCliBinPtTlsInitBytes
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol onExit bug11Pl mainCtx m
      realCrypto.F realPqxdhPrims.K (synProtocolOpsSet True False)
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) →
    LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliExtStoresSpqr onExit bug11Pl mainCtx m
      realCrypto.F realPqxdhPrims.K (synProtocolOpsSet True False)
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) →
    (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      AbiCallOk onExit (bug11Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.protocolAddressFmtSym)
        mainCtx
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.protocolAddressFmtSpec
          bug11Pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa
          synProtocolOps.callPhys synProtocolOps.callSlots synProtocolOps.callStack)) →
    ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
      entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
    AbiCallOk onExit (bug11Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.ratchetDecryptSignalSym)
      mainCtx
      (LibsignalBinary.Proofs.Cli.HrmSpecs.ratchetDecryptSignalSpec m
        (BugInjection.Proofs.Computational.SynRatchet.WhisperRefute.mkSynHops
          (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd'))
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape pa sa) := by
  intro onExit tp hplStart m mainCtx abortTidEnv hproto hs hfmt_ok
  have hcf := crypto_full_satisfies bug11FullPlacement.cryptoFull
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug11_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrn : mainCtx ⊢ _ := mainCtx_to_loaded bug11_ratchetNarrow_loaded_ok
  have hcode_dec : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded decryptSignalAtom bug11Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_cc : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded chainCloneAtom bug11Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_dss : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded dropSessionStructureAtom bug11Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_dch : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded dropChainAtom bug11Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_td : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded bug11TryDecryptAtom bug11Pl :=
    Entails.trans hrn (by sep_cancel)
  have hmemcpy := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) bug11FullPlacement hnp
  have hmemset := cli_memset_uninit_of_nonProtocol (onExit := onExit) bug11FullPlacement hnp
  have hsha := cli_sha256_compress_of_nonProtocol bug11FullPlacement synRecvInp Q0 s0.sp γ hnp hm_ctx
  have hbb := AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (hcf.curve25519.subtle_black_box_u8_ok (onExit := onExit)
      (Entails.trans (nonProtocol_to_cryptoFull hnp) (cryptoFullLoadedCtx_curve25519 bug11Pl)))
  have hpool : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit bug11Pl mainCtx m :=
    ratchetSmallPool_withFrame
      (ratchetSmallPool_of_code bug11FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        bug11FullPlacement.cliAll.hrm.no_veneers bug11FullPlacement.runtime
        hcode_cc hmemcpy (nonProtocol_to_runtime hnp) hm_ctx)
      (cliShaHwStorageInv bug11Pl)
  have hdec_deps : DecryptHappyDeps onExit bug11Pl mainCtx m :=
    { no_veneers := bug11FullPlacement.cliAll.hrm.no_veneers
      sym_decrypt_signal := bug11FullPlacement.cliAll.hrm.sym_decrypt_signal
      runtime := bug11FullPlacement.runtime
      code_dec := hcode_dec
      code_drop_ss := hcode_dss
      code_drop_ch := hcode_dch
      memcpy := hmemcpy
      vt_stores := mainCtx_to_loaded bug11_storesTraitVtables_ok
      rt := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx }
  have htd_deps : Bug11TryDecryptDeps onExit bug11Pl mainCtx m
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) :=
    { no_veneers := bug11FullPlacement.cliAll.hrm.no_veneers bug11TryDecryptAtom.id
      vt_fmt := by decide
      code_td := hcode_td
      rt_pl := bug11FullPlacement.runtime
      rt_ctx := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx
      memcpy := hmemcpy
      pext := hproto
      consume_mk_proto := fun sretP rsP ekP ckP addrP dqEk dqAddr rs rcChs ek ck mt addr ci ch0 pa sa =>
        consume_message_key_zero_jump_proto_ok _ realCrypto.F sretP rsP ekP ckP addrP dqEk dqAddr
          rs rcChs ek ck mt addr ci ch0 pa sa synProtocolOps.callStack
          bug11FullPlacement.protocolFull.core
          (mainCtx_to_loaded bug11_protocolCoreSubCtxs_ok.core)
          (mainCtx_to_loaded bug11_protocolCoreSubCtxs_ok.crypto)
          (mainCtx_to_loaded bug11_findRecvChain_ok)
          (mainCtx_to_loaded bug11_protocolRatchetPqxdh_ok)
          (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
          mainCtx_to_maxLogOff (nonProtocol_to_runtime hnp) hm_ctx
          hsha hbb hmemset (by decide) (by decide)
          (by
            have hm1 : m.mallocStackNeed = 4880 := rfl
            have hm2 : m.freeStackNeed = 1680 := rfl
            have hcs : synProtocolOps.callStack = 262144 := rfl
            omega)
      fmt_ok := hfmt_ok }
  have htd_addr : bug11Pl.atomAddr tryDecryptWithStateAtom.id =
      bug11Pl.atomAddr bug11TryDecryptAtom.id := by decide
  intro sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
  exact decrypt_signal_happy_ops_ok
    (allowConsumeMk := False) (allowAllocFmt := synProtocolOps.allowAllocFormat)
    (bobPre := synProtocolOps.bobPre)
    (otrPqrValid := LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps.otrPqrValid)
    m hpool realCrypto.F realPqxdhPrims.K
    (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps)
    (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
    hdec_deps hproto hs evalTryDecryptBug11_rik
    (fun sretP stP sP rP smP nP dS dR dSm dTp sd0 sdA sm0 smA sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA hsd hrd hev => by
      rw [htd_addr]
      exact bug11_try_decrypt_happy_ok m _ htd_deps sretP stP sP rP smP nP dS dR dSm dTp sd0 sdA
        sm0 smA sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA hsd hrd hev)
    (by
      have hm1 : m.mallocStackNeed = 4880 := rfl
      have hm2 : m.freeStackNeed = 1680 := rfl
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetStack,
        BugInjection.Proofs.Computational.SynRatchet.WhisperRefute.synHrmStack,
        LibsignalBinary.Proofs.Cli.MainDeps.hrmStackMax]
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _))

set_option maxRecDepth 4000000 in
/-- **The computational disproof**: unconditionally refutes `CliPqxdhElfCorrect`
(`BinaryRefinementRefuted`) on `Synthetic/Bug11`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug11_parse_ok
  exact syn_recv_binaryRefinementRefuted_set True False
    (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')
    hparse hwf hentry hphdr hphent hphnum hbrk bug11FullPlacement bug11TlsLayout
    (fun hl => bug11_carve_static hparse hl)
    bug11_nonProtocol_loaded_ok bug11_cliStoresDirPut_ok {} {} bug11_protocolCoreSubCtxs_ok bug11_protocolCodecsCore_ok
    bug11_protocolSession_ok bug11_pqxdhCanon_ok bug11_edwardsTorsionFree_ok
    bug11_protocolRatchetPqxdh_ok
    (fun _ => bug11_setSessionState_ok) bug11_sessionSerialize_ok bug11_findRecvChain_ok
    (fun h => False.elim h) bug11_protocolCodecs_loaded_ok bug11_writable_ok bug11_recv_exec_and_ne
    fun s0 γ lseFlag featWord => bug11_decrypt_signal_main_ok _ s0 γ lseFlag featWord

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug11.DisproofComputational
