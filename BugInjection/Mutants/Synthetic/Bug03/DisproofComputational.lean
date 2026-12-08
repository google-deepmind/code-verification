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
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Cli.Ratchet
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers
import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy
import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner
import BugInjection.Proofs.Computational.SynRatchet.Bug03Carve
import BugInjection.Proofs.Computational.SynRatchet.Bug03TryDecrypt

/-!
# Computational Disproof of `Synthetic/Bug03` (`synthetic-recv-chain-priv-retained`)

Unconditionally proves `BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes`
(`0` `sorry`, standard axioms only) on the stock-linked AArch64 `libsignal-cli` mutant ELF for
`synthetic-recv-chain-priv-retained` (`double_ratchet.rs:306` retains the 32-byte sender private
key in the newly pushed receiver chain instead of clearing it to `vec![]`).

## Proof Structure
1. **Static ELF64 carving (`SynRatchet.Bug03Carve`):** carves `mutantCliElfBytes` against the
   mutant `place-elf` placement `bug03Pl`, discharging `LibsignalCliFullPlacement`,
   `CliNonProtocolLoaded`, clean `Protocol` sub-contexts, `StoresTraitVtablesLoaded`,
   `CoinsCodeCtx`, `bug03TryDecryptAtom`, and `LibsignalCliStaticWritable`.
2. **Patched machine-code contract (`SynRatchet.Bug03TryDecrypt` + `DecryptSignalHappy`):**
   proves `bug03_try_decrypt_happy_ok` for `evalTryDecryptBug03` and lifts it through clean
   `decryptSignalAtom` to `ratchetDecryptSignalSpec` on `bug03Hops`.
3. **Whole-process whisper-`recv` execution (`SynRatchet.MainRecvRunner` + `SpqrRecvGreater`):**
   drives `_start → __init_libc → .init_array → main → .fini_array → exit` on `synRecvInp`
   with zero ML-KEM (`Ordering::Greater` `spqr::recv`) and refutes `CliPqxdhElfCorrect` via
   `WhisperRefute.bug03_recv_exec_and_ne`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Mutants.Synthetic.Bug03.DisproofComputational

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
open LibsignalBinary.Proofs.Protocol.CoreCurve (private_key_serialize_sym_ok)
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
  bug03_recv_exec_and_ne evalTryDecryptBug03 synProtocolOps synRecvInp trExtract_ok_remoteIk
)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  consume_message_key_zero_jump_proto_ok tr_apply_to_session_state_proto_ok
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (
  DecryptHappyDeps decrypt_signal_happy_ok ratchetSmallPool_of_code
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (
  syn_recv_binaryRefinementRefuted
)
open BugInjection.Proofs.Computational.SynRatchet.Bug03Carve (
  bug03FullPlacement bug03LoadedCtx bug03Pl bug03TlsLayout bug03TryDecryptAtom bug03WritableInit
  bug03_carve_static bug03_cliStoresDirPut_ok bug03_edwardsTorsionFree_ok bug03_findRecvChain_ok
  bug03_nonProtocol_loaded_ok bug03_parse_ok bug03_pqxdhCanon_ok
  bug03_protocolCodecsCore_ok bug03_protocolCodecs_loaded_ok bug03_protocolCoreSubCtxs_ok
  bug03_protocolRatchetPqxdh_ok bug03_protocolSession_ok bug03_ratchetNarrow_loaded_ok
  bug03_ratchetPanicLoc_ok bug03_sessionSerialize_ok bug03_setSessionState_ok
  bug03_storesTraitVtables_ok bug03_writable_ok
)
open BugInjection.Proofs.Computational.SynRatchet.Bug03TryDecrypt (
  Bug03TryDecryptDeps bug03_try_decrypt_happy_ok
)

-- Guard against building against any image or ELF other than `synthetic-recv-chain-priv-retained`.
#guard CryptoVerification.BugInjection.mutant == "synthetic-recv-chain-priv-retained"
#guard CryptoVerification.BugInjection.sessionCodeSha256 !=
  CryptoVerification.BugInjection.cleanCodeSha256
#guard CryptoVerification.BugInjection.mutantCliElfSha256 !=
  CryptoVerification.BugInjection.cleanCliElfSha256

private theorem evalTryDecryptBug03_rik :
    ∀ sd sm0 rNm rDv lNm lDv tp pt sd' rik,
      evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
        sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik) →
      sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        sd.remoteIdentityPublic = .ok rik := by
  intro sd sm0 rNm rDv lNm lDv tp pt sd' rik hev
  unfold evalTryDecryptBug03 at hev
  cases hcl : LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K synProtocolOps sd sm0 rNm rDv lNm lDv tp with
  | panic => rw [hcl] at hev; nomatch hev
  | err => rw [hcl] at hev; nomatch hev
  | ok v =>
    rcases v with ⟨pt0, sd0, rik0⟩
    rw [hcl] at hev; dsimp only at hev
    obtain ⟨tr, htr, hrik_tr, hrem_sd0⟩ :=
      LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalTryDecryptWithState_ok_trExtract hcl
    have hdec := trExtract_ok_remoteIk htr
    rw [hrik_tr] at hdec
    split at hev
    · split at hev
      · split at hev
        · injection hev with hEq; rcases Prod.mk.inj hEq with ⟨_, hR⟩
          rcases Prod.mk.inj hR with ⟨hsd', hrik⟩; subst hsd'; subst hrik
          exact ⟨hrem_sd0, hdec⟩
        · injection hev with hEq; rcases Prod.mk.inj hEq with ⟨_, hR⟩
          rcases Prod.mk.inj hR with ⟨hsd', hrik⟩; subst hsd'; subst hrik
          exact ⟨hrem_sd0, hdec⟩
      · injection hev with hEq; rcases Prod.mk.inj hEq with ⟨_, hR⟩
        rcases Prod.mk.inj hR with ⟨hsd', hrik⟩; subst hsd'; subst hrik
        exact ⟨hrem_sd0, hdec⟩
    · injection hev with hEq; rcases Prod.mk.inj hEq with ⟨_, hR⟩
      rcases Prod.mk.inj hR with ⟨hsd', hrik⟩; subst hsd'; subst hrik
      exact ⟨hrem_sd0, hdec⟩

private theorem bug03_decrypt_signal_main_ok
    (Q0 : CryptoVerification.SignalSession.Outcome → Prop)
    (s0 : Arm64.State) (γ : AtomSep.GName) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    let onExit := fun out => ∃ o, Q0 o ∧ CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
      (bug03Pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
    let hplStart := LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full bug03FullPlacement
    let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
      hplStart s0.sp synRecvInp Q0 0x200040#64 9 γ
    let mainCtx := LibsignalBinary.Proofs.Cli.MainExecStartup2.CliMainStartupCtx
      m (bug03LoadedCtx ∗ emp) s0.sp synRecvInp 0x200040#64 0x241ad0#64 tp 9 lseFlag featWord
    let abortTidEnv := LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortTidEnv
      bug03Pl Q0 tp mutantCliBinPtTlsInitBytes
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliExtProtocol onExit bug03Pl mainCtx m
      realCrypto.F realPqxdhPrims.K synProtocolOps
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) →
    LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliExtStoresSpqr onExit bug03Pl mainCtx m
      realCrypto.F realPqxdhPrims.K synProtocolOps
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) →
    (∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
      AbiCallOk onExit (bug03Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.protocolAddressFmtSym)
        mainCtx
        (LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.protocolAddressFmtSpec
          bug03Pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa
          synProtocolOps.callPhys synProtocolOps.callSlots synProtocolOps.callStack)) →
    ∀ sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
      entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa,
    AbiCallOk onExit (bug03Pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsPlacement.ratchetDecryptSignalSym)
      mainCtx
      (LibsignalBinary.Proofs.Cli.HrmSpecs.ratchetDecryptSignalSpec m
        (BugInjection.Proofs.Computational.SynRatchet.WhisperRefute.mkSynHops
          (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd'))
        (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape pa sa) := by
  intro onExit tp hplStart m mainCtx abortTidEnv hproto hs hfmt_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug03FullPlacement.runtime
  have hcf := crypto_full_satisfies bug03FullPlacement.cryptoFull
  have hnp : mainCtx ⊢ _ := mainCtx_to_loaded bug03_nonProtocol_loaded_ok
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hrn : mainCtx ⊢ _ := mainCtx_to_loaded bug03_ratchetNarrow_loaded_ok
  have hcode_dec : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded decryptSignalAtom bug03Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_cc : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded chainCloneAtom bug03Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_dss : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded dropSessionStructureAtom bug03Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_dch : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded dropChainAtom bug03Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcoins_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.Coins.CoinsCodeCtx bug03Pl :=
    Entails.trans hrn (by sep_cancel)
  have hcode_td : mainCtx ⊢ AtomSep.ObjLink.CodeAtomLoaded bug03TryDecryptAtom bug03Pl :=
    Entails.trans hrn (by sep_cancel)
  have hmemcpy := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) bug03FullPlacement hnp
  have hmemset := cli_memset_uninit_of_nonProtocol (onExit := onExit) bug03FullPlacement hnp
  have hsha := cli_sha256_compress_of_nonProtocol bug03FullPlacement synRecvInp Q0 s0.sp γ hnp hm_ctx
  have hbb := AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (hcf.curve25519.subtle_black_box_u8_ok (onExit := onExit)
      (Entails.trans (nonProtocol_to_cryptoFull hnp) (cryptoFullLoadedCtx_curve25519 bug03Pl)))
  have hpool : LibsignalBinary.Proofs.Cli.Ratchet.RatchetSmallPool onExit bug03Pl mainCtx m :=
    ratchetSmallPool_withFrame
      (ratchetSmallPool_of_code bug03FullPlacement.mallocng _ _ _ _ _ 0#8 γ
        bug03FullPlacement.cliAll.hrm.no_veneers bug03FullPlacement.runtime
        hcode_cc hmemcpy (nonProtocol_to_runtime hnp) hm_ctx)
      (cliShaHwStorageInv bug03Pl)
  have hdec_deps : DecryptHappyDeps onExit bug03Pl mainCtx m :=
    { no_veneers := bug03FullPlacement.cliAll.hrm.no_veneers
      sym_decrypt_signal := bug03FullPlacement.cliAll.hrm.sym_decrypt_signal
      runtime := bug03FullPlacement.runtime
      code_dec := hcode_dec
      code_drop_ss := hcode_dss
      code_drop_ch := hcode_dch
      memcpy := hmemcpy
      vt_stores := mainCtx_to_loaded bug03_storesTraitVtables_ok
      rt := nonProtocol_to_runtime hnp
      m_ctx := hm_ctx }
  have htd_deps : Bug03TryDecryptDeps onExit bug03Pl mainCtx m
      (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) :=
    { no_veneers := bug03FullPlacement.cliAll.hrm.no_veneers bug03TryDecryptAtom.id
      vt_fmt := by decide
      code_td := hcode_td
      rt_pl := bug03FullPlacement.runtime
      coins_pl := bug03FullPlacement.cliAll.hrm.coins
      rt_ctx := nonProtocol_to_runtime hnp
      coins_ctx := hcoins_ctx
      m_ctx := hm_ctx
      memcpy := hmemcpy
      priv_ser := fun sretP skP dq sk pa sa =>
        private_key_serialize_sym_ok _ sretP skP dq sk pa sa
          bug03FullPlacement.protocolFull.core hrt
          (mainCtx_to_loaded bug03_protocolCoreSubCtxs_ok.core)
          (nonProtocol_to_runtime hnp) hm_ctx
      consume_mk_proto := fun sretP rsP ekP ckP addrP dqEk dqAddr rs rcChs ek ck mt addr ci ch0 pa sa sn hsn =>
        consume_message_key_zero_jump_proto_ok _ realCrypto.F sretP rsP ekP ckP addrP dqEk dqAddr
          rs rcChs ek ck mt addr ci ch0 pa sa sn
          bug03FullPlacement.protocolFull.core
          (mainCtx_to_loaded bug03_protocolCoreSubCtxs_ok.core)
          (mainCtx_to_loaded bug03_protocolCoreSubCtxs_ok.crypto)
          (mainCtx_to_loaded bug03_findRecvChain_ok)
          (mainCtx_to_loaded bug03_protocolRatchetPqxdh_ok)
          (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
          mainCtx_to_maxLogOff (nonProtocol_to_runtime hnp) hm_ctx
          hsha hbb hmemset (by decide) (by decide) hsn
      tr_apply_proto := fun trP stP tr rcChs sd sc pa sa pn sn stkn hpn hsn hstkn =>
        tr_apply_to_session_state_proto_ok _ trP stP tr rcChs sd sc pa sa pn sn stkn
          bug03FullPlacement.protocolFull.core hrt
          (mainCtx_to_loaded bug03_protocolCoreSubCtxs_ok.core)
          (mainCtx_to_loaded bug03_protocolCoreSubCtxs_ok.session)
          (mainCtx_to_loaded bug03_protocolRatchetPqxdh_ok)
          (mainCtx_to_loaded bug03_protocolCoreSubCtxs_ok.allocDrop)
          (nonProtocol_to_runtime hnp) hm_ctx hpn hsn hstkn
      pext := hproto
      fmt_ok := hfmt_ok }
  have htd_addr : bug03Pl.atomAddr tryDecryptWithStateAtom.id =
      bug03Pl.atomAddr bug03TryDecryptAtom.id := by decide
  intro sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
  exact decrypt_signal_happy_ok m hpool realCrypto.F realPqxdhPrims.K
    (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps)
    (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortRunEnv abortTidEnv)
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr dqSm dqR dqL dqFs dqTape
    entries sm smAddrs rName rDev lName lDev chIdOwn chIdPeers chSess tape pa sa
    hdec_deps hproto hs evalTryDecryptBug03_rik
    (fun sretP stP sP rP smP nP dS dR dSm dTp sd0 sdA sm0 smA sNm sDv32 sDv rNm rDv32 rDv tp pt rik pA sA hsd hrd hev => by
      rw [htd_addr]
      exact bug03_try_decrypt_happy_ok m _ htd_deps sretP stP sP rP smP nP dS dR dSm dTp sd0 sdA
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
(`BinaryRefinementRefuted`) on `Synthetic/Bug03`'s stock-linked mutant ELF. -/
theorem disproof : BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug03_parse_ok
  exact syn_recv_binaryRefinementRefuted
    (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')
    hparse hwf hentry hphdr hphent hphnum hbrk bug03FullPlacement bug03TlsLayout
    (fun hl => bug03_carve_static hparse hl)
    bug03_nonProtocol_loaded_ok bug03_cliStoresDirPut_ok {} {} bug03_protocolCoreSubCtxs_ok bug03_protocolCodecsCore_ok
    bug03_protocolSession_ok bug03_pqxdhCanon_ok bug03_edwardsTorsionFree_ok
    bug03_protocolRatchetPqxdh_ok
    bug03_setSessionState_ok bug03_sessionSerialize_ok bug03_findRecvChain_ok
    bug03_ratchetPanicLoc_ok bug03_protocolCodecs_loaded_ok bug03_writable_ok bug03_recv_exec_and_ne
    fun s0 γ lseFlag featWord => bug03_decrypt_signal_main_ok _ s0 γ lseFlag featWord

-- Name-resolution check: `disproof` has the fully qualified target type.
example : BugInjection.Computational.BinaryRefinementRefuted
    CryptoVerification.BugInjection.mutantCliElfBytes := disproof

#print axioms disproof

end BugInjection.Mutants.Synthetic.Bug03.DisproofComputational
