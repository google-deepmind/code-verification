/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.SynSkipKey.RecvRefute
public import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
public import BugInjection.Proofs.Computational.SynSkipKey.SpqrGreaterCert
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Spec
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3

/-!
# Shared Whisper-`recv` Whole-Process Disproof Driver (`SynSkipKey.RecvMainHelper`)

Image-free reusable bridge shared by `Synthetic/Bug08` and `Synthetic/Bug15`:
1. `mutantCliStartupPlacement_of_full`: projects `MutantCliStartupPlacement` from
   `LibsignalCliFullPlacement`.
2. `cli_spqr_recv_greater_of_nonProtocol` & `cli_spqr_recv_greater_panic_impossible`:
   turnkey `Ordering::Greater` `spqr::recv` and vacuous panic contracts from
   `CliNonProtocolLoaded` (zero ML-KEM decaps or `SampleNttExcuseCtx`).
3. `vacuous_cliHrm_init_ok`, `vacuous_cliHrm_decPrekey_ok`, `vacuous_cliHrm_enc_ok`:
   1-step `abiCallOk_of_pre_false` discharges for unused HRM operations on whisper-`recv`
   witnesses (`initDom/decPrekeyDom/encDom = False`).
4. `cli_recv_whisper_refute_of_main`: wires `_start → __init_libc → .init_array → main →
   .fini_array → exit` via `cli_mutant_runsTo_of_main_gib2`, `MainExec.cli_exec_main_ok`,
   `MainRun.cli_run_ok`, and `RecvRefute.binaryRefinementRefuted_of_recv_whisper_ne` into
   unconditional `BinaryRefinementRefuted bytes`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper

open Arm64
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome STACK_BASE_MIN bytesOfString initFsState)
open AtomSep (
  AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp StackBelow
  emp fsEntries memPool ptsToUninit regsOwn stderrStream stdoutStream VaGranularity
  false_elim pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_elim_left sepConj_emp sepConj_mono sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.LibsignalSpqrV1 (recv spqrDeps spqrHkdfWith)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  cliProcessInputs fsView partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliFullPlacement LibsignalCliStaticWritable
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv parseCliAddress)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  handshakeInitiateSym handshakeDecryptPrekeySym ratchetEncryptSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrRecvSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges
  handshakeDecryptPrekeySpec handshakeInitiateSpec ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  CliMainRunLeafDeps cliRunDom cliRunEval cliRunPhys cliRunSlots cliRunStack
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps coinsPathBytes commitStoresEntries mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap
  transparentArgvPairs_cliInputs0_length transparentArgvPairs_cliInputs0_snd
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortRunEnv CliAbortTidEnv CliMainSpatialPre CliMainStartupCtx
  cliAbortTidEnv_to_runEnv
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainBridge2 (validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre pqCmd_argv_valid_for
  pqInputs_dirs_loadable pqInputsFor_coins_entry pqInputsFor_files_loadable
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
  cli_memmove_of_nonProtocol cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol
  nonProtocol_to_calloc_allzerop nonProtocol_to_cliAll nonProtocol_to_core
  nonProtocol_to_runtime nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull
  nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_sha256_compress_spqr_ok)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement cliAllLoadedCtx_to_mutantStartupCli
  cli_mutant_runsTo_of_main_gib2
)
open BugInjection.Proofs.Computational.SynSkipKey.RecvRefute (
  binaryRefinementRefuted_of_recv_whisper_ne
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  spqrMsgGreater spqrRecv_state1_greater spqrState1 stdin_cap_eq
)
open BugInjection.Proofs.Computational.SynSkipKey.SpqrGreaterCert (
  cli_spqr_recv_greater_pool_ok
)

/-! ## 1. Placement & `Ordering::Greater` `spqr::recv` Helpers -/

/-- Projects `MutantCliStartupPlacement` from `LibsignalCliFullPlacement`. -/
theorem mutantCliStartupPlacement_of_full {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr) :
    MutantCliStartupPlacement pl entryAddr :=
  let hplStart := cliStartupPlacement_of_full hfull
  { startup := hfull.startup, mallocng := hfull.mallocng, cliAll := hplStart.cliAll,
    entry_eq := hfull.entry_eq, entry_ge_mmap_min := hfull.entry_ge_mmap_min,
    reg_frame_zero := hfull.reg_frame_zero, cxa_fin_zero := hfull.cxa_fin_zero,
    dereg_frame_zero := hfull.dereg_frame_zero,
    init_arr0 := hfull.init_arr0, init_arr1 := hfull.init_arr1,
    init_arr2 := hfull.init_arr2, fini_arr0 := hfull.fini_arr0,
    sym_errno := hplStart.sym_errno, sym_getauxval := hplStart.sym_getauxval,
    ven_getauxval_errno := hplStart.ven_getauxval_errno, sym_memset := hplStart.sym_memset }

/-- Turnkey `.gib2` `spqrRecvSpec` contract for the singleton `Ordering::Greater` witness
`(spqrState1 pqr0, spqrMsgGreater)` directly from `CliNonProtocolLoaded`. -/
theorem cli_spqr_recv_greater_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (pqr0 : BitVec 256)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
        (fun st msg => st = spqrState1 pqr0 ∧ msg = spqrMsgGreater)
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots
        cliProtocolOps.callStack) :=
  let ⟨hcalloc, hallzerop⟩ := nonProtocol_to_calloc_allzerop hstat
  cli_spqr_recv_greater_pool_ok hfull i Q sp0 γ pqr0
    (nonProtocol_to_runtime hstat) (nonProtocol_to_spqrFull hstat)
    (nonProtocol_to_spqrExtRo hstat) (nonProtocol_to_wire hstat)
    hcalloc hallzerop hm
    (cli_sha256_compress_spqr_ok hfull i Q sp0 γ hstat hm)
    (cli_memset_of_nonProtocol hfull hstat)
    (cli_memset_uninit_of_nonProtocol hfull hstat)
    (cli_memmove_of_nonProtocol hfull hstat .full)
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

/-- On the singleton `Ordering::Greater` witness `(spqrState1 pqr0, spqrMsgGreater)`,
`spqr::recv` always returns `.ok`, so `spqr_recv_panic` is vacuously impossible. -/
theorem cli_spqr_recv_greater_panic_impossible {P : Prop} {pops : CliProtocolModelOps}
    (pqr0 : BitVec 256)
    (hterm_eq : pops.spqrRecvTerminates =
      fun st msg => st = spqrState1 pqr0 ∧ msg = spqrMsgGreater)
    {stBs msgBs : List (BitVec 8)}
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true)
    (hterm : pops.spqrRecvTerminates stBs msgBs) : P := by
  rw [hterm_eq] at hterm
  rcases hterm with ⟨rfl, rfl⟩
  rw [spqrRecv_state1_greater pqr0] at hpan
  cases hpan

/-! ## 2. Vacuous HRM Discharges for Whisper-`recv`-Only Witnesses -/

/-- Vacuous `handshake::initiate` discharge when `hops.initDom` is identically `False`. -/
theorem vacuous_cliHrm_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e rn rd ln ld c1 c2 c3 b tp, ¬ hops.initDom e rn rd ln ld c1 c2 c3 b tp)
    (sr rp lp sp ip bp np : BitVec 64) (dr dl db df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 : DirChanges)
    (b : LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeyBundleData)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sr rp lp sp ip bp np
        dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 b tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hdom, _, _⟩ => pure_intro (hF _ _ _ _ _ _ _ _ _ _ hdom))

/-- Vacuous `handshake::decrypt_prekey` discharge when `hops.decPrekeyDom` is `False`. -/
theorem vacuous_cliHrm_decPrekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      ¬ hops.decPrekeyDom e pm rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (sr cp rp lp sp ip op spp kp np : BitVec 64) (dc dr dl dspk df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (ia : Option (List (BitVec 8))) (rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 c4 c5 c6 c7 : DirChanges)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sr cp rp lp sp ip op spp kp np
        dc dr dl dspk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hdom, _, _⟩ =>
        pure_intro (hF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom))

/-- Vacuous `ratchet::encrypt` discharge when `hops.encDom` is identically `False`. -/
theorem vacuous_cliHrm_enc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} {m : MallocngIface onExit pl} {hops : CliHrmModelOps}
    (hF : ∀ e pt rn rd ln ld c1 c2 c3 tp, ¬ hops.encDom e pt rn rd ln ld c1 c2 c3 tp)
    (sr pp rp lp sp ip np : BitVec 64) (dp dr dl df dt dsp : Dfrac)
    (ent : FsPath → Option FsEntry) (pt rn : List (BitVec 8)) (rd : BitVec 8)
    (ln : List (BitVec 8)) (ld : BitVec 8) (c1 c2 c3 : DirChanges)
    (tp : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
      (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np
        dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa) :=
  LibsignalBinary.Proofs.Cli.Stores1.abiCallOk_of_pre_false fun _ =>
    (sepConj_elim_left _ _).trans
      (pure_elim fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, hdom, _, _⟩ => pure_intro (hF _ _ _ _ _ _ _ _ _ _ hdom))

/-! ## 3. Shared Whisper-`recv` Whole-Process Refutation Bridge -/

private theorem list_getElem_congr {α : Type} {l1 l2 : List α} (h : l1 = l2) (k : Nat)
    (hk1 : k < l1.length) (hk2 : k < l2.length) : l1[k] = l2[k] := by
  subst h; rfl

/-- Unconditionally proves `BinaryRefinementRefuted bytes` from a single whisper `recv`
witness (`pqRecvInputs realPEParams st (wireWhisper :: body) rc`) plus per-startup
`CliExtProtocol`, `CliMainRunLeafDeps`, and `CliHrmContracts` proofs. -/
theorem cli_recv_whisper_refute_of_main {bytes : List (BitVec 8)}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hparse : ∃ img : ElfImage,
      ElfImage.parse bytes = Except.ok img ∧ img.WellFormed = true ∧
      img.entry = entryAddr ∧ img.phdrVaddr = phdrAddr ∧ img.phent = 56 ∧
      img.phnum = phnum ∧ img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hcarve : ∀ {img : ElfImage} {inputs : ProcessInputs} {s0 : State},
      ElfImage.parse bytes = Except.ok img → ElfImage.loadState img inputs = Except.ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hnonProto : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (st : PqParty) (hparty : st.party = .A) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (hCap : (wireWhisper :: body).length ≤ stdinCapBytes)
    (rc : BitVec 256)
    (pops : CliProtocolModelOps) (hops : CliHrmModelOps) (hrmStk : Nat)
    (hhrmStk : hops.hrmStack = hrmStk)
    (hmain_phys : LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
      (cliRunPhys pops hops) (wireWhisper :: body).length ≤ 2 ^ 30)
    (hmain_slots : LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
      (cliRunSlots pops hops) (wireWhisper :: body).length ≤ 130800)
    (hmain_stack : 143152 + pops.callStack + hrmStk ≤ 6283264)
    (hpre_ne :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let cmd := Cmd.recv (partyAddress .B)
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
        (keyToBytes32 rc) (wireWhisper :: body) ∧
      cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wireWhisper :: body) ≠
        pqxdhExpectedOutcome realPEParams inp (pqRecvWhisperModel realPEParams st body rc))
    (hdeps_mk :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let oBug := cliExecEval (cliRunEval hops) (Cmd.recv (partyAddress .B)) fs0
        (keyToBytes32 rc) (wireWhisper :: body)
      let Q0 : Outcome → Prop := (· = oBug)
      let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      ∀ (s0 : State) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64),
        let m := cliMkMallocngGib2 hplStart s0.sp inp Q0 phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp
          phdrAddr entryAddr tp phnum lseFlag featWord
        let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          (LibsignalBinary.Proofs.Cli.MainExecStartup2.CliAbortPre abortTidEnv) ∧
        CliMainRunLeafDeps onExit pl mainCtx m ∧
        CliHrmContracts onExit pl mainCtx m hops (CliAbortRunEnv abortTidEnv))
    (htfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (htfEval : pops.signalMsgTryFromEval =
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hpksm : pops.allowPksmTryFrom := by trivial) :
    BugInjection.Computational.BinaryRefinementRefuted bytes := by
  obtain ⟨elf, hparse_ok, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := hparse
  let inp : Inputs := pqRecvInputs realPEParams st (wireWhisper :: body) rc
  let cmd : Cmd := .recv (partyAddress .B)
  let fs0 := initFsState (cliProcessInputs inp)
  let oBug : Outcome := cliExecEval (cliRunEval hops) cmd fs0
    (keyToBytes32 rc) (wireWhisper :: body)
  obtain ⟨hpre_exec, hne_out⟩ := hpre_ne
  have hinp_eq : inp = CryptoVerification.SignalSession.pqInputs realPEParams st cmd []
      (keyToBytes32 rc) (wireWhisper :: body) := by
    unfold inp pqRecvInputs; rw [hparty]; rfl
  have hinp_argv : inp.argv = cmd.argv := by rw [hinp_eq]; rfl
  have hpair := validAddressPair_partyAddress
  have hvB := validCliAddress_of_pair hpair .B
  obtain ⟨hascii, hfit, hparse_addr⟩ := pqCmd_argv_valid_for hvB cmd (Or.inr (Or.inr rfl))
  have hascii_inp : ∀ a ∈ inp.argv, CryptoVerification.SignalSession.PrintableAsciiArg a := by
    rw [hinp_argv]; exact hascii
  have hfit_inp : CryptoVerification.SignalSession.ArgvFitsInitialStack inp.argv := by
    rw [hinp_argv]; exact hfit
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hDom
  have hdirs : ∀ d ∈ inp.dirs, CryptoVerification.SignalSession.LoadablePath d := by
    rw [hinp_eq]
    exact pqInputs_dirs_loadable realPEParams st cmd [] (keyToBytes32 rc) (wireWhisper :: body)
      (by intro _ h; cases h)
  have hfiles : ∀ f ∈ inp.files,
      LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams st (wireWhisper :: body) rc
    change ∀ f ∈ (pqRecvInputs realPEParams st (wireWhisper :: body) rc).files, _
    rw [← hEq]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor
    rw [hparty]
    exact pqInputsFor_files_loadable hpair hdomFor cmd (by intro _ h; cases h)
      (by simp [keyToBytes32]) (wireWhisper :: body)
  have hcoins_ent : fs0.entries
      (Arm64.normalizePath (AtomSep.cStringOfBytes coinsPathBytes)) =
      some (.file (keyToBytes32 rc)) := by
    have hEq := pqRecvInputsFor_partyAddress realPEParams st (wireWhisper :: body) rc
    dsimp only [fs0, inp]; rw [← hEq]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor
    rw [hparty]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd (extra := [])
      (by intro _ h; cases h) (keyToBytes32 rc) (wireWhisper :: body)
  let rName := bytesOfString (partyAddress .B).name
  let rDev := BitVec.ofNat 8 (partyAddress .B).device
  let v : LibsignalBinary.Proofs.Cli.MainExec.ValidCliArgv := .recv (partyAddress .B).text
  have hparse_v : parseCliAddress uuidTryParse v.addrBytes = some (rName, rDev) := hparse_addr
  let t : List (BitVec 8) × (FsPath → Option FsEntry) × Bool :=
    match cliRunEval hops fs0.entries (.recv rName rDev) {}
        (wireWhisper :: body) (keyToBytes32 rc) with
    | .panic => ([], fs0.entries, true)
    | .err => ([], fs0.entries, false)
    | .ok (st', out) => (out, commitStoresEntries fs0.entries st', false)
  let hplStart := cliStartupPlacement_of_full hfull
  let hplMut := mutantCliStartupPlacement_of_full hfull
  have hrt : RuntimeSatisfiesModule pl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies hfull.runtime
  have hrun_res := cli_mutant_runsTo_of_main_gib2 (elf := elf) (i := inp) (o := oBug)
    (finalOut := t.1) (finalEntries := t.2.1) hplMut htls hwf hentry hphdr hphent hphnum
    hbrk hascii_inp hfit_inp hdirs hfiles (fun _ hl => hcarve hparse_ok hl)
    (nonProtocol_to_core hnonProto)
    (Entails.trans (nonProtocol_to_cliAll hnonProto) cliAllLoadedCtx_to_mutantStartupCli)
    hwritable fun s0 hload γ lseFlag featWord _hnz => ?_
  · exact binaryRefinementRefuted_of_recv_whisper_ne hparse_ok st hDom body hCap rc
      hrun_res.2 hne_out
  · let Q0 : Outcome → Prop := (· = oBug)
    let onExit := fun out => ∃ o, Q0 o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 hplStart s0.sp inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp
      phdrAddr entryAddr tp phnum lseFlag featWord
    let abortEnv := CliAbortEnv pl tp tdataBytes
    let abortTidEnv := CliAbortTidEnv pl Q0 tp tdataBytes
    have hload_proj : mainCtx ⊢ LoadedCtx := by
      dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hnp : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
      Entails.trans hload_proj hnonProto
    have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := nonProtocol_to_cliAll hnp
    have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    obtain ⟨hproto, hleaf, hrm⟩ := hdeps_mk s0 γ lseFlag featWord
    have hmain_deps : MainCalleeDeps onExit pl mainCtx m
        (LibsignalBinary.Proofs.Cli.MainExec.BoundedRunDom (cliRunDom hops))
        (cliRunEval hops) (cliRunPhys pops hops)
        (cliRunSlots pops hops) (cliRunStack m pops hops)
        (CliAbortRunEnv abortTidEnv) :=
      { placement := hplStart.cliAll, loadedCtx := hcli_ctx,
        mainCode := Entails.trans (nonProtocol_to_core hnp)
          (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
        runtime := hrt,
        runtimeCtx := nonProtocol_to_runtime hnp, mallocCtx := hm_ctx,
        address_ok := hleaf.cli_address_ok,
        run_ok := fun sr cp sp ip np di df dt ent c st' inB tp' pa sa =>
          LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m pops hops hproto hleaf hrm
            hplStart.cliAll hcli_ctx (nonProtocol_to_runtime hnp) hm_ctx
            sr cp sp ip np di df dt ent c st' inB tp' pa sa htfDom htfEval hpksm }
    let pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentArgvPairs (cliInputs0 inp)
    have hcap_coins : (keyToBytes32 rc).length ≤ FILE_CAP := by
      simp [keyToBytes32, FILE_CAP]
    have hwin_v : LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v
        (wireWhisper :: body) = true := by
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap, v]
      rw [stdin_cap_eq]; exact decide_eq_true hCap
    have hnover_v : ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
        LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < (wireWhisper :: body).length) := by
      simp [LibsignalBinary.Proofs.Cli.MainExec.validIsSend, v]
    have hwin_cmd : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd
        (wireWhisper :: body) = true := by
      dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
      rw [stdin_cap_eq]; exact decide_eq_true hCap
    have hnover_cmd : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
        CryptoVerification.SignalSession.maxPlaintextBytes < (wireWhisper :: body).length) := by
      simp [LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend, cmd]
    refine ⟨LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec m
        (cliRunDom hops) (cliRunEval hops)
        (cliRunPhys pops hops) (cliRunSlots pops hops)
        (cliRunStack m pops hops) abortTidEnv (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 rc)) (wireWhisper :: body) [] (2 ^ 30) 130800,
      t.2.2, emp,
      LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      ?_,
      LibsignalBinary.Proofs.Cli.MainExec.cli_exec_main_ok hmain_deps (execveArgvPtr s0.sp) v pairs
        fs0.entries (some (keyToBytes32 rc)) (wireWhisper :: body) []
        (cliAbortTidEnv_to_runEnv abortTidEnv) (2 ^ 30) 130800,
      ?_, ?_⟩
    · dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold mainStackNeed cliRunStack
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
      change _ ≤ 6283264; rw [hhrmStk]; omega
    · intro rb_in hx0 hx1
      obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii_inp hfit_inp hload
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]
        exact LibsignalBinary.Proofs.Runtime.StartupCli.Top.transparent_argvPtr_tail_bound
          (cliInputs0_valid hascii_inp hfit_inp)
      have hplen : pairs.length = v.rawArgs.length := by
        dsimp only [pairs]; rw [transparentArgvPairs_cliInputs0_length inp, hinp_argv]; rfl
      have hpbs : ∀ k (hk : k < pairs.length) (_ : k < v.rawArgs.length),
          pairs[k].2 = bytesOfString v.rawArgs[k] := fun k hk hk' => by
        dsimp only [pairs] at hk ⊢
        exact (transparentArgvPairs_cliInputs0_snd inp k hk).trans
          (congrArg bytesOfString (list_getElem_congr hinp_argv k
            (transparentArgvPairs_cliInputs0_length inp ▸ hk) hk'))
      have hpre_v : ∀ pn pd, parseCliAddress uuidTryParse v.addrBytes = some (pn, pd) →
          (keyToBytes32 rc).length ≤ FILE_CAP →
          LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v (wireWhisper :: body) = true →
          ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
             LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < (wireWhisper :: body).length) →
          cliRunDom hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v (wireWhisper :: body))
            (keyToBytes32 rc) ∧
          (∀ st' out, cliRunEval hops fs0.entries (v.toCallVal pn pd) {}
            (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v (wireWhisper :: body))
            (keyToBytes32 rc) = .ok (st', out) →
            LibsignalBinary.Proofs.Cli.MainExec.CommitStoresValid fs0.entries st') :=
        fun pn pd had hcf hwin hnover => hpre_exec pn pd had hcf hwin hnover
      rw [sepConj_emp]
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec, Option.getD,
        CliMainSpatialPre, VaGranularity.initSupply]
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, hpbs, hascii, hfit, htail_bnd, hcoins_ent, hmain_phys, hmain_slots,
          hpre_v⟩ ?_
      have hab_al : (if t.2.2 then abortEnv else emp) ⊢
          (match parseCliAddress uuidTryParse v.addrBytes with
           | some (pn, pd) =>
             if (keyToBytes32 rc).length ≤ FILE_CAP ∧
                LibsignalBinary.Proofs.Cli.MainExec.validWithinStdinCap v (wireWhisper :: body) = true ∧
                ¬ (LibsignalBinary.Proofs.Cli.MainExec.validIsSend v = true ∧
                   LibsignalBinary.Proofs.Cli.MainExec.MAX_SEND_PLAINTEXT < (wireWhisper :: body).length) ∧
                (cliRunEval hops fs0.entries (v.toCallVal pn pd) {}
                  (LibsignalBinary.Proofs.Cli.MainExec.validEffInput v (wireWhisper :: body))
                  (keyToBytes32 rc)).isPanic
               then ⌜Q0 .aborted⌝ ∗ abortEnv else emp
           | none => emp) := by
        rw [hparse_v]; dsimp only
        rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
          show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v (wireWhisper :: body) =
            (wireWhisper :: body) from rfl]
        cases hre : cliRunEval hops fs0.entries (.recv rName rDev) {}
            (wireWhisper :: body) (keyToBytes32 rc) with
        | panic =>
          have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
          have ho : oBug = .aborted := by
            dsimp only [oBug]; unfold cliExecEval
            change (match parseCliAddress uuidTryParse
              (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) with | _ => _) = _
            rw [hparse_addr]
            simp only [hcap_coins, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
            dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
              LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
              LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
            change (match cliRunEval hops fs0.entries (.recv rName rDev) {}
              (wireWhisper :: body) (keyToBytes32 rc) with | _ => _) = _
            rw [hre]
          rw [ht2]; simp only [hcap_coins, hwin_v, hnover_v, true_and, ↓reduceIte,
            LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic]
          exact pure_sepConj_intro_left ho.symm Entails.rfl
        | err =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact Entails.rfl
        | ok _ =>
          have ht2 : t.2.2 = false := by dsimp only [t]; rw [hre]
          rw [ht2]; simp only [LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval.isPanic,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact Entails.rfl
      refine Entails.trans (sepConj_mono (Entails.trans (by sep_cancel : _ ⊢
        LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
          LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
          AtomSep.stdinStream (wireWhisper :: body) ∗
          LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures.AesHwStorageInv pl ∗
          LibsignalBinary.Proofs.Spqr.Spec.SpqrWritableInit pl ∗ AtomSep.fdCredit 1 ∗
          fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)
        (by
          sep_rw [LibsignalBinary.Proofs.Spqr.Gf16Accel.spqrOnceStorageInv_of_init pl]
          dsimp only [CliHwStorageInv]; sep_cancel : _ ⊢
          LibsignalBinary.Proofs.Cli.MainExecParse1.CliArgvCstrsOwn (execveArgvPtr s0.sp + 8#64) pairs ∗
            LibsignalBinary.Proofs.Cli.Coins.CoinsGlobalsOwn pl 1#64 0 ∗
            AtomSep.stdinStream (wireWhisper :: body) ∗ CliHwStorageInv pl ∗ AtomSep.fdCredit 1 ∗
            fsEntries .full fs0.entries ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) 130800)) hab_al) ?_
      dsimp only [abortEnv, abortTidEnv, CliAbortTidEnv]
      repeat rw [AtomSep.sepConj_assoc]
      exact Entails.rfl
    · intro _ rb_out _ _ _
      have herr_stream : abortEnv ⊢ stderrStream [] := by
        dsimp only [abortEnv, CliAbortEnv]; sep_cancel
      dsimp only [LibsignalBinary.Proofs.Cli.MainExec.cliMainSpec]
      unfold LibsignalBinary.Proofs.Cli.MainExec.cliMainPost
      dsimp only [Option.getD, List.nil_append]
      rw [hparse_v]
      simp only [hcap_coins, hwin_v, hnover_v, and_self, ↓reduceDIte, ↓reduceIte]
      rw [show v.toCallVal rName rDev = .recv rName rDev from rfl,
        show LibsignalBinary.Proofs.Cli.MainExec.validEffInput v (wireWhisper :: body) =
          (wireWhisper :: body) from rfl]
      cases hre : cliRunEval hops fs0.entries (.recv rName rDev) {}
          (wireWhisper :: body) (keyToBytes32 rc) with
      | panic =>
        have ht2 : t.2.2 = true := by dsimp only [t]; rw [hre]
        rw [ht2]; simp only [↓reduceIte]
        exact Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim _)
      | err =>
        have ht : t = ([], fs0.entries, false) := by dsimp only [t]; rw [hre]
        have ho : oBug = .exited 1 [] (fsView fs0) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap_coins, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval hops fs0.entries (.recv rName rDev) {}
            (wireWhisper :: body) (keyToBytes32 rc) with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys pops hops) (wireWhisper :: body).length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots pops hops) (wireWhisper :: body).length ≤ sa' ∧
            rb_out.x0 = 1#64⌝ ∗
          (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full fs0.entries)) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 1)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl
      | ok val =>
        rcases val with ⟨st', out⟩
        have ht : t = (out, commitStoresEntries fs0.entries st', false) := by
          dsimp only [t]; rw [hre]
        have ho : oBug = .exited 0 out
            (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
          dsimp only [oBug]; unfold cliExecEval; rw [hparse_addr]
          simp only [hcap_coins, hwin_cmd, hnover_cmd, and_self, ↓reduceIte]
          dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
            LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty]
          change (match cliRunEval hops fs0.entries (.recv rName rDev) {}
            (wireWhisper :: body) (keyToBytes32 rc) with | _ => _) = _
          rw [hre]
        rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun np' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stdinRem => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ herr_stream)) ?_
        refine Entails.trans (by sep_cancel : _ ⊢
          ⌜(2 ^ 30) - LibsignalBinary.Proofs.Cli.MainExec.mainValidPhys
              (cliRunPhys pops hops) (wireWhisper :: body).length ≤ pa' ∧
            130800 - LibsignalBinary.Proofs.Cli.MainExec.mainValidSlots
              (cliRunSlots pops hops) (wireWhisper :: body).length ≤ sa' ∧
            rb_out.x0 = 0#64⌝ ∗
          (stdoutStream out ∗ stderrStream [] ∗
            fsEntries .full (commitStoresEntries fs0.entries st'))) ?_
        exact pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => by
          refine Entails.trans ?_ (sepExists_intro _ 0)
          exact pure_sepConj_intro_left ⟨by decide, hr0, ho.symm⟩ Entails.rfl

end BugInjection.Proofs.Computational.SynSkipKey.RecvMainHelper
