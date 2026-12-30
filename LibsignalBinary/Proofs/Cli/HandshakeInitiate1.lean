/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliV5HsInitiateDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2 -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` V5 Infrastructure, Cleanups, & Pre-Checks (`Cli.HandshakeInitiate1`)

Provides universal ProofLib V5 infrastructure (`hsEnvCtx`, `hsWpBlock`, `hsWpOps`, `HsEnv`,
direct/indirect call dispatchers, IPM helpers), shared return/drop epilogues (`b36..b37`,
`b150..b153`, `b164..b179`), and pre-check proofs (`b0..b35`, `b38`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded Reaches StackBelow
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  fsTreeOwn
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp sepImp_intro sepImp_mp pers_dup
  ptsTo_append ptsTo_nil ptsToUninit_add ptsToUninit_zero ptsToUninit_va_bound extract_pers
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.IPM (ptsToUninit_merge ptsTo_reclaim ptsTo_reclaim_len)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsInitiateDecomp (
  cliHsInitiate_cc cliHsInitiate_ccTable cliHsInitiate_hints cliHsInitiate_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustAllocSym rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag
  RustVecU8Own RustBoxSliceOwn RustVecVecU8Own RustVecU8SliceOwn
  PublicKeyAt IdentityKeyAt SignalProtocolErrorAnyOwn SignalProtocolErrorValOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressRef CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn
  PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn publicKeySerializeSym publicKeyVerifySigSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeySerializeSpec publicKeyVerifySigSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
  isTrustedIdentityFutVtAtom loadSessionFutVtAtom
  isTrustedIdentityPollAtom loadSessionPollAtom
  cliDropGlueGetIdentityClosureAtom
  loadSessionSym isTrustedIdentitySym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym storeSessionSym
  DynFutureVtableLoaded StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx
  noopRetSpec DirValidRead dirGetOpt identitiesDirBytes sessionsDirBytes
  evalLoadSession evalPeerIdentity
  LoadSessionPollResultOwn PollReadyBoolResultOwn BoxedFuture32TrustOwn BoxedFuture24AddrOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  isTrustedIdentitySpec isTrustedIdentityPollSpec loadSessionSpec loadSessionPollSpec
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeInitiateAtom hrm_memcpy_uninit_ok
  kemPublicKeySerializeSpec kem_public_key_serialize_hrm_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_toNat ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq RelocAt reloc_pair)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (ofNat64_sub_one)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 leBytes64_word64_exact
  RelocHead IsVecCapWord reloc_ptsTo_len reloc_u64 relocHead_of_word_tail
  relocHead_exists relocHead_frame_r relocHead_pair relocAt_of_relocHead
  relocHead_speAny relocHead_sessionStructure
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  spe_copy_tag_own spe_withString_own stringCloneVecSpec string_clone_vec_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  CliHandshakeInitLoadedCtx hsInit_ctx_hrm hsInit_ctx_code
  mallocPhysCost_le_of_le_8180 mallocSlotsCost_le_32
  InitiateLocals InitiateWakerSlots reclaim_initiateLocals reclaim_wakerSlots
  coinsFillUninitDropSpec hrm_coins_fill_uninit_drop_ok
  mul24_bv_eq ss_cap_ne_neg1
)

/-! ## 1. Universal ProofLib V5 Infrastructure (`hsEnvCtx`, `hsWpBlock`, `hsWpOps`) -/

@[expose] def hsMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  4592 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack

@[expose] def hsSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match cliHsInitiate_hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match cliHsInitiate_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match cliHsInitiate_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

abbrev HsHab (sp0 : BitVec 64) (ab : AllocaId → BitVec 64) : Prop :=
  sp0.toNat % 16 = 0 ∧ ab 0 + 7408#64 = sp0 ∧
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 7408 ≤ 2 ^ 64 ∧ 7408 ≤ sp0.toNat

@[expose] def hsEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Arm64EnvCtx where
  callConvs := cliHsInitiate_ccTable
  symAddr := hsSymAddr pl
  calls := fun sym ccId spec =>
    ∃ desc ∈ cliHsInitiate_hints.callees,
      desc.sym = sym ∧ desc.ccId = ccId ∧
      ∀ calleeCc sig,
        cliHsInitiate_ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (hsMcs m pops sops) desc.flavor = some sig →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)
  callsInd := fun targetPc ccId spec =>
    ∀ calleeCc sig,
      cliHsInitiate_ccTable.lookup ccId = some calleeCc →
      callConvToCallSig? calleeCc (hsMcs m pops sops) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)

theorem hs_callees_sym_unique :
    cliHsInitiate_hints.callees.all (fun d =>
      (match cliHsInitiate_hints.callees.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.flavor == .sysv) &&
      (match d.target with | .sym _ true => false | _ => true)) = true := by
  decide +kernel

theorem hs_syms_resolve_ok :
    cliHsInitiate_hints.syms.all (fun d =>
      (cliHsInitiate_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (match cliHsInitiate_hints.syms.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false)) = true := by
  decide +kernel

theorem hs_dataRefs_resolve_ok :
    cliHsInitiate_hints.dataRefs.all (fun d =>
      (cliHsInitiate_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (cliHsInitiate_hints.syms.find? (fun s => s.sym == d.sym)).isNone &&
      (match cliHsInitiate_hints.dataRefs.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.symAddend == 0)) = true := by
  decide +kernel

theorem hs_indCalls_ok :
    cliHsInitiate_hints.indCalls.all (fun d =>
      (!d.isTail) && (d.flavor == .sysv) &&
      (match cliHsInitiate_ccTable.lookup d.ccId with
       | some cc => (callConvToCallSig? cc 0 .sysv).isSome
       | none => false)) = true := by
  decide +kernel

theorem hsSymAddr_callee (pl : LinkPlacement) {desc : Arm64AtomCalleeDesc}
    (hd : desc ∈ cliHsInitiate_hints.callees) :
    hsSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend ∧
    desc.flavor = .sysv ∧
    pl.isUndefWeakTarget desc.target = false := by
  have hall := List.all_eq_true.mp hs_callees_sym_unique desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hfind, hflav⟩, hstrong⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold hsSymAddr
    cases hf : cliHsInitiate_hints.callees.find? (fun d' => d'.sym == desc.sym) with
    | none => rw [hf] at hfind; cases hfind
    | some d' =>
      rw [hf] at hfind
      have heq : d' = desc := LawfulBEq.eq_of_beq hfind
      subst heq; rfl
  · cases hfl : desc.flavor
    · rfl
    · rw [hfl] at hflav; exact absurd hflav (by decide)
    · rw [hfl] at hflav; exact absurd hflav (by decide)
  · cases ht : desc.target with
    | atom _ _ => rfl
    | sym s w =>
      rw [ht] at hstrong
      cases w with
      | false => rfl
      | true => cases hstrong

theorem hs_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) :
    Arm64ExtSound onExit ctx (hsEnvCtx pl ctx m pops sops) (fun _ => hsMcs m pops sops) .sysv := by
  intro sym ccId cc sig spec hExt hLk hSig
  rcases hExt with ⟨desc, hd, rfl, rfl, hFn⟩
  obtain ⟨hAddr, hFlav, _⟩ := hsSymAddr_callee pl hd
  dsimp only [hsEnvCtx] at hLk ⊢
  rw [hAddr]
  rw [← hFlav] at hSig
  exact (hFn cc sig hLk hSig).2

abbrev hsWpBlock {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    cliHsInitiate_l1 ab retPost tailPost (fun o _ => onExit o) blkId args

abbrev hsWpOps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val) (k : List Val → SepProp) : SepProp :=
  wpOps (progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    ab (fun o _ => onExit o) ops env k

@[expose] def hsRegsOfGprs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64,
    x6 := xs.getD 6 0#64, x7 := xs.getD 7 0#64 }

@[expose] def hsRegsOfSret (sret : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { hsRegsOfGprs xs with x8 := sret }

@[expose] def hsCheckCalleeGpr (sym : SymId) (ccId : CallConvId) (nA nR : Nat) : Bool :=
  decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (match cliHsInitiate_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliHsInitiate_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def hsCheckCalleeSret (sym : SymId) (ccId : CallConvId) (nA : Nat) : Bool :=
  decide (nA ≤ 8) &&
  (match cliHsInitiate_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliHsInitiate_ccTable.lookup ccId == some (aapcs64Sret nA))

@[expose] def hsCheckIndGpr (ccId : CallConvId) (nA nR : Nat) : Bool :=
  decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (cliHsInitiate_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def hsCheckIndSret (ccId : CallConvId) (nA : Nat) : Bool :=
  decide (nA ≤ 8) &&
  (cliHsInitiate_ccTable.lookup ccId == some (aapcs64Sret nA))

theorem hs_ext_calls_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit (hsSymAddr pl sym) ctx abi)
    (hChk : hsCheckCalleeGpr sym ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    MidProg.empty.fns sym = none ∧
    (hsEnvCtx pl ctx m pops sops).calls sym ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (hsRegsOfGprs xs))
        (fun xs rs => abi.post (hsRegsOfGprs xs) (hsRegsOfGprs rs))) := by
  unfold hsCheckCalleeGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨hA, hR⟩, hfind⟩, hcc⟩
  refine ⟨rfl, ?_⟩
  cases hf : cliHsInitiate_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliHsInitiate_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := hsSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = CallSig.c nA nR (hsMcs m pops sops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (hsMcs m pops sops) .sysv hA (by omega)))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem hs_ext_calls_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit (hsSymAddr pl sym) ctx abi)
    (hChk : hsCheckCalleeSret sym ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    MidProg.empty.fns sym = none ∧
    (hsEnvCtx pl ctx m pops sops).calls sym ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (hsRegsOfSret sret xs))
        (fun sret xs => abi.post (hsRegsOfSret sret xs) default)) := by
  unfold hsCheckCalleeSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨hA, hfind⟩, hcc⟩
  refine ⟨rfl, ?_⟩
  cases hf : cliHsInitiate_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliHsInitiate_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := hsSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = aapcs64SretCallSig nA (hsMcs m pops sops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (hsMcs m pops sops) .sysv hA))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem hs_ext_ind_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (targetPc : BitVec 64) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hChk : hsCheckIndGpr ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    (hsEnvCtx pl ctx m pops sops).callsInd targetPc ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (hsRegsOfGprs xs))
        (fun xs rs => abi.post (hsRegsOfGprs xs) (hsRegsOfGprs rs))) := by
  unfold hsCheckIndGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨hA, hR⟩, hcc⟩
  intro calleeCc sig hLk hSig
  rw [hcc] at hLk; cases hLk
  have hSigEq : sig = CallSig.c nA nR (hsMcs m pops sops) .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (hsMcs m pops sops) .sysv hA (by omega)))
  subst hSigEq
  exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem hs_ext_ind_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (targetPc : BitVec 64) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hChk : hsCheckIndSret ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (hsEnvCtx pl ctx m pops sops).callsInd targetPc ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (hsRegsOfSret sret xs))
        (fun sret xs => abi.post (hsRegsOfSret sret xs) default)) := by
  unfold hsCheckIndSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨hA, hcc⟩
  intro calleeCc sig hLk hSig
  rw [hcc] at hLk; cases hLk
  have hSigEq : sig = aapcs64SretCallSig nA (hsMcs m pops sops) .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (hsMcs m pops sops) .sysv hA))
  subst hSigEq
  exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem hs_wp_abi_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : hsSymAddr pl sym = addr)
    (hChk : hsCheckCalleeGpr sym ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (hsRegsOfGprs xs) ∗
      (abi.post (hsRegsOfGprs xs) (hsRegsOfGprs []) -∗ hsWpOps pl ctx m pops sops ab rest env k)) ⊢
    hsWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := hs_ext_calls_gpr sym ccId nA 0 hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_gpr0 hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem hs_wp_abi_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : hsSymAddr pl sym = addr)
    (hChk : hsCheckCalleeGpr sym ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (hsRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (hsRegsOfGprs xs) (hsRegsOfGprs [r0]) -∗
        hsWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)) ⊢
    hsWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := hs_ext_calls_gpr sym ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr1 hNone hExt hArgs hLen Entails.rfl fun r0 => ?_
  exact Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ r0))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem hs_wp_abi_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : hsSymAddr pl sym = addr)
    (hChk : hsCheckCalleeGpr sym ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (hsRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (hsRegsOfGprs xs) (hsRegsOfGprs [r0, r1]) -∗
        hsWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    hsWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := hs_ext_calls_gpr sym ccId nA 2 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr2 hNone hExt hArgs hLen Entails.rfl fun r0 r1 => ?_
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (AtomSep.sepForall_elim _ r0) (AtomSep.sepForall_elim _ r1)))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem hs_wp_abi_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : hsSymAddr pl sym = addr)
    (hChk : hsCheckCalleeSret sym ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (hsRegsOfSret sretPtr xs) ∗
      (abi.post (hsRegsOfSret sretPtr xs) default -∗ hsWpOps pl ctx m pops sops ab rest env k)) ⊢
    hsWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := hs_ext_calls_sret sym ccId nA hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_sret hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem hs_wp_ind_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : hsCheckIndGpr ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (hsRegsOfGprs xs) ∗
      (abi.post (hsRegsOfGprs xs) (hsRegsOfGprs []) -∗
        hsWpOps pl ctx m pops sops ab rest env k)) ⊢
    hsWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := hs_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 0 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (hsEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := abi.post (hsRegsOfGprs xs) (hsRegsOfGprs []) -∗ hsWpOps pl ctx m pops sops ab rest env k)
    (by
      rw [hArgs]
      change (abi.pre (hsRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 0 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 0 _ _).post _ rets ∗ _) ⊢ hsWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]
      cases rets with
      | nil =>
        simp only [matchGprList, List.reverse_nil, List.nil_append]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
      | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem hs_wp_ind_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : hsCheckIndGpr ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (hsRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (hsRegsOfGprs xs) (hsRegsOfGprs [r0]) -∗
        hsWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)) ⊢
    hsWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := hs_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (hsEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := ∀ₛ r0 : BitVec 64, abi.post (hsRegsOfGprs xs) (hsRegsOfGprs [r0]) -∗
      hsWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)
    (by
      rw [hArgs]
      change (abi.pre (hsRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 1 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 1 _ _).post _ rets ∗ _) ⊢ hsWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]
      cases rets with
      | nil => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
      | cons v0 rest' =>
        cases v0 with
        | int w r0 =>
          cases w with
          | w64 =>
            cases rest' with
            | nil =>
              simp only [matchGprList, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
              exact Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ r0))
                (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))
            | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
          | _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
        | _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem hs_wp_ind_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : hsCheckIndGpr ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfGprs (aapcs64GprVals nA rb)) (hsRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (hsRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (hsRegsOfGprs xs) (hsRegsOfGprs [r0, r1]) -∗
        hsWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    hsWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := hs_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 2 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (hsEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := ∀ₛ r0 r1 : BitVec 64, abi.post (hsRegsOfGprs xs) (hsRegsOfGprs [r0, r1]) -∗
      hsWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)
    (by
      rw [hArgs]
      change (abi.pre (hsRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 2 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 2 _ _).post _ rets ∗ _) ⊢ hsWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]
      cases rets with
      | nil => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
      | cons v0 rest1 =>
        cases v0 with
        | int w0 r0 =>
          cases w0 with
          | w64 =>
            cases rest1 with
            | nil => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
            | cons v1 rest2 =>
              cases v1 with
              | int w1 r1 =>
                cases w1 with
                | w64 =>
                  cases rest2 with
                  | nil =>
                    simp only [matchGprList, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                    exact Entails.trans
                      (sepConj_mono_right _ (Entails.trans (AtomSep.sepForall_elim _ r0) (AtomSep.sepForall_elim _ r1)))
                      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))
                  | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
                | _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
              | _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
          | _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim)
        | _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem hs_wp_ind_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ hsMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : hsCheckIndSret ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (hsRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (hsRegsOfSret sretPtr xs) ∗
      (abi.post (hsRegsOfSret sretPtr xs) default -∗ hsWpOps pl ctx m pops sops ab rest env k)) ⊢
    hsWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := hs_ext_ind_sret (m := m) (pops := pops) (sops := sops) targetPc ccId nA hStack hOk hChk hPreEq hPostEq
  have hLen1 : (xs ++ [sretPtr]).length = nA + 1 := by simp [hLen]
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (hsEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := abi.post (hsRegsOfSret sretPtr xs) default -∗ hsWpOps pl ctx m pops sops ab rest env k)
    (by
      rw [hArgs]
      change (abi.pre (hsRegsOfSret sretPtr xs) ∗ _) ⊢ (mkV4SretSpec ccId nA _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [matchGprList_map_w64 hLen1]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]
      exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4SretSpec ccId nA _ _).post _ rets ∗ _) ⊢ hsWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [matchGprList_map_w64 hLen1]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]
      cases rets with
      | nil =>
        simp only [matchGprList, List.reverse_nil, List.nil_append]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
      | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem hs_envs_rhs {Δp Δs : AtomSep.IPM.Env SepProp} {P Q : SepProp}
    (hPQ : P ⊢ Q) (hP : AtomSep.IPM.EnvsEntails Δp Δs P) :
    AtomSep.IPM.EnvsEntails Δp Δs Q :=
  Entails.trans hP hPQ

/-! ## 2. Bundled External Context `HsEnv` & Shared Alloc/Mem/Vtable Helpers -/

@[expose] def hsAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem hs_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (hsAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [hsAllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
        mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

theorem hs_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

/-- Bundled external proof context for `libsignal_cli_handshake::initiate` V5 stage proofs. -/
structure HsEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortP : SepProp) where
  hpl    : CliHrmPlacement pl
  hctx   : ctx ⊢ CliHandshakeInitLoadedCtx pl
  hm     : ctx ⊢ m.Ctx
  hproto : CliExtProtocol onExit pl ctx m F K pops abortP
  hs     : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP
  hmlkem : pops.allowMlKem

theorem HsEnv.deallocOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  hs_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hs.runtimeCtx E.hm

theorem HsEnv.allocOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (req align pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (hsAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) :=
  hs_alloc_ok m req align pa sa E.hpl E.hs.runtimeCtx E.hm

theorem HsEnv.noAllocShimOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hs.runtimeCtx

theorem HsEnv.memcpyOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  hrm_memcpy_uninit_ok dq bs E.hpl (hsInit_ctx_hrm E.hctx)

theorem HsEnv.coinsFillOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Cli.Coins.coinsFillSym) ctx
      (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape) :=
  hrm_coins_fill_uninit_drop_ok dqTape dstPtr nextPtr len tape E.hpl E.hctx

theorem HsEnv.dropGlueSSOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (ptr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    AbiCallOk onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed) :=
  handshake_drop_glue_session_structure_hrm_ok m ptr sd pa sa E.hpl (hsInit_ctx_hrm E.hctx) E.hs.runtimeCtx E.hm

theorem HsEnv.strCloneOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (srcPtr dstPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone") ctx
      (stringCloneVecSpec m.Heap m.Block srcPtr dstPtr dq bs pa sa m.mallocStackNeed) :=
  string_clone_vec_ok m srcPtr dstPtr dq bs pa sa E.hs.runtime E.hs.runtimeCtx E.hm

theorem HsEnv.kemPkSerOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) (rawPtr : BitVec 64) (dq : Dfrac) (raw : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (kemPublicKeySerializeSpec m rawPtr dq raw pa sa) :=
  kem_public_key_serialize_hrm_ok m rawPtr dq raw pa sa E.hpl (hsInit_ctx_hrm E.hctx) E.hs.runtimeCtx E.hm E.hs.runtime

/-! ## 3. Shared Pure, IPM, Vtable, & Layout Helpers -/

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ab0_bound {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    {off len : Nat} (hle : off + len ≤ 7312) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rcases hab with ⟨_, _, _, hb, _⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem ab0_ne_zero {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    {off : Nat} (hpos : 0 < off) (hle : off ≤ 7312) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  rcases hab with ⟨_, _, _, hb, _⟩
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)] at this
  simp at this; omega

theorem ab0_mod8 {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    {off : Nat} (h8 : off % 8 = 0) (hle : off ≤ 7312) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rcases hab with ⟨_, _, h16, hb, _⟩
  have hsum : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]
  rw [hsum]; omega

theorem ofNat64_ne_zero {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := fun h =>
  hne ((ofNat64_eq_zero_iff (n := n) hlt).mp (beq_iff_eq.mpr h))

theorem vecBack_of_full {block : BitVec 64 → Nat → SepProp} {cap : Nat} {bufPtr : BitVec 64}
    {bs : List (BitVec 8)} :
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       (if (.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) =
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  simp only [↓reduceIte]

theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hq; subst hk
  by_cases h0 : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    simp only [Nat.add_zero, ptsToUninit_zero, BitVec.add_zero, sepConj_emp]
    exact Entails.rfl
  · exact Entails.trans (extract_pers (ptsToUninit_va_bound (addr := p) (len := m + n) (hpos := by omega)))
      (pure_sepConj_elim_left fun hle => Entails.of_eq (ptsToUninit_add (by dsimp [Arm64.USER_VA_LIMIT] at hle; omega)))

theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hq; subst hk; exact ptsToUninit_merge

theorem u_split_0 (base : BitVec 64) (m n : Nat) :
    ptsToUninit base (m + n) ⊢
      ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n :=
  u_split rfl rfl

theorem u_split_ab (base : BitVec 64) (a m n c : Nat) (hc : a + m = c := by rfl) :
    ptsToUninit (base + BitVec.ofNat 64 a) (m + n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n :=
  u_split rfl (by subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add])

theorem hs_materialize_post (addr : BitVec 64) (len : Nat) {Q : SepProp}
    [AtomSep.IPM.ElimUninit Q] :
    (ptsToUninit addr len ∗
      (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗ Q)) ⊢ Q := by
  refine AtomSep.IPM.ElimUninit.elim_uninit (Q := Q) addr len _ fun bs hbs => ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ bs)) ?_
  rw [pure_eq_emp hbs]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (Entails.trans (sepConj_mono_left _ (by rw [← sepConj_emp (emp -∗ _)]; exact sepImp_mp _ _)) (sepImp_mp _ _))

theorem word64_truncate8_cons (b0 : BitVec 8) {rest : List (BitVec 8)} (h : 7 ≤ rest.length) :
    (word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b0 :: rest) (by simp; omega)
  rw [List.drop_zero] at hle
  have hhead := congrArg List.head? hle
  unfold leBytes64 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

theorem split_ptsTo_word64_dq (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 8 + n) (hbnd : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs = (ptsToU64 p dq (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) dq (bs.drop 8)) := by
  have hle : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 (word64OfBytesLE bs 0))
    (bs2 := bs.drop 8) (by simp [hle, hlen]; omega)
  conv at happ => lhs; rw [hle, List.take_append_drop]
  rw [show BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length = 8#64 from rfl] at happ
  exact happ

theorem split_ptsTo_word128_dq (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 16 + n) (hbnd : 16 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have hle : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes128 (word128OfBytesLE bs 0))
    (bs2 := bs.drop 16) (by simp [hle, hlen]; omega)
  conv at happ => lhs; rw [hle, List.take_append_drop]
  rw [show BitVec.ofNat 64 (leBytes128 (word128OfBytesLE bs 0)).length = 16#64 from rfl] at happ
  exact happ

theorem hs_pack_sep {A B Q : SepProp} (h : A ⊢ B) : (A ∗ (B -∗ Q)) ⊢ Q :=
  Entails.trans (sepConj_mono_left _ h) (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem hs_reclaim_ptsTo_post {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {Q : SepProp}
    [AtomSep.IPM.ElimBupd Q] (hlen : bs.length = n) :
    (ptsTo p .full bs ∗ (ptsToUninit p n -∗ Q)) ⊢ Q := by
  ipm enter as [hp, hw]
  ipm update hu consuming [hp] by ptsTo_reclaim_len n hlen
  ipm goal apply hyp hw
  ipm goal exact hu

theorem u_merge_ab (base : BitVec 64) (a m n c : Nat) (hc : a + m = c := by rfl) :
    (ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) (m + n) :=
  u_merge rfl (by subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add])

theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim (addr := p) (bs := [b])

theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 :=
  ptsTo_reclaim (addr := p) (bs := leBytes16 w)

theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  ptsTo_reclaim (addr := p) (bs := leBytes32 w)

theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_reclaim (addr := p) (bs := leBytes64 w)

theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_reclaim (addr := p) (bs := leBytes128 w)

theorem u_reclaim_enc (p : BitVec 64) (w : MemW) (v : Val) :
    ptsTo p .full (Val.encodeLE w v) ⊢ |==> ptsToUninit p w.bytes :=
  ptsTo_reclaim_len w.bytes (Val.encodeLE_length w v)

theorem reclaim_vec_backing {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  ipm enter as [hbs, hun]
  ipm update hu1 consuming [hbs] by ptsTo_reclaim (addr := buf) (bs := bs)
  ipm have hall consuming [hu1, hun] by ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)
  rw [Nat.add_sub_of_le hle]; ipm update intro; ipm goal exact hall

theorem vt_slot_load_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr loadSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_store_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_get_id_kp {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_get_local_reg {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_save_identity {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_is_trusted_id {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x30#64) .discarded (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem neg1_add1_ne_zero_iff {w : BitVec 64} (hne : w ≠ vecNoneNicheWord) : w + 1#64 ≠ 0#64 :=
  fun heq => hne (by dsimp only [vecNoneNicheWord]; bv_omega)

theorem neg2_add2_ne_zero_iff {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 :=
  fun heq => hne (by dsimp only [resultOkNeg2Word]; bv_omega)

theorem neg3_add3_ne_zero_iff {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 :=
  fun heq => hne (by bv_omega)

theorem ptsTo_leBytes64_5 (p a b c d e : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ leBytes64 c ++ leBytes64 d ++ leBytes64 e) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c ∗
        ptsToU64 (p + 24#64) .full d ∗ ptsToU64 (p + 32#64) .full e) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a ++ leBytes64 b)
    (bs2 := (leBytes64 c ++ leBytes64 d) ++ leBytes64 e) (by simp)
  have h2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := leBytes64 c ++ leBytes64 d) (bs2 := leBytes64 e) (by simp)
  simp only [List.append_assoc] at h1 h2 ⊢
  rw [h1, show BitVec.ofNat 64 (leBytes64 a ++ leBytes64 b).length = 16#64 from rfl, h2,
      show BitVec.ofNat 64 (leBytes64 c ++ leBytes64 d).length = 16#64 from rfl,
      ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]
  dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem split_ptsTo_40_5x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) hl, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hl]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [hl]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hl]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl]),
      List.eq_nil_of_length_eq_zero (by simp [hl] : (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).length = 0),
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem pack_leBytes64_5 {bs : List (BitVec 8)} (hl : bs.length = 40) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++
      leBytes64 (word64OfBytesLE (bs.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 24) 0) ++
      leBytes64 (word64OfBytesLE (bs.drop 32) 0) = bs := by
  have e0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have e1 : leBytes64 (word64OfBytesLE (bs.drop 8) 0) = (bs.drop 8).take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [hl])
  have e2 : leBytes64 (word64OfBytesLE (bs.drop 16) 0) = (bs.drop 16).take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl])
  have e3 : leBytes64 (word64OfBytesLE (bs.drop 24) 0) = (bs.drop 24).take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 24) (off := 0) (by simp [hl])
  rw [e0, e1, e2, e3, leBytes64_word64_exact (by simp [hl])]
  have t3 : (bs.drop 24).take 8 ++ bs.drop 32 = bs.drop 24 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 24)
  have t2 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 16)
  have t1 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 8)
  simp only [List.append_assoc, t3, t2, t1, List.take_append_drop]

theorem split_ptsTo_48_6x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) ∗
        ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 40) 0)) := by
  rw [split_ptsTo_word64 p (n := 40) hl, split_ptsTo_40_5x64 (p + 8#64) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem relocHead_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own; refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word; refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest := (if cap = 0 then emp else RustVecU8SliceOwn block bufPtr .full prev ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗ block bufPtr (24 * cap)))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0 (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length)))) src dst hdst
    dsimp only [HeapRest] at hp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    refine Entails.trans (by sep_perm) (Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs16 => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hle, hc63, hc24, hne, hal, hbnd⟩, emp_sepConj]
    exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  have hopt : RelocAt (fun q => OptSessionStructureOwn block q .full curr) .full 344 := by
    cases curr with
    | none =>
      intro src dst hdst; dsimp only [OptSessionStructureOwn]
      refine sepExists_elim fun t336 => pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
      have hp := reloc_pair (reloc_u64 .full vecNoneNicheWord) (reloc_ptsTo_len .full t336 336 hl) src dst hdst
      dsimp only at hp
      refine Entails.trans hp (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t336))
      rw [pure_eq_emp ⟨hdst, hl⟩, emp_sepConj]; exact Entails.rfl
    | some sd => exact relocAt_of_relocHead (relocHead_sessionStructure block sd)
  intro src dst hdst; dsimp only [SessionRecordRawOwn]; refine pure_sepConj_elim_left fun _ => ?_
  have hp := relocHead_pair hvec hopt (by decide) src dst hdst; dsimp only at hp
  simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl] at hp
  refine Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs360 => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _

theorem cliAddressOwn_as_ref (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢
      CliAddressRef block ptr dq nameBytes devId ∗
        (CliAddressRef block ptr dq nameBytes devId -∗ CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn CliAddressRef; refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hbnd, hl7⟩ => ?_
  have hp : (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId ∗ ptsTo (ptr + 25#64) dq pad7) =
      ((RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq devId) ∗ ptsTo (ptr + 25#64) dq pad7) := by sep_perm
  rw [hp, pure_eq_emp hbnd, emp_sepConj]; refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad7); rw [pure_eq_emp ⟨hbnd, hl7⟩, emp_sepConj]; sep_perm

theorem preKeyBundleOwn_as_ik (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗
        (IdentityKeyAt (ptr + 0x78#64) dq b.identityKey -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3); rw [pure_eq_emp hp, emp_sepConj]; sep_perm

/-! ## 4. Shared Epilogues & Cleanup Blocks (`b37`, `b36`, `b178`, `b169..b177`, `b164..b168`, `b150..b153`) -/

section HsCleanupBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

instance instHsElimBupdWpOpsCall
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (hsWpOps pl ctx m pops sops ab (.call sym cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCall MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

instance instHsElimBupdWpOpsCallInd
    {ab : AllocaId → BitVec 64} {target : VarId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (hsWpOps pl ctx m pops sops ab (.callInd target cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCallInd MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) target cc argVars rest env k

instance instHsElimUninitWpOpsCall
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (hsWpOps pl ctx m pops sops ab (.call sym cc argVars :: rest) env k) :=
  instElimUninitArm64WpOpsProgCall MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

instance instHsElimBupdWpOpsLoad
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (hsWpOps pl ctx m pops sops ab (.load w addrVar :: rest) env k) :=
  instElimBupdArm64ProgWpOpsLoad MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

instance instHsElimUninitWpOpsLoad
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (hsWpOps pl ctx m pops sops ab (.load w addrVar :: rest) env k) :=
  instElimUninitArm64ProgWpOpsLoad MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

instance instHsElimBupdWpBlock
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val}
    [hPost : ∀ rv, AtomSep.IPM.ElimBupd (retPost rv)]
    [hAbs : BlockAbsorbsBupd cliHsInitiate_l1 blkId true] :
    AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost blkId args) :=
  instElimBupdArm64WpBlockTermProgPost MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    cliHsInitiate_l1 ab retPost tailPost (fun o _ => onExit o) blkId args

instance instHsBlockAbsorbs178 : BlockAbsorbsBupd cliHsInitiate_l1 178 true := ⟨by decide +kernel⟩

private theorem hs_wpOps_elimBupd_pure_load {ab : AllocaId → BitVec 64} {env : List Val}
    {k : List Val → SepProp} :
    ∀ (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op),
      AtomSep.IPM.ElimBupd
        (hsWpOps pl ctx m pops sops ab ((pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) env k) := by
  intro pures
  induction pures generalizing env with
  | nil => intro w av rest; exact instHsElimBupdWpOpsLoad
  | cons p ps ih =>
    intro w av rest
    rw [List.map_cons, List.cons_append]
    dsimp only [hsWpOps, wpOps, wpOp]
    cases h1 : p.1 with
    | bin bop w1 =>
      by_cases hd : bop.isDiv = true
      · simp only [hd, ↓reduceIte]
        have hL : ∀ ev, (progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak .erased ev = emp := fun _ => rfl
        rw [hL]
        change AtomSep.IPM.ElimBupd (emp ∗ _)
        rw [emp_sepConj]
        exact ih w av rest
      · simp only [hd]
        exact ih w av rest
    | _ => exact ih w av rest

theorem hs_wpBlock_elimBupd_of_pures_load {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : V4Block} (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op)
    (hBlk : cliHsInitiate_l1.blocks[bid]? = some blk)
    (hOps : blk.ops = (pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) :
    AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost bid args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : hsWpBlock pl ctx m pops sops ab retPost tailPost bid args =
      wpBlockStep A .erased (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsInitiate_l1 ab retPost tailPost (fun o _ => onExit o)
        (hsWpBlock pl ctx m pops sops ab retPost tailPost) bid args :=
    wpBlockTerm_eq_step A .erased (hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsInitiate_l1 ab retPost tailPost (fun o _ => onExit o) bid args
  change (|==> hsWpBlock pl ctx m pops sops ab retPost tailPost bid args) ⊢ _
  rw [hEq]
  dsimp only [wpBlockStep]
  rw [hBlk]; dsimp only
  rw [hOps]
  have hLeak : A.emitLeak .erased (.blockEntry bid) = emp := rfl
  rw [hLeak]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _
  rw [emp_sepConj]
  exact (hs_wpOps_elimBupd_pure_load pures w av rest).elim_bupd

local instance instHsElimBupdBlk171 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 171 args) :=
  hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 304, [])] .w64 0 _ (by rfl) (by rfl)

local instance instHsElimBupdBlk176 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 176 args) :=
  hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 296, [])] .w64 0 _ (by rfl) (by rfl)

local instance instHsElimBupdBlk174 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 174 args) :=
  hs_wpBlock_elimBupd_of_pures_load
    [(.const .w64 18446744073709551608#64, []), (.bin .add .w64, [1, 0])] .w64 0 _ (by rfl) (by rfl)

set_option hygiene false in
macro "hs_step_ops" : tactic =>
  `(tactic| v5_ipm_do ((try (refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.pers_elim _)) ?_)); (repeat (first | prog_pure | prog_load | prog_load_uninit | prog_store | prog_isa_raw)); (try (dsimp only [wpOps]; prog_term))))

set_option hygiene false in
macro "hs_exec" sym:num "," ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| hs_wp_abi_0)
    | 1 => `(term| hs_wp_abi_1)
    | 2 => `(term| hs_wp_abi_2)
    | _ => Lean.Macro.throwUnsupported
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | 3 => `(term| [_, _, _])
    | 4 => `(term| [_, _, _, _])
    | 5 => `(term| [_, _, _, _, _])
    | 6 => `(term| [_, _, _, _, _, _])
    | 7 => `(term| [_, _, _, _, _, _, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    try dsimp only
    refine hs_envs_rhs
      ($lem (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, hsMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok)
        (by
          dsimp only [hsSymAddr, cliHsInitiate_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hsWpOps]))

set_option hygiene false in
macro "hs_sret" sym:num "," ccId:num "," nA:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | 3 => `(term| [_, _, _])
    | 4 => `(term| [_, _, _, _])
    | 5 => `(term| [_, _, _, _, _])
    | 6 => `(term| [_, _, _, _, _, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    try dsimp only
    refine hs_envs_rhs
      (hs_wp_abi_sret (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, hsMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok)
        (by
          dsimp only [hsSymAddr, cliHsInitiate_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hsWpOps]))

set_option hygiene false in
macro "hs_ind" ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| hs_wp_ind_0)
    | 1 => `(term| hs_wp_ind_1)
    | 2 => `(term| hs_wp_ind_2)
    | _ => Lean.Macro.throwUnsupported
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | 3 => `(term| [_, _, _])
    | 4 => `(term| [_, _, _, _])
    | 5 => `(term| [_, _, _, _, _])
    | 6 => `(term| [_, _, _, _, _, _])
    | 7 => `(term| [_, _, _, _, _, _, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    try dsimp only
    refine hs_envs_rhs
      ($lem (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, hsMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hsWpOps]))

set_option hygiene false in
macro "hs_ind_sret" ccId:num "," nA:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | 3 => `(term| [_, _, _])
    | 4 => `(term| [_, _, _, _])
    | 5 => `(term| [_, _, _, _, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    try dsimp only
    refine hs_envs_rhs
      (hs_wp_ind_sret (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, hsMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, hsRegsOfSret, hsRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, hsWpOps]))

theorem hs_blk37_ret (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp) :
    retPost [] ⊢ hsWpBlock pl ctx m pops sops ab retPost tailPost 37 [] := by
  ipm enter as [hret]
  v5_ipm_do prog_steps
  ipm goal exact hret

theorem hs_blk36_epilogue (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)) -∗
       retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 36
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  ipm enter as [hsret, hret]
  ipm have [h0, hs1] consuming [hsret] by u_split (k := 48) (m := 8) (n := 40) rfl rfl
  ipm have [h1, hs2] consuming [hs1] by u_split (k := 40) (m := 8) (n := 32) rfl rfl
  ipm have [h2, hs3] consuming [hs2] by u_split (k := 32) (m := 8) (n := 24) rfl rfl
  ipm have [h3, hs4] consuming [hs3] by u_split (k := 24) (m := 8) (n := 16) rfl rfl
  ipm have [h4, h5] consuming [hs4] by u_split (k := 16) (m := 8) (n := 8) rfl rfl
  ipm have h2 consuming [h2] by Entails.of_eq (by rw [ab_add sretPtr (a := 8) (b := 8) (c := 16) rfl] : ptsToUninit (sretPtr + 8#64 + 8#64) 8 = ptsToUninit (sretPtr + 16#64) 8)
  ipm have h3 consuming [h3] by Entails.of_eq (by rw [ab_add sretPtr (a := 8) (b := 8) (c := 16) rfl, ab_add sretPtr (a := 16) (b := 8) (c := 24) rfl] : ptsToUninit ((sretPtr + 8#64 + 8#64) + 8#64) 8 = ptsToUninit (sretPtr + 24#64) 8)
  ipm have h4 consuming [h4] by Entails.of_eq (by rw [ab_add sretPtr (a := 8) (b := 8) (c := 16) rfl, ab_add sretPtr (a := 16) (b := 8) (c := 24) rfl, ab_add sretPtr (a := 24) (b := 8) (c := 32) rfl] : ptsToUninit (((sretPtr + 8#64 + 8#64) + 8#64) + 8#64) 8 = ptsToUninit (sretPtr + 32#64) 8)
  ipm have h5 consuming [h5] by Entails.of_eq (by rw [ab_add sretPtr (a := 8) (b := 8) (c := 16) rfl, ab_add sretPtr (a := 16) (b := 8) (c := 24) rfl, ab_add sretPtr (a := 24) (b := 8) (c := 32) rfl, ab_add sretPtr (a := 32) (b := 8) (c := 40) rfl] : ptsToUninit ((((sretPtr + 8#64 + 8#64) + 8#64) + 8#64) + 8#64) 8 = ptsToUninit (sretPtr + 40#64) 8)
  v5_ipm_do prog_steps_block
  ipm goal apply by hs_blk37_ret
  ipm goal apply hyp hret
  ipm exit
  dsimp only [Val.encodeLE, ptsToU64]
  rw [ptsTo_leBytes64_5 (sretPtr + 8#64) w1 w2 w3 w4 w5]
  dsimp only [ptsToU64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

theorem hs_blk178_epilogue (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) (hw0 : w0 ≠ (-3#64 : BitVec 64)) :
    (ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)) -∗
       retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 178
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  ipm enter as [hsret, hret]
  v5_ipm_do prog_steps_block
  have hne : w0 + 3#64 ≠ 0#64 := neg3_add3_ne_zero_iff hw0
  rw [beq_eq_false_iff_ne.mpr hne]; simp only [Bool.not_false, ↓reduceIte]
  ipm goal apply by hs_blk36_epilogue; ipm frame

private theorem hs_blk174_loop [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (sretPtr w0 x20 w5 w4 w2 w1 w3 : BitVec 64) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64),
      elemPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 →
      rest.length + 1 < 2 ^ 63 →
      (RustVecU8SliceOwn m.Block elemPtr .full (v :: rest) ∗ m.Heap pa sa ∗
        ((ptsToUninit elemPtr (24 * (rest.length + 1)) ∗ m.Heap pa sa) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 176
            [.int .w64 sretPtr, .int .w64 w0, .int .w64 x20, .int .w64 w5,
             .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 174
        [.int .w64 sretPtr, .int .w64 w0, .int .w64 x20, .int .w64 w5,
         .int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 w4, .int .w64 w2,
         .int .w64 w1, .int .w64 w3, .int .w64 (elemPtr + 8#64)] := by
  intro rest
  induction rest with
  | nil =>
    intro v elemPtr hbnd _
    ipm enter as [hsl, hheap, hcont]
    dsimp only [RustVecU8SliceOwn] at *
    ipm have [hv1, _hemp] from hyp hsl
    dsimp only [RustVecU8Own] at *
    ipm have ⟨pure eCap, pure eBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hv1
    rcases hp with ⟨_, hle, hc63, hbnz, _⟩
    ipm have hback consuming [hback] by Entails.of_eq vecBack_of_full
    ipm have hcap' consuming [hcap] by Entails.of_eq (by
      have : elemPtr + 8#64 + 18446744073709551608#64 = elemPtr := by bv_omega
      rw [this] : ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) =
        ptsToU64 (elemPtr + 8#64 + 18446744073709551608#64) .full (BitVec.ofNat 64 eCap))
    v5_ipm_do prog_steps_block
    by_cases hc0 : eCap = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte]
      ipm ctx clear [hback]
      v5_ipm_do prog_steps_block
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by
        have : elemPtr + 8#64 + 18446744073709551608#64 = elemPtr := by bv_omega
        rw [this] : ptsToUninit (elemPtr + 8#64 + 18446744073709551608#64) 8 = ptsToUninit elemPtr 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : BitVec.ofNat 64 eCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
      rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hvbs, hvrest, hvblk] from hyp hback
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update hvun consuming [hvbs, hvrest] by reclaim_vec_backing hle
      hs_exec 1, 4, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hvun, hvblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbnz⟩
        ipm frame
      ipm intro hheap'
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by
        have : elemPtr + 8#64 + 18446744073709551608#64 = elemPtr := by bv_omega
        rw [this] : ptsToUninit (elemPtr + 8#64 + 18446744073709551608#64) 8 = ptsToUninit elemPtr 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply hyp hcont; ipm frame
  | cons v2 rest2 ih =>
    intro v elemPtr hbnd hlt
    ipm enter as [hsl, hheap, hcont]
    ipm have [hv1, hrest] consuming [hsl] by
      (by rfl : RustVecU8SliceOwn m.Block elemPtr .full (v :: v2 :: rest2) =
        RustVecU8Own m.Block elemPtr .full v ∗ RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full (v2 :: rest2))
    ipm have ⟨pure eCap, pure eBuf, pure hp, hcap, hbuf, hlen, hback⟩ consuming [hv1] by
      (by dsimp only [RustVecU8Own]; exact Entails.rfl : RustVecU8Own m.Block elemPtr .full v ⊢ _)
    rcases hp with ⟨_, hle, hc63, hbnz, _⟩
    ipm have hback consuming [hback] by Entails.of_eq vecBack_of_full
    ipm have hcap' consuming [hcap] by Entails.of_eq (by
      have : elemPtr + 8#64 + 18446744073709551608#64 = elemPtr := by bv_omega
      rw [this] : ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) =
        ptsToU64 (elemPtr + 8#64 + 18446744073709551608#64) .full (BitVec.ofNat 64 eCap))
    have hsub : BitVec.ofNat 64 ((v2 :: rest2).length + 1) - 1#64 = BitVec.ofNat 64 (rest2.length + 1) :=
      ofNat64_sub_one (n := (v2 :: rest2).length + 1) (by simp) (by simp at hlt; omega)
    have hsub_ne : BitVec.ofNat 64 (rest2.length + 1) ≠ 0#64 :=
      ofNat64_ne_zero (by omega) (by simp at hlt; omega)
    have hptr_next : elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 := by bv_omega
    have hbnd_rest : (elemPtr + 24#64).toNat + 24 * (rest2.length + 1) ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hbnd
      have hadd : (elemPtr + 24#64).toNat = elemPtr.toNat + 24 := by
        rw [BitVec.toNat_add]; change (elemPtr.toNat + 24) % 2 ^ 64 = elemPtr.toNat + 24
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have hlt_rest : rest2.length + 1 < 2 ^ 63 := by simp only [List.length_cons] at hlt; omega
    have hmul_eq : 24 + 24 * (rest2.length + 1) = 24 * ((v2 :: rest2).length + 1) := by
      simp only [List.length_cons]; omega
    v5_ipm_do prog_steps_block
    by_cases hc0 : eCap = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte]
      ipm ctx clear [hback]
      v5_ipm_do prog_steps_block
      rw [hsub, beq_eq_false_iff_ne.mpr hsub_ne, hptr_next]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by
        have : elemPtr + 8#64 + 18446744073709551608#64 = elemPtr := by bv_omega
        rw [this] : ptsToUninit (elemPtr + 8#64 + 18446744073709551608#64) 8 = ptsToUninit elemPtr 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply by ih v2 (elemPtr + 24#64) hbnd_rest hlt_rest
      ipm goal split left [hrest]; · ipm frame
      ipm goal split left [hheap]; · ipm frame
      ipm intro [hurest, hheap2]
      ipm have huall consuming [hu24, hurest] by u_merge (m := 24) (n := 24 * (rest2.length + 1)) (k := 24 * ((v2 :: rest2).length + 1)) hmul_eq rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : BitVec.ofNat 64 eCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
      rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hvbs, hvrest, hvblk] from hyp hback
      v5_ipm_do prog_enter
      hs_step_ops
      ipm update hvun consuming [hvbs, hvrest] by reclaim_vec_backing hle
      hs_exec 1, 4, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hvun, hvblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbnz⟩
        ipm frame
      ipm intro hheap'
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      rw [hsub, beq_eq_false_iff_ne.mpr hsub_ne, hptr_next]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by
        have : elemPtr + 8#64 + 18446744073709551608#64 = elemPtr := by bv_omega
        rw [this] : ptsToUninit (elemPtr + 8#64 + 18446744073709551608#64) 8 = ptsToUninit elemPtr 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply by ih v2 (elemPtr + 24#64) hbnd_rest hlt_rest
      ipm goal split left [hrest]; · ipm frame
      ipm goal split left [hheap']; · ipm frame
      ipm intro [hurest, hheap2]
      ipm have huall consuming [hu24, hurest] by u_merge (m := 24) (n := 24 * (rest2.length + 1)) (k := 24 * ((v2 :: rest2).length + 1)) hmul_eq rfl
      ipm goal apply hyp hcont; ipm frame

/-- Shared `SessionRecord` drop epilogue (`b169..b177 → b178 → b36 → b37`). -/
theorem hs_blk169_drop_sr [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) (hw0 : w0 ≠ (-3#64 : BitVec 64))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (SessionRecordRawOwn m.Block (ab 0 + 0x128#64) .full prev curr ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (ab 0 + 0x128#64) 368 ∗
        ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 169
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4,
       .int .w64 w2, .int .w64 w1, .int .w64 w3, .int .w64 (ab 0 + 0x80#64)] := by
  ipm enter as [hsr, hsret, hheap, hret]
  dsimp only [SessionRecordRawOwn] at *
  ipm have [pure _hsrB, hprev, hcurr] from hyp hsr
  have hdrop_prev : ∀ (x20 : BitVec 64),
      (RustVecVecU8Own m.Block (ab 0 + 0x128#64) .full prev ∗
        ptsToUninit (ab 0 + 0x140#64) 344 ∗ ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
        ((ptsToUninit (ab 0 + 0x128#64) 368 ∗
          ptsToU64 sretPtr .full w0 ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
          m.Heap pa sa) -∗ retPost [])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 171
        [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4,
         .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
    intro _x20
    ipm enter as [hpv, hcu, hsr2, hhp, hrt]
    dsimp only [RustVecVecU8Own] at *
    ipm have ⟨pure pCap, pure pBuf, pure hpvP, hpc, hpb, hpl, hpback⟩ from hyp hpv
    rcases hpvP with ⟨_, hpLe, hp63, hp24, hpNz, hpAl, hpBnd⟩
    ipm have hpb' consuming [hpb] by Entails.of_eq (by rw [ab_add (ab 0) (a := 0x128) (b := 8) (c := 0x130) rfl] : ptsToU64 (ab 0 + 0x128#64 + 8#64) .full pBuf = ptsToU64 (ab 0 + 0x130#64) .full pBuf)
    ipm have hpl' consuming [hpl] by Entails.of_eq (by rw [ab_add (ab 0) (a := 0x128) (b := 16) (c := 0x138) rfl] : ptsToU64 (ab 0 + 0x128#64 + 16#64) .full (BitVec.ofNat 64 prev.length) = ptsToU64 (ab 0 + 0x138#64) .full (BitVec.ofNat 64 prev.length))
    have hfinish : (ptsToU64 (ab 0 + 0x128#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 0x130#64) .full pBuf ∗ ptsToU64 (ab 0 + 0x138#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
        ptsToUninit (ab 0 + 0x140#64) 344 ∗ ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
        ((ptsToUninit (ab 0 + 0x128#64) 368 ∗
          ptsToU64 sretPtr .full w0 ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
          m.Heap pa sa) -∗ retPost [])) ⊢
        hsWpBlock pl ctx m pops sops ab retPost tailPost 176
          [.int .w64 sretPtr, .int .w64 w0, .int .w64 pBuf, .int .w64 w5,
           .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
      ipm enter as [hcc, hbb, hll, hbk, hcu2, hsr3, hhp2, hrt2]
      v5_ipm_do prog_steps_block
      by_cases hc0 : pCap = 0
      · subst hc0
        simp only [beq_self_eq_true, ↓reduceIte]
        ipm ctx clear [hbk]
        ipm update hu0 consuming [hcc] by u_reclaim8 _ _
        ipm update hu1 consuming [hbb] by u_reclaim8 _ _
        ipm update hu2 consuming [hll] by u_reclaim8 _ _
        ipm have hu12 consuming [hu0, hu1] by u_merge_ab (ab 0) 0x128 8 8 0x130
        ipm have hu24 consuming [hu12, hu2] by u_merge_ab (ab 0) 0x128 16 8 0x138
        ipm have hu368 consuming [hu24, hcu2] by u_merge_ab (ab 0) 0x128 24 344 0x140
        ipm goal apply by hs_blk178_epilogue _ _ _ _ _ _ _ _ _ _ hw0
        ipm goal split left [hsr3]; · ipm frame
        ipm intro [hsw0, hst40]
        ipm goal apply hyp hrt2; ipm frame
      · have hne0 : BitVec.ofNat 64 pCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
        rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
        ipm have [hbu, hbbk] from hyp hbk
        v5_ipm_do prog_enter
        hs_step_ops
        hs_exec 1, 4, 3, 0, (E.deallocOk pBuf (24 * pCap) pa sa), freeBlockNoRefundSpec, [hbu, hbbk, hhp2] by
          ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpNz⟩
          ipm frame
        ipm intro hhp3
        v5_ipm_do (dsimp only [wpOps]; prog_term)
        ipm update hu0 consuming [hcc] by u_reclaim8 _ _
        ipm update hu1 consuming [hbb] by u_reclaim8 _ _
        ipm update hu2 consuming [hll] by u_reclaim8 _ _
        ipm have hu12 consuming [hu0, hu1] by u_merge_ab (ab 0) 0x128 8 8 0x130
        ipm have hu24 consuming [hu12, hu2] by u_merge_ab (ab 0) 0x128 16 8 0x138
        ipm have hu368 consuming [hu24, hcu2] by u_merge_ab (ab 0) 0x128 24 344 0x140
        ipm goal apply by hs_blk178_epilogue _ _ _ _ _ _ _ _ _ _ hw0
        ipm goal split left [hsr3]; · ipm frame
        ipm intro [hsw0, hst40]
        ipm goal apply hyp hrt2; ipm frame
    v5_ipm_do prog_steps_block
    cases prev with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
      by_cases hc0 : pCap = 0
      · subst hc0
        simp only [↓reduceIte]
        ipm goal apply by hfinish; simp only [↓reduceIte]; ipm frame
      · simp only [hc0, ↓reduceIte, RustVecU8SliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
        ipm goal apply by hfinish; simp only [hc0, ↓reduceIte]; ipm frame
    | cons v0 vrest =>
      have hneL : BitVec.ofNat 64 (v0 :: vrest).length ≠ 0#64 :=
        ofNat64_ne_zero (by simp) (by omega)
      have hcNz : pCap ≠ 0 := by simp at hpLe; omega
      rw [beq_eq_false_iff_ne.mpr hneL]; simp only [Bool.false_eq_true, ↓reduceIte, hcNz]
      ipm have [hslice, htail, hblk] from hyp hpback
      v5_ipm_do prog_steps_block
      have hlen_eq : (v0 :: vrest).length = vrest.length + 1 := rfl
      rw [hlen_eq]
      ipm goal apply by hs_blk174_loop E ab retPost tailPost sretPtr w0 pBuf w5 w4 w2 w1 w3 pa sa vrest v0 pBuf (by simp at hpLe; omega) (by simp at hpLe; omega)
      ipm goal split left [hslice]; · ipm frame
      ipm goal split left [hhp]; · ipm frame
      ipm intro [hun1, hhp2]
      have hmerge_all : (ptsToUninit pBuf (24 * (vrest.length + 1)) ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (24 * (vrest.length + 1))) (24 * (pCap - (vrest.length + 1)))) ⊢
          ptsToUninit pBuf (24 * pCap) := by
        refine u_merge (m := 24 * (vrest.length + 1)) (n := 24 * (pCap - (vrest.length + 1))) (k := 24 * pCap) ?_ rfl
        simp at hpLe; omega
      ipm have hbu_all consuming [hun1, htail] by hmerge_all
      ipm goal apply by hfinish
      simp only [hcNz, ↓reduceIte, hlen_eq]
      ipm frame
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn] at *
    ipm have ⟨pure t336, pure ht336, htag, htail⟩ from hyp hcurr
    rcases ht336 with ⟨_, htlen⟩
    ipm have htag' consuming [htag] by Entails.of_eq (by rw [ab_add (ab 0) (a := 0x128) (b := 24) (c := 0x140) rfl] : ptsToU64 (ab 0 + 0x128#64 + 24#64) .full vecNoneNicheWord = ptsToU64 (ab 0 + 0x140#64) .full vecNoneNicheWord)
    ipm have htail' consuming [htail] by Entails.of_eq (by rw [ab_add (ab 0) (a := 0x128) (b := 24) (c := 0x140) rfl, ab_add (ab 0) (a := 0x140) (b := 8) (c := 0x148) rfl] : ptsTo (ab 0 + 0x128#64 + 24#64 + 8#64) .full t336 = ptsTo (ab 0 + 0x148#64) .full t336)
    v5_ipm_do prog_steps_block
    have hneg : vecNoneNicheWord + 1#64 = 0#64 := by dsimp [vecNoneNicheWord]
    rw [hneg]; simp only [beq_self_eq_true, ↓reduceIte]
    ipm update hu0 consuming [htag'] by u_reclaim8 _ _
    ipm update hu1 consuming [htail'] by ptsTo_reclaim_len 336 htlen
    ipm have hcu consuming [hu0, hu1] by u_merge_ab (ab 0) 0x140 8 336 0x148
    ipm goal apply by hdrop_prev 0#64; ipm frame
  | some sd =>
    dsimp only [OptSessionStructureOwn] at *
    ipm have hcurr' consuming [hcurr] by Entails.of_eq (by rw [ab_add (ab 0) (a := 0x128) (b := 24) (c := 0x140) rfl] : SessionStructureOwn m.Block (ab 0 + 0x128#64 + 24#64) .full sd = SessionStructureOwn m.Block (ab 0 + 0x140#64) .full sd)
    ipm have ⟨pure cap0, pure Rest, pure hcap0, hpeek, hrestS, hwand⟩ consuming [hcurr'] by
      LibsignalBinary.Proofs.Cli.RatchetEncrypt3.sessionStructure_peek_cap (ab 0 + 0x140#64) sd
    v5_ipm_do prog_steps_block
    have hne : BitVec.ofNat 64 cap0 + 1#64 ≠ 0#64 := ss_cap_ne_neg1 hcap0
    rw [beq_eq_false_iff_ne.mpr hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hss consuming [hpeek, hrestS, hwand] by
      Entails.trans (by sep_perm : (ptsToU64 (ab 0 + 0x140#64) .full (BitVec.ofNat 64 cap0) ∗ Rest ∗
        ((ptsToU64 (ab 0 + 0x140#64) .full (BitVec.ofNat 64 cap0) ∗ Rest) -∗ SessionStructureOwn m.Block (ab 0 + 0x140#64) .full sd)) ⊢
        (((ptsToU64 (ab 0 + 0x140#64) .full (BitVec.ofNat 64 cap0) ∗ Rest) -∗ SessionStructureOwn m.Block (ab 0 + 0x140#64) .full sd) ∗
        (ptsToU64 (ab 0 + 0x140#64) .full (BitVec.ofNat 64 cap0) ∗ Rest))) (sepImp_mp _ _)
    v5_ipm_do prog_enter
    hs_step_ops
    hs_exec 10, 12, 1, 0, (E.dropGlueSSOk (ab 0 + 0x140#64) sd pa sa), dropGlueSessionStructureSpec, [hss, hheap] by
      ipm goal split left []; · ipm goal pure; exact rfl
      ipm frame
    ipm intro [hcu, hheap']
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hdrop_prev 0#64; ipm frame

/-- Shared `kpkClone` dealloc + `SessionRecord` drop (`b152..b153, b168 → b169 → b178 → b36 → b37`). -/
theorem hs_blk152_drop_kpk [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) (hw0 : w0 ≠ (-3#64 : BitVec 64))
    (kpkPtr : BitVec 64) (kpkCap : Nat) (hkpkCap63 : kpkCap < 2 ^ 63) (hkpkNz : kpkPtr ≠ 0#64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (ab 0 + 1064#64) .full kpkPtr ∗
      ptsToU64 (ab 0 + 1072#64) .full (BitVec.ofNat 64 kpkCap) ∗
      (if kpkCap = 0 then emp else ptsToUninit kpkPtr kpkCap ∗ m.Block kpkPtr kpkCap) ∗
      ptsToUninit (ab 0 + 1465#64) 1 ∗
      SessionRecordRawOwn m.Block (ab 0 + 0x128#64) .full prev curr ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (ab 0 + 1064#64) 16 ∗ ptsToUninit (ab 0 + 1465#64) 1 ∗
        ptsToUninit (ab 0 + 0x128#64) 368 ∗
        ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 152
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4,
       .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  ipm enter as [hkptr, hkcap, hkbk, hflag, hsr, hsret, hheap, hret]
  v5_ipm_do prog_steps_block
  by_cases hc0 : kpkCap = 0
  · subst hc0
    have hfalse : (BitVec.ofNat 64 0 != 0#64) = false := rfl
    rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm ctx clear [hkbk]
    v5_ipm_do (prog_enter; dsimp only [wpOps]; prog_term)
    ipm goal apply by hs_blk169_drop_sr E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0 prev curr pa sa
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hsru, hsw0, hst40, hheap2]
    ipm update hu0 consuming [hkptr] by u_reclaim8 _ _
    ipm update hu1 consuming [hkcap] by u_reclaim8 _ _
    ipm have hu16 consuming [hu0, hu1] by u_merge_ab (ab 0) 1064 8 8 1072
    ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0 + 1465#64) (bs := Val.encodeLE .w8 (.int .w8 0#8)) (n := 1) rfl
    ipm frame; ipm intro hfu
    ipm goal apply hyp hret; ipm frame
  · have hne0 : (BitVec.ofNat 64 kpkCap != 0#64) = true := bne_iff_ne.mpr (ofNat64_ne_zero hc0 (by omega))
    rw [hne0]; simp only [↓reduceIte, hc0]
    ipm have [hku, hkblk] from hyp hkbk
    v5_ipm_do prog_enter
    hs_step_ops
    hs_exec 1, 4, 3, 0, (E.deallocOk kpkPtr kpkCap pa sa), freeBlockNoRefundSpec, [hku, hkblk, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkpkNz⟩
      ipm frame
    ipm intro hheap'
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hs_blk169_drop_sr E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0 prev curr pa sa
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap']; · ipm frame
    ipm intro [hsru, hsw0, hst40, hheap2]
    ipm update hu0 consuming [hkptr] by u_reclaim8 _ _
    ipm update hu1 consuming [hkcap] by u_reclaim8 _ _
    ipm have hu16 consuming [hu0, hu1] by u_merge_ab (ab 0) 1064 8 8 1072
    ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0 + 1465#64) (bs := Val.encodeLE .w8 (.int .w8 0#8)) (n := 1) rfl
    ipm frame; ipm intro hfu
    ipm goal apply hyp hret; ipm frame

/-- Shared `kyberCt` + `kpkClone` + `SessionRecord` error cleanup (`b150..b153, b168..b178 → b36 → b37`). -/
theorem hs_blk150_err_cleanup [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) (hw0 : w0 ≠ (-3#64 : BitVec 64))
    (kctPtr : BitVec 64) (kctCap : Nat) (hkctCap63 : kctCap < 2 ^ 63) (hkctNz : kctPtr ≠ 0#64)
    (kpkPtr : BitVec 64) (kpkCap : Nat) (hkpkCap63 : kpkCap < 2 ^ 63) (hkpkNz : kpkPtr ≠ 0#64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (ab 0 + 96#64) .full kctPtr ∗
      ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 kctCap) ∗
      (if kctCap = 0 then emp else ptsToUninit kctPtr kctCap ∗ m.Block kctPtr kctCap) ∗
      ptsToU64 (ab 0 + 1064#64) .full kpkPtr ∗
      ptsToU64 (ab 0 + 1072#64) .full (BitVec.ofNat 64 kpkCap) ∗
      (if kpkCap = 0 then emp else ptsToUninit kpkPtr kpkCap ∗ m.Block kpkPtr kpkCap) ∗
      ptsToUninit (ab 0 + 1465#64) 1 ∗
      SessionRecordRawOwn m.Block (ab 0 + 0x128#64) .full prev curr ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 1064#64) 16 ∗
        ptsToUninit (ab 0 + 1465#64) 1 ∗ ptsToUninit (ab 0 + 0x128#64) 368 ∗
        ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 150
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w5, .int .w64 w4,
       .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  ipm enter as [hctptr, hctcap, hctbk, hkptr, hkcap, hkbk, hflag, hsr, hsret, hheap, hret]
  v5_ipm_do prog_steps_block
  by_cases hc0 : kctCap = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm ctx clear [hctbk]
    ipm goal apply by hs_blk152_drop_kpk E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0 kpkPtr kpkCap hkpkCap63 hkpkNz prev curr pa sa
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hkcap]; · ipm frame
    ipm goal split left [hkbk]; · ipm frame
    ipm goal split left [hflag]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hku16, hfu, hsru, hsw0, hst40, hheap2]
    ipm update hu0 consuming [hctptr] by u_reclaim8 _ _
    ipm update hu1 consuming [hctcap] by u_reclaim8 _ _
    ipm have hcu16 consuming [hu0, hu1] by u_merge_ab (ab 0) 96 8 8 104
    ipm goal apply hyp hret; ipm frame
  · have hne0 : BitVec.ofNat 64 kctCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
    rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
    ipm have [hctu, hctblk] from hyp hctbk
    v5_ipm_do prog_enter
    hs_step_ops
    hs_exec 1, 4, 3, 0, (E.deallocOk kctPtr kctCap pa sa), freeBlockNoRefundSpec, [hctu, hctblk, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkctNz⟩
      ipm frame
    ipm intro hheap'
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hs_blk152_drop_kpk E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0 kpkPtr kpkCap hkpkCap63 hkpkNz prev curr pa sa
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hkcap]; · ipm frame
    ipm goal split left [hkbk]; · ipm frame
    ipm goal split left [hflag]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap']; · ipm frame
    ipm intro [hku16, hfu, hsru, hsw0, hst40, hheap2]
    ipm update hu0 consuming [hctptr] by u_reclaim8 _ _
    ipm update hu1 consuming [hctcap] by u_reclaim8 _ _
    ipm have hcu16 consuming [hu0, hu1] by u_merge_ab (ab 0) 96 8 8 104
    ipm goal apply hyp hret; ipm frame

/-- Shared `kpkClone` + error-word reload + `SessionRecord` drop (`b167..b178 → b36 → b37`). -/
theorem hs_blk167_err_kpk [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr w0 w1 w2 w3 w4 w5 : BitVec 64) (hw0 : w0 ≠ (-3#64 : BitVec 64))
    (kpkPtr : BitVec 64) (kpkCap : Nat) (hkpkCap63 : kpkCap < 2 ^ 63) (hkpkNz : kpkPtr ≠ 0#64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (ab 0 + 2360#64) .full w2 ∗
      ptsToU64 (ab 0 + 2368#64) .full w3 ∗
      ptsToU64 (ab 0 + 2376#64) .full w4 ∗
      ptsToU64 (ab 0 + 2384#64) .full w5 ∗
      ptsToU64 (ab 0 + 1064#64) .full kpkPtr ∗
      ptsToU64 (ab 0 + 1072#64) .full (BitVec.ofNat 64 kpkCap) ∗
      (if kpkCap = 0 then emp else ptsToUninit kpkPtr kpkCap ∗ m.Block kpkPtr kpkCap) ∗
      ptsToUninit (ab 0 + 1465#64) 1 ∗
      SessionRecordRawOwn m.Block (ab 0 + 0x128#64) .full prev curr ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (ab 0 + 2360#64) 32 ∗ ptsToUninit (ab 0 + 1064#64) 16 ∗
        ptsToUninit (ab 0 + 1465#64) 1 ∗ ptsToUninit (ab 0 + 0x128#64) 368 ∗
        ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 167
      [.int .w64 sretPtr, .int .w64 w0, .int .w64 w1, .int .w64 (ab 0 + 0x80#64)] := by
  ipm enter as [hw2, hw3, hw4, hw5, hkptr, hkcap, hkbk, hflag, hsr, hsret, hheap, hret]
  v5_ipm_do prog_steps_block
  by_cases hc0 : kpkCap = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm ctx clear [hkbk]
    ipm goal apply by hs_blk169_drop_sr E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0 prev curr pa sa
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [hsru, hsw0, hst40, hheap2]
    ipm update he0 consuming [hw2] by u_reclaim8 _ _
    ipm update he1 consuming [hw3] by u_reclaim8 _ _
    ipm update he2 consuming [hw4] by u_reclaim8 _ _
    ipm update he3 consuming [hw5] by u_reclaim8 _ _
    ipm have he01 consuming [he0, he1] by u_merge_ab (ab 0) 2360 8 8 2368
    ipm have he02 consuming [he01, he2] by u_merge_ab (ab 0) 2360 16 8 2376
    ipm have he32 consuming [he02, he3] by u_merge_ab (ab 0) 2360 24 8 2384
    ipm update hu0 consuming [hkptr] by u_reclaim8 _ _
    ipm update hu1 consuming [hkcap] by u_reclaim8 _ _
    ipm have hu16 consuming [hu0, hu1] by u_merge_ab (ab 0) 1064 8 8 1072
    ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0 + 1465#64) (bs := Val.encodeLE .w8 (.int .w8 0#8)) (n := 1) rfl
    ipm frame; ipm intro hfu
    ipm goal apply hyp hret; ipm frame
  · have hne0 : BitVec.ofNat 64 kpkCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
    rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
    ipm have [hku, hkblk] from hyp hkbk
    v5_ipm_do prog_enter
    hs_step_ops
    hs_exec 1, 4, 3, 0, (E.deallocOk kpkPtr kpkCap pa sa), freeBlockNoRefundSpec, [hku, hkblk, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkpkNz⟩
      ipm frame
    ipm intro hheap'
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hs_blk169_drop_sr E retPost tailPost sretPtr w0 w1 w2 w3 w4 w5 hw0 prev curr pa sa
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap']; · ipm frame
    ipm intro [hsru, hsw0, hst40, hheap2]
    ipm update he0 consuming [hw2] by u_reclaim8 _ _
    ipm update he1 consuming [hw3] by u_reclaim8 _ _
    ipm update he2 consuming [hw4] by u_reclaim8 _ _
    ipm update he3 consuming [hw5] by u_reclaim8 _ _
    ipm have he01 consuming [he0, he1] by u_merge_ab (ab 0) 2360 8 8 2368
    ipm have he02 consuming [he01, he2] by u_merge_ab (ab 0) 2360 16 8 2376
    ipm have he32 consuming [he02, he3] by u_merge_ab (ab 0) 2360 24 8 2384
    ipm update hu0 consuming [hkptr] by u_reclaim8 _ _
    ipm update hu1 consuming [hkcap] by u_reclaim8 _ _
    ipm have hu16 consuming [hu0, hu1] by u_merge_ab (ab 0) 1064 8 8 1072
    ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0 + 1465#64) (bs := Val.encodeLE .w8 (.int .w8 0#8)) (n := 1) rfl
    ipm frame; ipm intro hfu
    ipm goal apply hyp hret; ipm frame

/-- Shared DH-stage `secrets` + `kpkClone` + `SessionRecord` error cleanup (`b164..b168 → b169`). -/
theorem hs_blk164_err_cleanup [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr baseW1 tagByte w0 w2 w3 w4 w5 secBase : BitVec 64)
    (hw0 : w0 ≠ (-3#64 : BitVec 64))
    (secPtr : BitVec 64) (secCap : Nat) (hsecCap63 : secCap < 2 ^ 63) (hsecNz : secPtr ≠ 0#64)
    (kpkPtr : BitVec 64) (kpkCap : Nat) (hkpkCap63 : kpkCap < 2 ^ 63) (hkpkNz : kpkPtr ≠ 0#64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ptsToU64 (secBase + 18446744073709551568#64) .full (BitVec.ofNat 64 secCap) ∗
      ptsToU64 (secBase + 18446744073709551576#64) .full secPtr ∗
      (if secCap = 0 then emp else ptsToUninit secPtr secCap ∗ m.Block secPtr secCap) ∗
      ptsToU64 (ab 0 + 2360#64) .full w2 ∗
      ptsToU64 (ab 0 + 2368#64) .full w3 ∗
      ptsToU64 (ab 0 + 2376#64) .full w4 ∗
      ptsToU64 (ab 0 + 2384#64) .full w5 ∗
      ptsToU64 (ab 0 + 1064#64) .full kpkPtr ∗
      ptsToU64 (ab 0 + 1072#64) .full (BitVec.ofNat 64 kpkCap) ∗
      (if kpkCap = 0 then emp else ptsToUninit kpkPtr kpkCap ∗ m.Block kpkPtr kpkCap) ∗
      ptsToUninit (ab 0 + 1465#64) 1 ∗
      SessionRecordRawOwn m.Block (ab 0 + 0x128#64) .full prev curr ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa sa ∗
      ((ptsToUninit (secBase + 18446744073709551568#64) 8 ∗
        ptsToUninit (secBase + 18446744073709551576#64) 8 ∗
        ptsToUninit (ab 0 + 2360#64) 32 ∗ ptsToUninit (ab 0 + 1064#64) 16 ∗
        ptsToUninit (ab 0 + 1465#64) 1 ∗ ptsToUninit (ab 0 + 0x128#64) 368 ∗
        ptsToU64 sretPtr .full w0 ∗
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 (baseW1 ||| (tagByte &&& 255#64)) ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 164
      [.int .w64 baseW1, .int .w64 sretPtr, .int .w64 secBase, .int .w64 w0, .int .w64 tagByte] := by
  ipm enter as [hsc, hsp, hsbk, hw2, hw3, hw4, hw5, hkptr, hkcap, hkbk, hflag, hsr, hsret, hheap, hret]
  v5_ipm_do prog_steps_block
  by_cases hc0 : secCap = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm ctx clear [hsbk]
    ipm goal apply by hs_blk167_err_kpk E retPost tailPost sretPtr w0 (baseW1 ||| (tagByte &&& 255#64)) w2 w3 w4 w5 hw0 kpkPtr kpkCap hkpkCap63 hkpkNz prev curr pa sa
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hkcap]; · ipm frame
    ipm goal split left [hkbk]; · ipm frame
    ipm goal split left [hflag]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap]; · ipm frame
    ipm intro [he32, hku16, hfu, hsru, hsw0, hst40, hheap2]
    ipm update hscu consuming [hsc] by u_reclaim8 _ _
    ipm update hspu consuming [hsp] by u_reclaim8 _ _
    ipm goal apply hyp hret; ipm frame
  · have hne0 : BitVec.ofNat 64 secCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
    rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
    ipm have [hsu, hsblk] from hyp hsbk
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_enter
    hs_step_ops
    hs_exec 1, 4, 3, 0, (E.deallocOk secPtr secCap pa sa), freeBlockNoRefundSpec, [hsu, hsblk, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsecNz⟩
      ipm frame
    ipm intro hheap'
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hs_blk167_err_kpk E retPost tailPost sretPtr w0 (baseW1 ||| (tagByte &&& 255#64)) w2 w3 w4 w5 hw0 kpkPtr kpkCap hkpkCap63 hkpkNz prev curr pa sa
    ipm goal split left [hw2]; · ipm frame
    ipm goal split left [hw3]; · ipm frame
    ipm goal split left [hw4]; · ipm frame
    ipm goal split left [hw5]; · ipm frame
    ipm goal split left [hkptr]; · ipm frame
    ipm goal split left [hkcap]; · ipm frame
    ipm goal split left [hkbk]; · ipm frame
    ipm goal split left [hflag]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap']; · ipm frame
    ipm intro [he32, hku16, hfu, hsru, hsw0, hst40, hheap2]
    ipm update hscu consuming [hsc] by u_reclaim8 _ _
    ipm update hspu consuming [hsp] by u_reclaim8 _ _
    ipm goal apply hyp hret; ipm frame

end HsCleanupBlocks

/-! ## 5. Stage 1: Prologue & Pre-Checks (`b0..b35`, `b38` → `b39` or error) -/

/-- Pending `SessionRecordRawOwn` handoff at `b39`: `b39` writes the 4 header words
    `[prevCap, prevBuf, prevLen, currWord0]` into `dstSr + 0..32` (`ab 0 + 0x128..0x148`)
    and applies the wand to obtain `SessionRecordRawOwn block dstSr .full prev curr`. -/
@[expose] def SessionRecordPendingOwn (block : BitVec 64 → Nat → SepProp)
    (dstSr prevCap prevBuf prevLen currWord0 : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ptsToUninit dstSr 32 ∗
  ((ptsToU64 dstSr .full prevCap ∗ ptsToU64 (dstSr + 8#64) .full prevBuf ∗
    ptsToU64 (dstSr + 16#64) .full prevLen ∗ ptsToU64 (dstSr + 24#64) .full currWord0) -∗
   SessionRecordRawOwn block dstSr .full prev curr)

section HsStage1Prechecks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}

private theorem split_ptsTo_32_8_8_16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU64 p dq (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) dq (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word64_dq p dq (n := 24) hl,
      split_ptsTo_word64_dq (p + 8#64) dq (n := 16) (by simp [hl]),
      split_ptsTo_word128_dq ((p + 8#64) + 8#64) dq (n := 0) (by simp [hl]),
      List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 8).drop 16).length = 0),
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem join_ptsTo_32_8_8_16 (p : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 32) :
    (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) =
    ptsTo p .full bs :=
  (split_ptsTo_32_8_8_16 p .full hl).symm

private theorem reclaim_boxed32Trust {futPtr s a k : BitVec 64} {d st : BitVec 8} :
    BoxedFuture32TrustOwn m.Block futPtr s a k d st ⊢
      ⌜futPtr ≠ 0#64⌝ ∗ |==> (ptsToUninit futPtr 32 ∗ m.Block futPtr 32) := by
  dsimp only [BoxedFuture32TrustOwn]
  ipm enter as [pure hp, h0, h1, h2, h3, h4, h5, hblk]
  ipm goal split left []; · ipm goal pure; exact hp.1
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim8 _ _
  ipm update u3 consuming [h3] by ptsTo_reclaim_len (bs := [st]) 1 rfl
  ipm update u4 consuming [h4] by ptsTo_reclaim_len (bs := [d]) 1 rfl
  ipm have u01 consuming [u0, u1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
  ipm have u02 consuming [u01, u2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
  ipm have u34 consuming [u3, u4] by u_merge_ab futPtr 24 1 1 25
  ipm have u35 consuming [u34, h5] by u_merge_ab futPtr 24 2 6 26
  ipm have u32 consuming [u02, u35] by u_merge (m := 24) (n := 8) (k := 32) rfl rfl
  ipm update intro; ipm frame

private theorem reclaim_boxed24Addr {futPtr s a : BitVec 64} {st : BitVec 8} :
    BoxedFuture24AddrOwn m.Block futPtr s a st ⊢
      ⌜futPtr ≠ 0#64⌝ ∗ |==> (ptsToUninit futPtr 24 ∗ m.Block futPtr 24) := by
  dsimp only [BoxedFuture24AddrOwn]
  ipm enter as [pure hp, h0, h1, h2, h3, hblk]
  ipm goal split left []; · ipm goal pure; exact hp.1
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by ptsTo_reclaim_len (bs := [st]) 1 rfl
  ipm have u01 consuming [u0, u1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
  ipm have u23 consuming [u2, h3] by u_merge_ab futPtr 16 1 7 17
  ipm have u24 consuming [u01, u23] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
  ipm update intro; ipm frame

private def LoadPollPostWand (block : BitVec 64 → Nat → SepProp) (sretPtr dstSr : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)))
    (w0 : BitVec 64) (bs48 bs312 : List (BitVec 8)) : SepProp :=
  match res with
  | none =>
      ⌜w0 = resultOkNeg2Word ∧ word64OfBytesLE bs48 0 ≠ (-3#64 : BitVec 64)⌝ ∗
      ((ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗
        ptsTo (sretPtr + 8#64) .full (bs48.drop 8)) -∗
       SignalProtocolErrorAnyOwn block sretPtr .full)
  | some none => ⌜w0 = vecNoneNicheWord⌝
  | some (some (prev, curr)) =>
      ⌜IsVecCapWord w0⌝ ∗
      ((ptsToU64 dstSr .full w0 ∗ ptsTo (dstSr + 8#64) .full (bs48 ++ bs312)) -∗
       SessionRecordRawOwn block dstSr .full prev curr)

private theorem unpack_loadSessionPollResult (block : BitVec 64 → Nat → SepProp)
    (src sretPtr dstSr : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hdst368 : dstSr.toNat + 368 ≤ 2 ^ 64) :
    LoadSessionPollResultOwn block src res ⊢
      ∃ₛ (w0 : BitVec 64) (bs48 bs312 : List (BitVec 8)),
        ⌜w0 ≠ (-3#64 : BitVec 64) ∧ bs48.length = 48 ∧ bs312.length = 312⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bs48 ∗ ptsTo (src + 56#64) .full bs312 ∗
        LoadPollPostWand block sretPtr dstSr res w0 bs48 bs312 := by
  cases res with
  | none =>
    dsimp only [LoadSessionPollResultOwn, LoadPollPostWand]
    refine sepExists_elim fun tail312 => pure_sepConj_elim_left fun ⟨_, hl312⟩ => ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (relocHead_speAny block (src + 8#64) sretPtr hsret48))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun wSpe => sepExists_elim fun bs40 => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜RatchetEncrypt1.IsNonReadyPollWord wSpe ∧ bs40.length = 40⌝ ∗
      (ptsToU64 src .full resultOkNeg2Word ∗ ptsToU64 (src + 8#64) .full wSpe ∗
       ptsTo ((src + 8#64) + 8#64) .full bs40 ∗
       ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
         SignalProtocolErrorAnyOwn block sretPtr .full) ∗
       ptsTo (src + 56#64) .full tail312)) ?_
    refine pure_sepConj_elim_left fun ⟨hwSpe, hl40⟩ => ?_
    let bs48 := leBytes64 wSpe ++ bs40
    have hl48 : bs48.length = 48 := by simp [bs48, hl40]
    have hw0_bs : word64OfBytesLE bs48 0 = wSpe := AtomSep.word64OfBytesLE_append_leBytes64_zero wSpe bs40
    have hdrop_bs : bs48.drop 8 = bs40 := by
      dsimp only [bs48]
      rw [List.drop_append, List.drop_of_length_le (by rfl : (leBytes64 wSpe).length ≤ 8),
          List.nil_append, show (leBytes64 wSpe).length = 8 from rfl, Nat.sub_self, List.drop_zero]
    have hp48 : (ptsToU64 (src + 8#64) .full wSpe ∗ ptsTo ((src + 8#64) + 8#64) .full bs40) =
        ptsTo (src + 8#64) .full bs48 :=
      (ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := leBytes64 wSpe) (bs2 := bs40) (by simp [hl40])).symm
    refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine Entails.trans ?_ (sepExists_intro _ tail312)
    rw [pure_eq_emp ⟨by decide, hl48, hl312⟩, emp_sepConj, hw0_bs, hdrop_bs,
        pure_eq_emp ⟨rfl, hwSpe.2⟩, emp_sepConj]
    rw [show (ptsToU64 src .full resultOkNeg2Word ∗ ptsToU64 (src + 8#64) .full wSpe ∗
        ptsTo ((src + 8#64) + 8#64) .full bs40 ∗
        ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn block sretPtr .full) ∗
        ptsTo (src + 56#64) .full tail312) =
      (ptsToU64 src .full resultOkNeg2Word ∗
        (ptsToU64 (src + 8#64) .full wSpe ∗ ptsTo ((src + 8#64) + 8#64) .full bs40) ∗
        ptsTo (src + 56#64) .full tail312 ∗
        ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
          SignalProtocolErrorAnyOwn block sretPtr .full)) by sep_perm]
    rw [hp48]; exact Entails.rfl
  | some sessOpt =>
    cases sessOpt with
    | none =>
      dsimp only [LoadSessionPollResultOwn, LoadPollPostWand]
      refine sepExists_elim fun tail360 => pure_sepConj_elim_left fun ⟨_, hl360⟩ => ?_
      have hsp360 := ptsTo_append (addr := src + 8#64) (dq := .full)
        (bs1 := tail360.take 48) (bs2 := tail360.drop 48) (by simp [hl360])
      rw [List.take_append_drop, show BitVec.ofNat 64 (tail360.take 48).length = 48#64 by simp [hl360],
          show (src + 8#64) + 48#64 = src + 56#64 by bv_omega] at hsp360
      rw [hsp360]
      refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
      refine Entails.trans ?_ (sepExists_intro _ (tail360.take 48))
      refine Entails.trans ?_ (sepExists_intro _ (tail360.drop 48))
      rw [pure_eq_emp ⟨by decide, by simp [hl360], by simp [hl360]⟩, emp_sepConj,
          pure_eq_emp rfl, sepConj_emp]
      sep_perm
    | some pcPair =>
      rcases pcPair with ⟨prev, curr⟩
      dsimp only [LoadSessionPollResultOwn, LoadPollPostWand]
      refine Entails.trans (relocHead_sessionRecordRawOwn block prev curr src dstSr hdst368) ?_
      refine sepExists_elim fun wSr => sepExists_elim fun bs360 => pure_sepConj_elim_left fun ⟨hwSr, hl360⟩ => ?_
      have hsp360 := ptsTo_append (addr := src + 8#64) (dq := .full)
        (bs1 := bs360.take 48) (bs2 := bs360.drop 48) (by simp [hl360])
      rw [List.take_append_drop, show BitVec.ofNat 64 (bs360.take 48).length = 48#64 by simp [hl360],
          show (src + 8#64) + 48#64 = src + 56#64 by bv_omega] at hsp360
      rw [hsp360]
      conv in (ptsTo (dstSr + 8#64) .full bs360) => rw [← List.take_append_drop 48 bs360]
      refine Entails.trans ?_ (sepExists_intro _ wSr)
      refine Entails.trans ?_ (sepExists_intro _ (bs360.take 48))
      refine Entails.trans ?_ (sepExists_intro _ (bs360.drop 48))
      rw [pure_eq_emp ⟨hwSr.2.2, by simp [hl360], by simp [hl360]⟩, emp_sepConj,
          pure_eq_emp hwSr, emp_sepConj]
      sep_perm

private theorem initLocals_borrow_d0 (pl : LinkPlacement) (spF r l s i b : BitVec 64) :
    InitiateLocals pl spF r l s i b ⊢
      ptsToU64 (spF + 0xd0#64) .full r ∗
      (ptsToU64 (spF + 0xd0#64) .full r -∗ InitiateLocals pl spF r l s i b) := by
  unfold InitiateLocals
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

private theorem initLocals_borrow_100_120 (pl : LinkPlacement) (spF r l s i b : BitVec 64) :
    InitiateLocals pl spF r l s i b ⊢
      (ptsToU64 (spF + 0x100#64) .full b ∗ ptsToU64 (spF + 0x120#64) .full (b + 0x78#64)) ∗
      ((ptsToU64 (spF + 0x100#64) .full b ∗ ptsToU64 (spF + 0x120#64) .full (b + 0x78#64)) -∗
        InitiateLocals pl spF r l s i b) := by
  unfold InitiateLocals
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

private theorem initLocals_borrow_d0_e0_e8 (pl : LinkPlacement) (spF r l s i b : BitVec 64) :
    InitiateLocals pl spF r l s i b ⊢
      (ptsToU64 (spF + 0xd0#64) .full r ∗ ptsToU64 (spF + 0xe0#64) .full s ∗
       ptsToU64 (spF + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id)) ∗
      ((ptsToU64 (spF + 0xd0#64) .full r ∗ ptsToU64 (spF + 0xe0#64) .full s ∗
        ptsToU64 (spF + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id)) -∗
        InitiateLocals pl spF r l s i b) := by
  unfold InitiateLocals
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

theorem sepForall1_elim {α : Type} {P : α → SepProp} (a : α) :
    (∀ₛ x, P x) ⊢ P a :=
  AtomSep.sepForall_elim P a

theorem sepForall2_elim {α β : Type} {P : α → β → SepProp} (a : α) (b : β) :
    (∀ₛ x y, P x y) ⊢ P a b :=
  Entails.trans (AtomSep.sepForall_elim _ a) (AtomSep.sepForall_elim _ b)

theorem sepForall7_elim {α β γ δ ε ζ η : Type} {P : α → β → γ → δ → ε → ζ → η → SepProp}
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) (f : ζ) (g : η) :
    (∀ₛ x1 x2 x3 x4 x5 x6 x7, P x1 x2 x3 x4 x5 x6 x7) ⊢ P a b c d e f g :=
  Entails.trans (AtomSep.sepForall_elim _ a)
    (Entails.trans (AtomSep.sepForall_elim _ b)
      (Entails.trans (AtomSep.sepForall_elim _ c)
        (Entails.trans (AtomSep.sepForall_elim _ d)
          (Entails.trans (AtomSep.sepForall_elim _ e)
            (Entails.trans (AtomSep.sepForall_elim _ f) (AtomSep.sepForall_elim _ g))))))

/-- `b22 → b36 → b37`: untrusted identity error path (`String::clone` + `UntrustedIdentity`). -/
private theorem hs_blk22_untrusted_err (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR : Dfrac} {rName : List (BitVec 8)} {rDev : BitVec 8} {pa sa : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0)
    (hrnLen : rName.length ≤ 8180)
    (hpa : 523712 ≤ pa) (hsa : 32 ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 5632#64) 32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ m.Heap pa sa ∗
      (∀ₛ pa' sa' : Nat,
        (⌜pa - 523712 ≤ pa' ∧ sa - 32 ≤ sa'⌝ ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit (ab 0 + 5632#64) 32 ∗
          PollReadyUnitResultOwn m.Block sretPtr false ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          m.Heap pa' sa') -∗ retPost [])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 22
      [.int .w64 sretPtr, .int .w64 (ab 0 + 2224#64)] := by
  ipm enter as [hloc, hsret, hu32, hrem, hheap, hret]
  have hmc : mallocPhysCost rName.length ≤ pa := Nat.le_trans (mallocPhysCost_le_of_le_8180 hrnLen) hpa
  have hsc : mallocSlotsCost rName.length ≤ sa := Nat.le_trans (mallocSlotsCost_le_32 rName.length) hsa
  have hrnMax : rName.length ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; omega
  ipm have [hu24, hu8] consuming [hu32] by u_split_ab (ab 0) 5632 24 8 5656
  v5_ipm_do prog_enter
  v5_ipm_do (repeat prog_pure)
  -- At Op.load (ElimUninit available): materialize `ab 0 + 5656..5664`!
  ipm update exists pad8, [pure hl8, hpad8] from hyp hu8
  rcases pad8 with _ | ⟨b0, pad7S⟩
  · simp at hl8
  have hl7S : pad7S.length = 7 := by simp at hl8; omega
  ipm have [h5656_0, h5657_7] consuming [hpad8] by Entails.of_eq (by
    dsimp only [ptsToU8]
    simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := ab 0 + 5656#64) (dq := .full) (bs1 := [b0]) (bs2 := pad7S) (by simp [hl7S]) :
    ptsTo (ab 0 + 5656#64) .full (b0 :: pad7S) =
      (ptsToU8 (ab 0 + 5656#64) .full b0 ∗ ptsTo (ab 0 + 5657#64) .full pad7S))
  ipm have [hrem_u, hlocW] consuming [hloc] by initLocals_borrow_d0 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm have ⟨pure pad7R, pure hremP, hremVec, hremDev, hremPad⟩ consuming [hrem] by
    (by dsimp only [CliAddressOwn]; exact Entails.rfl : CliAddressOwn m.Block remotePtr dqR rName rDev ⊢ _)
  rcases hremP with ⟨hrem32, hl7R⟩
  hs_step_ops
  hs_sret 5, 9, 1, (E.strCloneOk remotePtr (ab 0 + 5632#64) dqR rName pa sa), stringCloneVecSpec, [hu24, hremVec, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hremNe, hremAl, ab0_ne_zero hab (by decide) (by decide), ab0_mod8 hab (by decide) (by decide), ab0_bound hab (by decide), hrnMax, hmc, hsc⟩
    ipm frame
  ipm intro ⟨pure pa', pure sa', pure hpa', hremVec', hclone, hheap'⟩
  ipm have ⟨pure capC, pure bufC, pure hclP, hcCap, hcBuf, hcLen, hcBack⟩ consuming [hclone] by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl : RustVecU8Own m.Block (ab 0 + 5632#64) .full rName ⊢ _)
  rcases hclP with ⟨_, hleC, hc63C, hneC, hbndC⟩
  ipm have hcBack consuming [hcBack] by Entails.of_eq vecBack_of_full
  ipm have hcBuf' consuming [hcBuf] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64) .full bufC = ptsToU64 (ab 0 + 5640#64) .full bufC)
  ipm have hcLen' consuming [hcLen] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl] : ptsToU64 (ab 0 + 5632#64 + 16#64) .full (BitVec.ofNat 64 rName.length) = ptsToU64 (ab 0 + 5648#64) .full (BitVec.ofNat 64 rName.length))
  v5_ipm_do ((repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_load; (repeat prog_pure); prog_store; (repeat prog_pure))
  -- Now at `Op.load .w64` from `ab 0 + 5656#64`: merge `[rDev]` and `pad7S` into `ptsToU64`!
  ipm goal apply by hs_pack_sep (by
    have h1 := ptsTo_append (addr := ab 0 + 5656#64) (dq := .full) (bs1 := [rDev]) (bs2 := pad7S) (by simp [hl7S])
    rw [List.singleton_append, show ([rDev] : List (BitVec 8)).length = 1 from rfl] at h1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    dsimp only [ptsToU8, ptsToU64, Val.encodeLE, Val.asInt]
    simp only [↓reduceDIte]
    rw [← h1, leBytes64_word64_exact (by simp [hl7S])]; exact Entails.rfl :
    (ptsTo (ab 0 + 5656#64) .full (Val.encodeLE .w8 (.int .w8 rDev)) ∗ ptsTo (ab 0 + 5657#64) .full pad7S) ⊢
      ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (rDev :: pad7S) 0))
  ipm frame; ipm intro hdevWord
  hs_step_ops
  -- Now at `b36`!
  ipm goal apply by hs_blk36_epilogue
  ipm goal split left [hsret]; · ipm frame
  ipm intro [hsw0, hst40]
  -- Reclaim `ab 0 + 5632..5664` back to `ptsToUninit (ab 0 + 5632#64) 32`
  ipm update hu0 consuming [hcCap] by u_reclaim8 _ _
  ipm update hu1 consuming [hcBuf'] by u_reclaim8 _ _
  ipm update hu2 consuming [hcLen'] by u_reclaim8 _ _
  ipm update hu3 consuming [hdevWord] by u_reclaim8 _ _
  ipm have hu01 consuming [hu0, hu1] by u_merge_ab (ab 0) 5632 8 8 5640
  ipm have hu02 consuming [hu01, hu2] by u_merge_ab (ab 0) 5632 16 8 5648
  ipm have hu32' consuming [hu02, hu3] by u_merge_ab (ab 0) 5632 24 8 5656
  -- Repack `InitiateLocals`, `CliAddressOwn`, and `PollReadyUnitResultOwn m.Block sretPtr false`
  ipm have hloc' consuming [hrem_u, hlocW] by Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
  ipm have hrem' consuming [hremVec', hremDev, hremPad] by (by
    unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7R)
    rw [pure_eq_emp ⟨hrem32, hl7R⟩, emp_sepConj]; sep_perm :
    (RustVecU8Own m.Block remotePtr dqR rName ∗ ptsToU8 (remotePtr + 24#64) dqR rDev ∗ ptsTo (remotePtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block remotePtr dqR rName rDev)
  ipm have herrOut consuming [hsw0, hst40, hcBack] by (by
    dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hw0eq : (9223372036854775820#64 : BitVec 64) = speTagBaseWord + 12#64 := rfl
    rw [hw0eq, ptsTo_leBytes64_5]
    have hp2 := ptsToU64_pair_eq (sretPtr + 32#64) (word64OfBytesLE (rDev :: pad7S) 0) (ab 0 + 2224#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp2 ⊢
    have hvecDst : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 capC) ∗
        ptsToU64 (sretPtr + 16#64) .full bufC ∗
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rName.length) ∗
        (if capC = 0 then emp else ptsTo bufC .full rName ∗
          ptsToUninit (bufC + BitVec.ofNat 64 rName.length) (capC - rName.length) ∗ m.Block bufC capC)) ⊢
        RustVecU8Own m.Block (sretPtr + 8#64) .full rName := by
      unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ capC)
      refine Entails.trans ?_ (sepExists_intro _ bufC)
      rw [pure_eq_emp ⟨by bv_omega, hleC, hc63C, hneC, hbndC⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 capC) ∗
        ptsToU64 (sretPtr + 16#64) .full bufC ∗
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rName.length) ∗
        (if capC = 0 then emp else ptsTo bufC .full rName ∗
          ptsToUninit (bufC + BitVec.ofNat 64 rName.length) (capC - rName.length) ∗ m.Block bufC capC)) ∗
      ptsToU64 sretPtr .full (speTagBaseWord + 12#64) ∗
      (ptsToU64 (sretPtr + 32#64) .full (word64OfBytesLE (rDev :: pad7S) 0) ∗
        ptsToU64 (sretPtr + 40#64) .full (ab 0 + 2224#64))) ?_
    rw [hp2]
    exact Entails.trans (sepConj_mono_left _ hvecDst)
      (Entails.trans (by sep_perm)
        (spe_withString_own m.Block sretPtr 12 rName
          (leBytes64 (word64OfBytesLE (rDev :: pad7S) 0) ++ leBytes64 (ab 0 + 2224#64))
          hsret48 rfl (by simp [leBytes64]))) :
    (ptsToU64 sretPtr .full (9223372036854775820#64 : BitVec 64) ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 capC) ++ leBytes64 bufC ++ leBytes64 (BitVec.ofNat 64 rName.length) ++
         leBytes64 (word64OfBytesLE (rDev :: pad7S) 0) ++ leBytes64 (ab 0 + 2224#64)) ∗
      (if capC = 0 then emp else ptsTo bufC .full rName ∗
        ptsToUninit (bufC + BitVec.ofNat 64 rName.length) (capC - rName.length) ∗ m.Block bufC capC)) ⊢
      PollReadyUnitResultOwn m.Block sretPtr false)
  ipm have hret' consuming [hret] by sepForall2_elim pa' sa'
  ipm goal apply hyp hret'
  ipm goal split left []; · ipm goal pure; exact ⟨by have := mallocPhysCost_le_of_le_8180 hrnLen; omega, by have := mallocSlotsCost_le_32 rName.length; omega⟩
  ipm frame

/-- `b14..b19, b23..b27, b35`: verify signed prekey & Kyber prekey signatures (`→ b20` or `b36`). -/
private theorem hs_blk14_verify_sigs (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr w4 w2 w1 w3 : BitVec 64)
    {dqB : Dfrac} {bundle : PreKeyBundleData} {pa sa : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspkSig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpkSig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa : 350000 ≤ pa) (hsa : 64 ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 5632#64) 32 ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa sa ∗
      (∀ₛ pa' sa' : Nat,
        (⌜(pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = false ∨
            pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = false) ∧
           pa - 350000 ≤ pa' ∧ sa - 64 ≤ sa'⌝ ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit (ab 0 + 5632#64) 32 ∗
          PollReadyUnitResultOwn m.Block sretPtr false ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap pa' sa') -∗ retPost []) ∗
      (∀ₛ pa' sa' : Nat,
        (⌜pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true ∧
           pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true ∧
           pa - 350000 ≤ pa' ∧ sa - 64 ≤ sa'⌝ ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0 + 5632#64) 32 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 20
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 14
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 w4, .int .w64 w2, .int .w64 w1, .int .w64 w3] := by
  ipm enter as [hloc, hsret, hu32, hbun, hheap, herr, hok]
  ipm have [[hbun_p, hik_p], hlocW] consuming [hloc] by initLocals_borrow_100_120 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  -- Unpack PreKeyBundleOwn cleanly (keeping `PreKeyBundleOwn` folded in goal!)
  have hbun_borrow : PreKeyBundleOwn m.Block bundlePtr dqB bundle ⊢
      (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig ∗
       PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
       RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig ∗
       RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
       IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) ∗
      ((RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig ∗
        PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
        RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig ∗
        RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) -∗
       PreKeyBundleOwn m.Block bundlePtr dqB bundle) := by
    unfold PreKeyBundleOwn
    refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2)
    refine Entails.trans ?_ (sepExists_intro _ p3); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  ipm have [[hspkSigV, hspkPk, hkpkSigV, hkpkBox, hik], hbunW] consuming [hbun] by hbun_borrow
  ipm have ⟨pure sCap, pure sBuf, pure hsP, hsCap, hsBuf, hsLen, hsBack⟩ consuming [hspkSigV] by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl : RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig ⊢ _)
  rcases hsP with ⟨hsHdr, hsLe, hs63, hsNz, hsBnd⟩
  ipm have ⟨pure kCap, pure kBuf, pure hkP, hkCap, hkBuf, hkLen, hkBack⟩ consuming [hkpkSigV] by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl : RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig ⊢ _)
  rcases hkP with ⟨hkHdr, hkLe, hk63, hkNz, hkBnd⟩
  ipm have ⟨pure krBuf, pure hkrP, hkrPtr, hkrLen, hkrBack⟩ consuming [hkpkBox] by
    (by dsimp only [RustBoxSliceOwn]; exact Entails.rfl : RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ⊢ _)
  rcases hkrP with ⟨hkrHdr, hkr63, hkrNz, hkrBnd⟩
  ipm have [pure hspkPkB, hspkPkBs] consuming [hspkPk] by
    (by dsimp only [PublicKeyAt]; exact Entails.rfl : PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ⊢ _)
  have hspkLen32 : bundle.signedPreKeyPublic.bytes.toList.length = 32 := by simp
  ipm have [hpk0, hpk1, hpk2] consuming [hspkPkBs] by
    Entails.of_eq (split_ptsTo_32_8_8_16 (bundlePtr + 0x18#64) dqB hspkLen32)
  ipm have hpk1 consuming [hpk1] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x18) (b := 8) (c := 0x20) rfl] : ptsToU64 (bundlePtr + 0x18#64 + 8#64) dqB _ = ptsToU64 (bundlePtr + 0x20#64) dqB _)
  ipm have hpk2 consuming [hpk2] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x18) (b := 16) (c := 0x28) rfl] : ptsToU128 (bundlePtr + 0x18#64 + 16#64) dqB _ = ptsToU128 (bundlePtr + 0x28#64) dqB _)
  -- Split `hu32` at `ab 0 + 5632` into 8 + 8 + 16 for copying `signedPreKeyPublic`
  ipm have [hu5632_16, hu5648_16] consuming [hu32] by u_split_ab (ab 0) 5632 16 16 5648
  ipm have [hu5632_8, hu5640_8] consuming [hu5632_16] by u_split_ab (ab 0) 5632 8 8 5640
  v5_ipm_do prog_enter
  hs_step_ops
  -- Reassemble `PublicKeyAt (ab 0 + 5632#64) .full bundle.signedPreKeyPublic`
  ipm goal apply by hs_pack_sep (by
    dsimp only [PublicKeyAt, Val.encodeLE, ptsToU64, ptsToU128]
    refine pure_sepConj_intro_left (ab0_bound hab (by decide)) ?_
    rw [← join_ptsTo_32_8_8_16 (ab 0 + 5632#64) hspkLen32]
    dsimp only [ptsToU64, ptsToU128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm :
    (ptsTo (ab 0 + 5632#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0))) ∗
      ptsTo (ab 0 + 5640#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0))) ∗
      ptsTo (ab 0 + 5648#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)))) ⊢
      PublicKeyAt (ab 0 + 5632#64) .full bundle.signedPreKeyPublic)
  ipm frame; ipm intro htmpPk
  -- Call `PublicKey::serialize` (sym 2, ccId 5, 1 -> 2)
  have hmc33 : mallocPhysCost 33 ≤ pa := by have : mallocPhysCost 33 = 132656 := (by decide); omega
  have hsc33 : mallocSlotsCost 33 ≤ sa := by have : mallocSlotsCost 33 = 32 := (by decide); omega
  hs_exec 2, 5, 1, 2, (E.hproto.public_key_serialize_ok (ab 0 + 5632#64) .full bundle.signedPreKeyPublic pa sa), publicKeySerializeSpec, [htmpPk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hmc33, hsc33⟩
    ipm frame
  ipm intro serPtr; ipm intro serLen; ipm intro [htmpPk', hserBox, hheap1]
  have hser33 : bundle.signedPreKeyPublic.serialize.length = 33 := by simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  ipm have [pure hserB, hserPts, hserBlk] consuming [hserBox] by (by
    dsimp only [BoxSliceRegsOwn]; rw [hser33]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact Entails.rfl :
    BoxSliceRegsOwn m.Block serPtr serLen bundle.signedPreKeyPublic.serialize ⊢ _)
  rcases hserB with ⟨_, hserNz, hserBnd, hserLenEq⟩
  -- Extract `ptsTo sBuf dqB bundle.signedPreKeySig` from `hsBack` (when sCap = 0, sig is [])
  have hsSigPtrBnd : sBuf.toNat + bundle.signedPreKeySig.length ≤ 2 ^ 64 := by omega
  -- Helper to extract `ptsTo` for verify_signature whether cap = 0 or cap ≠ 0
  have hget_pts : ∀ {cap : Nat} {buf : BitVec 64} {bs : List (BitVec 8)},
      bs.length ≤ cap →
      (if cap = 0 then emp
       else ptsTo buf dqB bs ∗ (if dqB = .full then ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block buf cap else emp)) ⊢
      ptsTo buf dqB bs ∗
        (ptsTo buf dqB bs -∗
          (if cap = 0 then emp
           else ptsTo buf dqB bs ∗ (if dqB = .full then ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block buf cap else emp))) := by
    intro cap buf bs hle
    by_cases hc0 : cap = 0
    · subst hc0
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, ptsTo_nil]
      exact Entails.trans (Entails.of_eq (emp_sepConj emp).symm) (sepConj_mono_right _ (sepImp_intro (Entails.of_eq (emp_sepConj emp))))
    · simp only [hc0, ↓reduceIte]
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))
  ipm have [hsSigPts, hsSigWand] consuming [hsBack] by hget_pts hsLe
  ipm have hikPk consuming [hik] by
    (by unfold IdentityKeyAt; exact Entails.rfl :
      IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢
        PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey)
  hs_step_ops
  -- Call `PublicKey::verify_signature` #1 (sym 3, ccId 6, 5 -> 1)
  hs_exec 3, 6, 5, 1,
    (E.hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) serPtr sBuf dqB .full dqB
      bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)),
    publicKeyVerifySigSpec, [hikPk, hserPts, hsSigPts, hheap1] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by rw [hser33]; exact hserLenEq, rfl, rfl, by omega, hspkSig, by omega, hsSigPtrBnd⟩
    ipm frame
  ipm intro v1; ipm intro [pure hv1, hik', hserPts', hsSigPts', hheap1']
  ipm have hsBack' consuming [hsSigPts', hsSigWand] by
    Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
  -- Reclaim `htmpPk'` (32 B at `ab 0 + 5632`)
  ipm have [_, htmpPkBs] consuming [htmpPk'] by
    (by dsimp only [PublicKeyAt]; exact Entails.rfl : PublicKeyAt (ab 0 + 5632#64) .full bundle.signedPreKeyPublic ⊢ _)
  hs_step_ops
  -- Helper to repack the 5 borrowed PreKeyBundleOwn fields
  have hrepack_bun5 :
      (ptsToU64 bundlePtr dqB (BitVec.ofNat 64 sCap) ∗ ptsToU64 (bundlePtr + 8#64) dqB sBuf ∗
       ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
       (if sCap = 0 then emp else ptsTo sBuf dqB bundle.signedPreKeySig ∗ (if dqB = .full then ptsToUninit (sBuf + BitVec.ofNat 64 bundle.signedPreKeySig.length) (sCap - bundle.signedPreKeySig.length) ∗ m.Block sBuf sCap else emp)) ∗
       ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
       ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
       ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
       ptsToU64 (bundlePtr + 0x40#64) dqB (BitVec.ofNat 64 kCap) ∗ ptsToU64 (bundlePtr + 0x40#64 + 8#64) dqB kBuf ∗
       ptsToU64 (bundlePtr + 0x40#64 + 16#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
       (if kCap = 0 then emp else ptsTo kBuf dqB bundle.kyberPreKeySig ∗ (if dqB = .full then ptsToUninit (kBuf + BitVec.ofNat 64 bundle.kyberPreKeySig.length) (kCap - bundle.kyberPreKeySig.length) ∗ m.Block kBuf kCap else emp)) ∗
       ptsToU64 (bundlePtr + 0x58#64) dqB krBuf ∗ ptsToU64 (bundlePtr + 0x58#64 + 8#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗
       (if bundle.kyberPreKeyPublicRaw.length = 0 then emp else ptsTo krBuf dqB bundle.kyberPreKeyPublicRaw ∗ (if dqB = .full then m.Block krBuf bundle.kyberPreKeyPublicRaw.length else emp)) ∗
       IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) ⊢
      (RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig ∗
       PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
       RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig ∗
       RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
       IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) := by
    have hpkR : (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
        ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
        PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
      unfold PublicKeyAt; rw [pure_eq_emp hspkPkB, emp_sepConj, split_ptsTo_32_8_8_16 (bundlePtr + 0x18#64) dqB hspkLen32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hsR : (ptsToU64 bundlePtr dqB (BitVec.ofNat 64 sCap) ∗ ptsToU64 (bundlePtr + 8#64) dqB sBuf ∗
        ptsToU64 (bundlePtr + 16#64) dqB (BitVec.ofNat 64 bundle.signedPreKeySig.length) ∗
        (if sCap = 0 then emp else ptsTo sBuf dqB bundle.signedPreKeySig ∗ (if dqB = .full then ptsToUninit (sBuf + BitVec.ofNat 64 bundle.signedPreKeySig.length) (sCap - bundle.signedPreKeySig.length) ∗ m.Block sBuf sCap else emp))) ⊢
        RustVecU8Own m.Block bundlePtr dqB bundle.signedPreKeySig := by
      unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ sCap); refine Entails.trans ?_ (sepExists_intro _ sBuf)
      rw [pure_eq_emp ⟨hsHdr, hsLe, hs63, hsNz, hsBnd⟩, emp_sepConj]; exact Entails.rfl
    have hkR : (ptsToU64 (bundlePtr + 0x40#64) dqB (BitVec.ofNat 64 kCap) ∗ ptsToU64 (bundlePtr + 0x40#64 + 8#64) dqB kBuf ∗
        ptsToU64 (bundlePtr + 0x40#64 + 16#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeySig.length) ∗
        (if kCap = 0 then emp else ptsTo kBuf dqB bundle.kyberPreKeySig ∗ (if dqB = .full then ptsToUninit (kBuf + BitVec.ofNat 64 bundle.kyberPreKeySig.length) (kCap - bundle.kyberPreKeySig.length) ∗ m.Block kBuf kCap else emp))) ⊢
        RustVecU8Own m.Block (bundlePtr + 0x40#64) dqB bundle.kyberPreKeySig := by
      unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ kCap); refine Entails.trans ?_ (sepExists_intro _ kBuf)
      rw [pure_eq_emp ⟨hkHdr, hkLe, hk63, hkNz, hkBnd⟩, emp_sepConj]; exact Entails.rfl
    have hkrR : (ptsToU64 (bundlePtr + 0x58#64) dqB krBuf ∗ ptsToU64 (bundlePtr + 0x58#64 + 8#64) dqB (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length) ∗
        (if bundle.kyberPreKeyPublicRaw.length = 0 then emp else ptsTo krBuf dqB bundle.kyberPreKeyPublicRaw ∗ (if dqB = .full then m.Block krBuf bundle.kyberPreKeyPublicRaw.length else emp))) ⊢
        RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw := by
      unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ krBuf)
      rw [pure_eq_emp ⟨hkrHdr, hkr63, hkrNz, hkrBnd⟩, emp_sepConj]; exact Entails.rfl
    refine Entails.trans (by sep_perm) (sepConj_mono hsR (sepConj_mono hpkR (sepConj_mono hkR (sepConj_mono hkrR Entails.rfl))))
  have hserLen33 : serLen = 33#64 := hserLenEq
  cases hsig1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig with
  | false =>
    rw [hsig1] at hv1; simp only [Bool.false_eq_true, ↓reduceIte] at hv1; subst hv1
    simp only [show (0#64 &&& 1#64 == 0#64) = true from rfl, ↓reduceIte]
    v5_ipm_do prog_steps_block
    rw [hserLen33]; simp only [show (33#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    ipm update hserUn consuming [hserPts'] by ptsTo_reclaim_len 33 hser33
    hs_exec 1, 4, 3, 0, (E.deallocOk serPtr 33 (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)), freeBlockNoRefundSpec, [hserUn, hserBlk, hheap1'] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hserNz⟩
      ipm frame
    ipm intro hheap2
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    v5_ipm_do prog_steps_block
    ipm goal apply by hs_blk36_epilogue
    ipm goal split left [hsret]; · ipm frame
    ipm intro [hsw0, hst40]
    ipm update htmpUn consuming [htmpPkBs] by ptsTo_reclaim_len 32 hspkLen32
    ipm have herrOut consuming [hsw0, hst40] by (by
      dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hw0 : (9223372036854775819#64 : BitVec 64) = speTagBaseWord + 11#64 := rfl
      rw [hw0]
      exact spe_copy_tag_own m.Block sretPtr 11 hsret48 (by decide) (by simp [leBytes64]) :
      (ptsToU64 sretPtr .full (9223372036854775819#64 : BitVec 64) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 33#64)) ⊢
        PollReadyUnitResultOwn m.Block sretPtr false)
    ipm have hloc' consuming [hbun_p, hik_p, hlocW] by
      Entails.trans (by sep_perm :
        (ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64) ∗
         ((ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64)) -∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr)) ⊢
        (((ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64)) -∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr) ∗
         (ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64)))) (sepImp_mp _ _)
    ipm have hikId consuming [hik'] by Entails.of_eq (rfl : PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey = IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
    ipm have hbun5 consuming [hsCap, hsBuf, hsLen, hsBack', hpk0, hpk1, hpk2, hkCap, hkBuf, hkLen, hkBack, hkrPtr, hkrLen, hkrBack, hikId] by hrepack_bun5
    ipm have hbun' consuming [hbun5, hbunW] by Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
    ipm have herr' consuming [herr] by sepForall2_elim (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)
    ipm goal apply hyp herr'
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl trivial, by have : mallocPhysCost 33 = 132656 := (by decide); omega, by have : mallocSlotsCost 33 = 32 := (by decide); omega⟩
    ipm frame
  | true =>
    rw [hsig1] at hv1; simp only [↓reduceIte] at hv1; subst hv1
    simp only [show (1#64 &&& 1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_steps_block
    rw [hserLen33]; simp only [show (33#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    ipm update hserUn consuming [hserPts'] by ptsTo_reclaim_len 33 hser33
    hs_exec 1, 4, 3, 0, (E.deallocOk serPtr 33 (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)), freeBlockNoRefundSpec, [hserUn, hserBlk, hheap1'] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hserNz⟩
      ipm frame
    ipm intro hheap2
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    -- Now at `b17`: serialize Kyber prekey public key & verify signature #2!
    v5_ipm_do prog_enter
    ipm have hkrLen' consuming [hkrLen] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x58) (b := 8) (c := 0x60) rfl] : ptsToU64 (bundlePtr + 0x58#64 + 8#64) dqB _ = ptsToU64 (bundlePtr + 0x60#64) dqB _)
    have hkrNzLen : bundle.kyberPreKeyPublicRaw.length ≠ 0 := by omega
    ipm have [hkrPts, hkrBlkOpt] consuming [hkrBack] by (by
      simp only [hkrNzLen, ↓reduceIte]; exact Entails.rfl :
      (if bundle.kyberPreKeyPublicRaw.length = 0 then emp else ptsTo krBuf dqB bundle.kyberPreKeyPublicRaw ∗ (if dqB = .full then m.Block krBuf bundle.kyberPreKeyPublicRaw.length else emp)) ⊢
        ptsTo krBuf dqB bundle.kyberPreKeyPublicRaw ∗ (if dqB = .full then m.Block krBuf bundle.kyberPreKeyPublicRaw.length else emp))
    hs_step_ops
    have hkOutLen : 1 + bundle.kyberPreKeyPublicRaw.length = 1569 := by omega
    have hmc1569 : mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ pa - mallocPhysCost 33 := by
      rw [hkOutLen]
      have h1 : mallocPhysCost 33 = 132656 := by decide
      have h2 : mallocPhysCost 1569 ≤ 210000 := by decide
      omega
    have hsc1569 : mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length) ≤ sa - mallocSlotsCost 33 := by
      rw [hkOutLen]
      have h1 : mallocSlotsCost 33 = 32 := by decide
      have h2 : mallocSlotsCost 1569 ≤ 32 := by decide
      omega
    hs_exec 4, 7, 2, 2, (E.kemPkSerOk krBuf dqB bundle.kyberPreKeyPublicRaw (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33)), kemPublicKeySerializeSpec, [hkrPts, hheap2] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hkrBnd, by dsimp [MAX_MALLOC_REQ]; omega, hmc1569, hsc1569⟩
      ipm frame
    ipm intro kserPtr; ipm intro kserLen; ipm intro [hkrPts', hkserBox, hheap3]
    have hkser1569 : (8#8 :: bundle.kyberPreKeyPublicRaw).length = 1569 := by simp [hkpkLen]
    ipm have [pure hkserB, hkserPts, hkserBlk] consuming [hkserBox] by (by
      dsimp only [BoxSliceRegsOwn]; rw [hkser1569]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact Entails.rfl :
      BoxSliceRegsOwn m.Block kserPtr kserLen (8#8 :: bundle.kyberPreKeyPublicRaw) ⊢ _)
    rcases hkserB with ⟨_, hkserNz, hkserBnd, hkserLenEq⟩
    have hkserLen1569 : kserLen = 1569#64 := hkserLenEq
    ipm have [hkSigPts, hkSigWand] consuming [hkBack] by hget_pts hkLe
    ipm have hkBuf' consuming [hkBuf] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x40) (b := 8) (c := 0x48) rfl] : ptsToU64 (bundlePtr + 0x40#64 + 8#64) dqB kBuf = ptsToU64 (bundlePtr + 0x48#64) dqB kBuf)
    ipm have hkLen' consuming [hkLen] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x40) (b := 16) (c := 0x50) rfl] : ptsToU64 (bundlePtr + 0x40#64 + 16#64) dqB _ = ptsToU64 (bundlePtr + 0x50#64) dqB _)
    hs_step_ops
    -- Call `PublicKey::verify_signature` #2 (sym 3, ccId 6, 5 -> 1)
    hs_exec 3, 6, 5, 1,
      (E.hproto.public_key_verify_sig_ok (bundlePtr + 0x78#64) kserPtr kBuf dqB .full dqB
        bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig
        (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length))
        (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length))),
      publicKeyVerifySigSpec, [hik', hkserPts, hkSigPts, hheap3] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by rw [hkser1569]; exact hkserLenEq, rfl, rfl, by omega, hkpkSig, by omega, by omega⟩
      ipm frame
    ipm intro v2; ipm intro [pure hv2, hik2, hkserPts', hkSigPts', hheap3']
    ipm have hkBack' consuming [hkSigPts', hkSigWand] by
      Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
    ipm have hkBuf'' consuming [hkBuf'] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x40) (b := 8) (c := 0x48) rfl] : ptsToU64 (bundlePtr + 0x48#64) dqB kBuf = ptsToU64 (bundlePtr + 0x40#64 + 8#64) dqB kBuf)
    ipm have hkLen'' consuming [hkLen'] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x40) (b := 16) (c := 0x50) rfl] : ptsToU64 (bundlePtr + 0x50#64) dqB _ = ptsToU64 (bundlePtr + 0x40#64 + 16#64) dqB _)
    ipm have hkrLen'' consuming [hkrLen'] by Entails.of_eq (by rw [ab_add bundlePtr (a := 0x58) (b := 8) (c := 0x60) rfl] : ptsToU64 (bundlePtr + 0x60#64) dqB _ = ptsToU64 (bundlePtr + 0x58#64 + 8#64) dqB _)
    ipm have hkrBack' consuming [hkrPts', hkrBlkOpt] by (by
      simp only [hkrNzLen, ↓reduceIte]; exact Entails.rfl :
      (ptsTo krBuf dqB bundle.kyberPreKeyPublicRaw ∗ (if dqB = .full then m.Block krBuf bundle.kyberPreKeyPublicRaw.length else emp)) ⊢
        (if bundle.kyberPreKeyPublicRaw.length = 0 then emp else ptsTo krBuf dqB bundle.kyberPreKeyPublicRaw ∗ (if dqB = .full then m.Block krBuf bundle.kyberPreKeyPublicRaw.length else emp)))
    ipm have hloc' consuming [hbun_p, hik_p, hlocW] by
      Entails.trans (by sep_perm :
        (ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64) ∗
         ((ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64)) -∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr)) ⊢
        (((ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64)) -∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr) ∗
         (ptsToU64 (ab 0 + 0x100#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 0x120#64) .full (bundlePtr + 0x78#64)))) (sepImp_mp _ _)
    ipm have hikId2 consuming [hik2] by Entails.of_eq (rfl : PublicKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey = IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
    ipm have hbun5 consuming [hsCap, hsBuf, hsLen, hsBack', hpk0, hpk1, hpk2, hkCap, hkBuf'', hkLen'', hkBack', hkrPtr, hkrLen'', hkrBack', hikId2] by hrepack_bun5
    ipm have hbun' consuming [hbun5, hbunW] by Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
    hs_step_ops
    have hpaOut : pa - 350000 ≤ pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length) := by
      rw [hkOutLen]
      have h1 : mallocPhysCost 33 = 132656 := by decide
      have h2 : mallocPhysCost 1569 ≤ 210000 := by decide
      omega
    have hsaOut : sa - 64 ≤ sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length) := by
      rw [hkOutLen]
      have h1 : mallocSlotsCost 33 = 32 := by decide
      have h2 : mallocSlotsCost 1569 ≤ 32 := by decide
      omega
    cases hsig2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig with
    | false =>
      rw [hsig2] at hv2; simp only [Bool.false_eq_true, ↓reduceIte] at hv2; subst hv2
      simp only [show (0#64 &&& 1#64 == 0#64) = true from rfl, ↓reduceIte]
      v5_ipm_do prog_steps_block
      rw [hkserLen1569]; simp only [show (1569#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_enter; hs_step_ops
      ipm update hkserUn consuming [hkserPts'] by ptsTo_reclaim_len 1569 hkser1569
      hs_exec 1, 4, 3, 0, (E.deallocOk kserPtr 1569 (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)) (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length))), freeBlockNoRefundSpec, [hkserUn, hkserBlk, hheap3'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkserNz⟩
        ipm frame
      ipm intro hheap4
      hs_step_ops
      ipm goal apply by hs_blk36_epilogue
      ipm goal split left [hsret]; · ipm frame
      ipm intro [hsw0, hst40]
      ipm update htmpUn consuming [htmpPkBs] by ptsTo_reclaim_len 32 hspkLen32
      ipm have herrOut consuming [hsw0, hst40] by (by
        dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hw0 : (9223372036854775816#64 + 3#64 : BitVec 64) = speTagBaseWord + 11#64 := rfl
        rw [hw0]
        exact spe_copy_tag_own m.Block sretPtr 11 hsret48 (by decide) (by simp [leBytes64]) :
        (ptsToU64 sretPtr .full (9223372036854775816#64 + 3#64 : BitVec 64) ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 1569#64)) ⊢
          PollReadyUnitResultOwn m.Block sretPtr false)
      ipm have herr' consuming [herr] by sepForall2_elim (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)) (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length))
      ipm goal apply hyp herr'
      ipm goal split left []; · ipm goal pure; exact ⟨Or.inr trivial, hpaOut, hsaOut⟩
      ipm frame
    | true =>
      rw [hsig2] at hv2; simp only [↓reduceIte] at hv2; subst hv2
      simp only [show (1#64 &&& 1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      rw [hkserLen1569]; simp only [show (1569#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_enter; hs_step_ops
      ipm update hkserUn consuming [hkserPts'] by ptsTo_reclaim_len 1569 hkser1569
      ipm update htmpUn consuming [htmpPkBs] by ptsTo_reclaim_len 32 hspkLen32
      hs_exec 1, 4, 3, 0, (E.deallocOk kserPtr 1569 (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)) (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length))), freeBlockNoRefundSpec, [hkserUn, hkserBlk, hheap3'] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hkserNz⟩
        ipm frame
      ipm intro hheap4
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm have hok' consuming [hok] by sepForall2_elim (pa - mallocPhysCost 33 - mallocPhysCost (1 + bundle.kyberPreKeyPublicRaw.length)) (sa - mallocSlotsCost 33 - mallocSlotsCost (1 + bundle.kyberPreKeyPublicRaw.length))
      ipm goal apply hyp hok'
      ipm goal split left []; · ipm goal pure; exact ⟨trivial, trivial, hpaOut, hsaOut⟩
      ipm frame

theorem ctx_to_spatial {ctx S P : SepProp} [SepPersistent ctx] (h : ctx ⊢ P) :
    (ctx ∗ S) ⊢ (ctx ∗ P ∗ S) :=
  Entails.trans (Entails.of_eq (AtomSep.pers_dup_left ctx S)) (sepConj_mono_right _ (sepConj_mono_left _ h))

theorem hsSymAddr_0 (pl : LinkPlacement) :
    hsSymAddr pl 0 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id := by
  dsimp only [hsSymAddr, cliHsInitiate_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

theorem reclaim_alloca_from_stage1 (pl : LinkPlacement)
    (ab0 remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) :
    (ptsToUninit ab0 128 ∗
      InitiateLocals pl ab0 remotePtr localPtr sessPtr idPtr bundlePtr ∗
      ptsToUninit (ab0 + 296#64) 368 ∗
      ptsToUninit (ab0 + 664#64) 832 ∗
      InitiateWakerSlots pl ab0 ∗
      ptsToUninit (ab0 + 1520#64) 5792) ⊢ |==> ptsToUninit ab0 7312 := by
  ipm enter as [hu0, hloc, hu296, hu664, hwak, hu1520]
  ipm update hu128 consuming [hloc] by reclaim_initiateLocals pl ab0 remotePtr localPtr sessPtr idPtr bundlePtr
  ipm update hu1496 consuming [hwak] by reclaim_wakerSlots pl ab0
  ipm have ha consuming [hu0, hu128] by u_merge (p := ab0) (q := ab0 + 128#64) (m := 128) (n := 168) (k := 296) rfl rfl
  ipm have ha consuming [ha, hu296] by u_merge (p := ab0) (q := ab0 + 296#64) (m := 296) (n := 368) (k := 664) rfl rfl
  ipm have ha consuming [ha, hu664] by u_merge (p := ab0) (q := ab0 + 664#64) (m := 664) (n := 832) (k := 1496) rfl rfl
  ipm have ha consuming [ha, hu1496] by u_merge (p := ab0) (q := ab0 + 1496#64) (m := 1496) (n := 24) (k := 1520) rfl rfl
  ipm have ha consuming [ha, hu1520] by u_merge (p := ab0) (q := ab0 + 1520#64) (m := 1520) (n := 5792) (k := 7312) rfl rfl
  ipm update intro; ipm goal exact ha

/-- `b20, b28..b34, b38`: `load_session` + poll + future drop + dispatch (`→ b39` or `b178 → b36 → b37`). -/
private theorem hs_blk20_load_session (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqFs : Dfrac} {tree : FsTree} {chSess : DirChanges}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {pa sa : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrnLen : rName.length ≤ 8180)
    (hvalidSess : DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeserBnd : ∀ bs, dirGetOpt tree.entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : 140000 + sops.sessPollPhys ≤ pa) (hsa : 32 + sops.sessPollSlots ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let loadRes := evalLoadSession sops.sessDec tree.entries chSess rName rDev
    (ctx ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      ptsToUninit (ab 0 + 296#64) 368 ∗
      ptsToUninit (ab 0 + 664#64) 832 ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      ptsToUninit sretPtr 48 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗
      (∀ₛ pa' sa' : Nat,
        (⌜loadRes = none ∧ pa - (140000 + sops.sessPollPhys) ≤ pa' ∧ sa - (32 + sops.sessPollSlots) ≤ sa'⌝ ∗
          ctx ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          ptsToUninit (ab 0 + 296#64) 368 ∗
          ptsToUninit (ab 0 + 664#64) 832 ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5792 ∗
          PollReadyUnitResultOwn m.Block sretPtr false ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗ retPost []) ∗
      (∀ₛ (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData))
          (prevCap prevBuf prevLen currWord0 : BitVec 64) (pa' sa' : Nat),
        (⌜loadRes = some sessOpt ∧
          pa - (140000 + sops.sessPollPhys) ≤ pa' ∧ sa - (32 + sops.sessPollSlots) ≤ sa'⌝ ∗
          ctx ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordPendingOwn m.Block (ab 0 + 296#64) prevCap prevBuf prevLen currWord0
            (match sessOpt with | none => [] | some p => p.1)
            (match sessOpt with | none => none | some p => p.2) ∗
          ptsToUninit (ab 0 + 664#64) 832 ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5792 ∗
          ptsToUninit sretPtr 48 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 39
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 prevBuf, .int .w64 prevCap,
           .int .w64 currWord0, .int .w64 prevLen, .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 20
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64)] := by
  intro loadRes
  ipm enter as [hctx, hloc, hu296, hu664, hwak, hu1520, hsret, hrem, hsess, hopen, hfs, hheap, herr, hok]
  -- Extract sessionStoreVt[24] (`load_session`) and loadSessionFutVt (`DynFutureVtableLoaded`) into spatial context
  ipm have [hctx, [pure _, hvtLoad], hu296] consuming [hctx, hu296] by ctx_to_spatial (vt_slot_load_session E.hctx)
  ipm have [hctx, [pure _, hfutDrop, hfutSz, hfutAl, hfutPoll], hu296] consuming [hctx, hu296] by
    ctx_to_spatial (Entails.trans E.hs.vt_load_session (by dsimp only [DynFutureVtableLoaded]; exact Entails.rfl))
  -- Borrow `InitiateLocals` slots `0xd0, 0xe0, 0xe8` and `CliAddressRef`
  ipm have [[hrem_u, hsess_u, hsessvt_u], hlocW] consuming [hloc] by
    initLocals_borrow_d0_e0_e8 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm have [hremRef, hremW] consuming [hrem] by cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev
  -- Carve `ab 0 + 1472..1488` (`16` B from `hu664`) and `ab 0 + 1528..1840` (`312` B) + `ab 0 + 5632..6000` (`368` B) from `hu1520`
  ipm have [hu664_808, hu1472_24] consuming [hu664] by u_split_ab (ab 0) 664 808 24 1472
  ipm have [hu1472_8, hu1480_16] consuming [hu1472_24] by u_split_ab (ab 0) 1472 8 16 1480
  ipm have [hu1480_8, hu1488_8] consuming [hu1480_16] by u_split_ab (ab 0) 1480 8 8 1488
  ipm have [hu1520_8, hu1528_5784] consuming [hu1520] by u_split_ab (ab 0) 1520 8 5784 1528
  ipm have [hu1528_312, hu1840_5472] consuming [hu1528_5784] by u_split_ab (ab 0) 1528 312 5472 1840
  ipm have [hu1840_3792, hu5632_1680] consuming [hu1840_5472] by u_split_ab (ab 0) 1840 3792 1680 5632
  ipm have [hu5632_368, hu6000_1312] consuming [hu5632_1680] by u_split_ab (ab 0) 5632 368 1312 6000
  have hmc24 : mallocPhysCost 24 ≤ pa := by have : mallocPhysCost 24 ≤ 140000 := (by decide); omega
  have hsc24 : mallocSlotsCost 24 ≤ sa := by have : mallocSlotsCost 24 = 32 := (by decide); omega
  v5_ipm_do prog_enter
  hs_step_ops
  -- Call `load_session` (`ccId=8`, `nA=2`, `nR=2`)
  hs_ind 8, 2, 2, (E.hs.load_session_ok sessPtr remotePtr pa sa), loadSessionSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hmc24, hsc24⟩
    ipm frame
  ipm intro futPtr; ipm intro futVt; ipm intro [pure hfutVtEq, hfutBox, hheap1]
  subst hfutVtEq
  hs_step_ops
  -- Call `poll_load_session` (`ccId=2`, `nA=2`, sret at `ab 0 + 5632#64`)
  have hpa1 : sops.sessPollPhys ≤ pa - mallocPhysCost 24 := by
    have : mallocPhysCost 24 ≤ 140000 := by decide
    omega
  have hsa1 : sops.sessPollSlots ≤ sa - mallocSlotsCost 24 := by
    have : mallocSlotsCost 24 = 32 := by decide
    omega
  hs_ind_sret 2, 2,
    (E.hs.poll_load_session_ok (ab 0 + 5632#64) futPtr sessPtr remotePtr .full dqR dqFs
      tree chSess rName rDev (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)),
    loadSessionPollSpec, [hu5632_368, hfutBox, hsess, hremRef, hopen, hfs, hheap1] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, ab0_mod8 hab (by decide) (by decide), ab0_bound hab (by decide),
        hrnLen, hvalidSess, hdeserBnd, hpa1, hsa1⟩
    ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hpa1', hpollRes, hfutBox1, hsess', hremRef', hopen', hfs', hheap2⟩
  -- Repack `CliAddressOwn` and `InitiateLocals`
  ipm have hrem' consuming [hremRef', hremW] by Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
  ipm have hloc' consuming [hrem_u, hsess_u, hsessvt_u, hlocW] by
    Entails.trans (by sep_perm :
      (ptsToU64 (ab 0 + 0xd0#64) .full remotePtr ∗ ptsToU64 (ab 0 + 0xe0#64) .full sessPtr ∗
       ptsToU64 (ab 0 + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
       ((ptsToU64 (ab 0 + 0xd0#64) .full remotePtr ∗ ptsToU64 (ab 0 + 0xe0#64) .full sessPtr ∗
         ptsToU64 (ab 0 + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id)) -∗
        InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr)) ⊢
      (((ptsToU64 (ab 0 + 0xd0#64) .full remotePtr ∗ ptsToU64 (ab 0 + 0xe0#64) .full sessPtr ∗
         ptsToU64 (ab 0 + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id)) -∗
        InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr) ∗
       (ptsToU64 (ab 0 + 0xd0#64) .full remotePtr ∗ ptsToU64 (ab 0 + 0xe0#64) .full sessPtr ∗
        ptsToU64 (ab 0 + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id)))) (sepImp_mp _ _)
  -- Unpack `LoadSessionPollResultOwn` at `ab 0 + 5632#64`
  ipm have ⟨pure w0, pure bs48, pure bs312, pure hw0P, hw0p, hbs48p, hbs312p, hwandRes⟩ consuming [hpollRes] by
    unpack_loadSessionPollResult m.Block (ab 0 + 5632#64) sretPtr (ab 0 + 296#64) loadRes hsret48 (ab0_bound hab (by decide))
  rcases hw0P with ⟨hw0Ne3, hbs48Len, hbs312Len⟩
  -- Split `bs48` into 6 `u64` words at `ab 0 + 5640..5688`
  ipm have [hw1p, hw2p, hw3p, hw4p, hw5p, hw6p] consuming [hbs48p] by
    Entails.of_eq (split_ptsTo_48_6x64 (ab 0 + 5632#64 + 8#64) hbs48Len)
  ipm have hw1p consuming [hw1p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64) .full _ = ptsToU64 (ab 0 + 5640#64) .full _)
  ipm have hw2p consuming [hw2p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl, ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64 + 8#64) .full _ = ptsToU64 (ab 0 + 5648#64) .full _)
  ipm have hw3p consuming [hw3p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl, ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64 + 16#64) .full _ = ptsToU64 (ab 0 + 5656#64) .full _)
  ipm have hw4p consuming [hw4p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl, ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64 + 24#64) .full _ = ptsToU64 (ab 0 + 5664#64) .full _)
  ipm have hw5p consuming [hw5p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl, ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64 + 32#64) .full _ = ptsToU64 (ab 0 + 5672#64) .full _)
  ipm have hw6p consuming [hw6p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl, ab_add (ab 0) (a := 5640) (b := 40) (c := 5680) rfl] : ptsToU64 (ab 0 + 5632#64 + 8#64 + 40#64) .full _ = ptsToU64 (ab 0 + 5680#64) .full _)
  ipm have hbs312p consuming [hbs312p] by Entails.of_eq (by rw [ab_add (ab 0) (a := 5632) (b := 56) (c := 5688) rfl] : ptsTo (ab 0 + 5632#64 + 56#64) .full bs312 = ptsTo (ab 0 + 5688#64) .full bs312)
  -- Step `b20` tail (`w0 + 3#64 ≠ 0#64` → `b28`)
  hs_step_ops
  have hw0add3 : (w0 + 3#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; apply hw0Ne3; bv_omega
  simp only [hw0add3, Bool.not_false, ↓reduceIte]
  -- Now at `b28`: load `w1..w6`, call `memcpy(ab 0 + 1528, ab 0 + 5688, 312)`
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 6, 10, 3, 1, (E.memcpyOk .full bs312), memcpyUninitSpec, [hu1528_312, hbs312p] by
    ipm goal split left []; · ipm goal pure; exact ⟨hbs312Len, ab0_bound hab (by decide), ab0_bound hab (by decide)⟩
    ipm frame
  ipm intro _; ipm intro [h1528_312, hbs312p', pure _]
  -- Step past the 1 `Op.pure` onto `Op.load` (ElimBupd available via `instHsElimBupdWpOpsLoad`!)
  v5_ipm_do (repeat prog_pure)
  -- Reclaim `ab 0 + 5632..6000` (`368` B) back to `ptsToUninit`
  ipm update hu5632_8 consuming [hw0p] by u_reclaim8 _ _
  ipm update hu5640_8 consuming [hw1p] by u_reclaim8 _ _
  ipm update hu5648_8 consuming [hw2p] by u_reclaim8 _ _
  ipm update hu5656_8 consuming [hw3p] by u_reclaim8 _ _
  ipm update hu5664_8 consuming [hw4p] by u_reclaim8 _ _
  ipm update hu5672_8 consuming [hw5p] by u_reclaim8 _ _
  ipm update hu5680_8 consuming [hw6p] by u_reclaim8 _ _
  ipm update hu5688_312 consuming [hbs312p'] by ptsTo_reclaim_len 312 hbs312Len
  ipm have hu5632_16 consuming [hu5632_8, hu5640_8] by u_merge_ab (ab 0) 5632 8 8 5640
  ipm have hu5632_24 consuming [hu5632_16, hu5648_8] by u_merge_ab (ab 0) 5632 16 8 5648
  ipm have hu5632_32 consuming [hu5632_24, hu5656_8] by u_merge_ab (ab 0) 5632 24 8 5656
  ipm have hu5632_40 consuming [hu5632_32, hu5664_8] by u_merge_ab (ab 0) 5632 32 8 5664
  ipm have hu5632_48 consuming [hu5632_40, hu5672_8] by u_merge_ab (ab 0) 5632 40 8 5672
  ipm have hu5632_56 consuming [hu5632_48, hu5680_8] by u_merge_ab (ab 0) 5632 48 8 5680
  ipm have hu5632_368' consuming [hu5632_56, hu5688_312] by u_merge_ab (ab 0) 5632 56 312 5688
  -- Step `b28` loads `ab 0 + 1480`, `ab 0 + 1472`, `futVt[0]`, branches to `b29` or `b30`
  hs_step_ops
  -- Reclaim `ab 0 + 1472..1488` (`16` B) and merge back `hu664` (`832` B) using helper `hs_reclaim_ptsTo_post`? Wait: `b30`/`b31` has `Op.load`/`Op.call` (ElimUninit)!
  -- Prove shared `b30` continuation after optional `b29` drop_in_place call
  have hb30 :
      (ctx ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 8#64) .discarded 24#64 ∗
        ptsToU64 (pl.atomAddr loadSessionFutVtAtom.id + 16#64) .discarded 8#64 ∗
        BoxedFuture24AddrOwn m.Block futPtr sessPtr remotePtr 1#8 ∗
        ptsTo (ab 0 + 1472#64) .full (leBytes64 futPtr) ∗
        ptsTo (ab 0 + 1480#64) .full (leBytes64 (pl.atomAddr loadSessionFutVtAtom.id)) ∗
        ptsToUninit (ab 0 + 664#64) 808 ∗ ptsToUninit (ab 0 + 1488#64) 8 ∗
        InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (ab 0 + 296#64) 368 ∗
        InitiateWakerSlots pl (ab 0) ∗
        ptsToUninit (ab 0 + 1520#64) 8 ∗ ptsTo (ab 0 + 1528#64) .full bs312 ∗
        ptsToUninit (ab 0 + 1840#64) 3792 ∗ ptsToUninit (ab 0 + 5632#64) 368 ∗ ptsToUninit (ab 0 + 6000#64) 1312 ∗
        ptsToUninit sretPtr 48 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗
        LoadPollPostWand m.Block sretPtr (ab 0 + 296#64) loadRes w0 bs48 bs312 ∗
        (∀ₛ pa' sa' : Nat,
          (⌜loadRes = none ∧ pa - (140000 + sops.sessPollPhys) ≤ pa' ∧ sa - (32 + sops.sessPollSlots) ≤ sa'⌝ ∗
            ctx ∗
            InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
            ptsToUninit (ab 0 + 296#64) 368 ∗
            ptsToUninit (ab 0 + 664#64) 832 ∗
            InitiateWakerSlots pl (ab 0) ∗
            ptsToUninit (ab 0 + 1520#64) 5792 ∗
            PollReadyUnitResultOwn m.Block sretPtr false ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗ retPost []) ∗
        (∀ₛ (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData))
            (prevCap prevBuf prevLen currWord0 : BitVec 64) (pa' sa' : Nat),
          (⌜loadRes = some sessOpt ∧
            pa - (140000 + sops.sessPollPhys) ≤ pa' ∧ sa - (32 + sops.sessPollSlots) ≤ sa'⌝ ∗
            ctx ∗
            InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
            SessionRecordPendingOwn m.Block (ab 0 + 296#64) prevCap prevBuf prevLen currWord0
              (match sessOpt with | none => [] | some p => p.1)
              (match sessOpt with | none => none | some p => p.2) ∗
            ptsToUninit (ab 0 + 664#64) 832 ∗
            InitiateWakerSlots pl (ab 0) ∗
            ptsToUninit (ab 0 + 1520#64) 5792 ∗
            ptsToUninit sretPtr 48 ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 39
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 prevBuf, .int .w64 prevCap,
             .int .w64 currWord0, .int .w64 prevLen, .int .w64 (ab 0 + 128#64)])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 30
        [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (word64OfBytesLE bs48 0),
         .int .w64 futPtr, .int .w64 (word64OfBytesLE (bs48.drop 40) 0), .int .w64 w0,
         .int .w64 (word64OfBytesLE (bs48.drop 32) 0), .int .w64 (word64OfBytesLE (bs48.drop 16) 0),
         .int .w64 (word64OfBytesLE (bs48.drop 8) 0), .int .w64 (word64OfBytesLE (bs48.drop 24) 0),
         .int .w64 (pl.atomAddr loadSessionFutVtAtom.id)] := by
    ipm enter as [hctx, hfutSz, hfutAl, hfutBox1, h1472p, h1480p, hu664_808, hu1488_8, hloc', hu296, hwak,
      hu1520_8, h1528_312, hu1840_3792, hu5632_368', hu6000_1312, hsret, hrem', hsess', hopen', hfs', hheap2,
      hwandRes, herr, hok]
    v5_ipm_do prog_enter
    -- Reclaim `1472..1488` at `b30`'s `Op.load` (ElimUninit available via `instHsElimUninitWpOpsLoad`!)
    v5_ipm_do (repeat prog_pure)
    ipm update hu1472_8' consuming [h1472p] by u_reclaim8 _ _
    ipm update hu1480_8' consuming [h1480p] by u_reclaim8 _ _
    ipm have hu664_816 consuming [hu664_808, hu1472_8'] by u_merge_ab (ab 0) 664 808 8 1472
    ipm have hu664_824 consuming [hu664_816, hu1480_8'] by u_merge_ab (ab 0) 664 816 8 1480
    ipm have hu664' consuming [hu664_824, hu1488_8] by u_merge_ab (ab 0) 664 824 8 1488
    -- Reclaim `hfutBox1` (`24` B) and pre-materialize `ab 0 + 328..664` (`336` B) while `ElimUninit` is available
    ipm have [pure hfutNz, hfutBupd] consuming [hfutBox1] by reclaim_boxed24Addr
    ipm update [hfutUn, hfutBlk] from hyp hfutBupd
    ipm have [hu296_32, hu328_336] consuming [hu296] by u_split_ab (ab 0) 296 32 336 328
    ipm update exists tail336, [pure htl336, htail336] from hyp hu328_336
    hs_step_ops
    -- `b31`: `__rust_dealloc(futPtr, 24, 8)`
    v5_ipm_do prog_enter
    hs_step_ops
    hs_exec 1, 4, 3, 0, (E.deallocOk futPtr 24 pa1 sa1), freeBlockNoRefundSpec, [hfutUn, hfutBlk, hheap2] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfutNz⟩
      ipm frame
    ipm intro hheap3
    have hpaOut : pa - (140000 + sops.sessPollPhys) ≤ pa1 := by
      have : mallocPhysCost 24 ≤ 140000 := by decide
      omega
    have hsaOut : sa - (32 + sops.sessPollSlots) ≤ sa1 := by
      have : mallocSlotsCost 24 = 32 := by decide
      omega
    -- Split by `loadRes` BEFORE leaving `b31`? Actually we need `ElimUninit` for `some none` (`hu328_336`),
    -- and we are at `b31` `wpOps []` (no `ElimUninit`)! So materialize `hu328_336` ONLY if we need it —
    -- wait: we can materialize `hu1528` (`none`/`some none`) BEFORE `hs_exec 1, 4`! Let's check!
    -- For `none`: reclaim `h1528_312` (`ptsTo`) at `b178`? No, `retPost []` has `ElimBupd`!
    -- For `some none`: we can materialize `ab 0 + 328..664` (`336` B) right inside `b30` BEFORE `hs_step_ops` or in `b31` BEFORE `hs_exec`!
    -- Let's check: we're AFTER `hs_exec` here, so let's handle `loadRes` cases cleanly!
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    -- Merge `hu1840..7312` (`3792 + 368 + 1312 = 5472`)
    ipm have hu1840_4160 consuming [hu1840_3792, hu5632_368'] by u_merge_ab (ab 0) 1840 3792 368 5632
    ipm have hu1840_5472' consuming [hu1840_4160, hu6000_1312] by u_merge_ab (ab 0) 1840 4160 1312 6000
    -- Now at `b32`: `w0 + 2#64 == 0#64`
    v5_ipm_do prog_enter
    hs_step_ops
    cases hlr : loadRes with
    | none =>
      ipm have [pure hnoneP, hspeW] consuming [hwandRes] by
        (by dsimp only [LoadPollPostWand]; exact Entails.rfl : LoadPollPostWand m.Block sretPtr (ab 0 + 296#64) none w0 bs48 bs312 ⊢ _)
      rcases hnoneP with ⟨hw0Eq, _⟩
      subst hw0Eq
      simp only [show (resultOkNeg2Word + 2#64 == 0#64) = true from rfl, ↓reduceIte]
      -- `b178 → b36 → b37`!
      ipm goal apply by hs_blk178_epilogue
      ipm goal split left [hsret]; · ipm frame
      ipm intro [hsw0, hst40]
      ipm have hspe consuming [hsw0, hst40, hspeW] by (by
        dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hdrop40 : (leBytes64 (word64OfBytesLE (bs48.drop 8) 0) ++
            leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
            leBytes64 (word64OfBytesLE (bs48.drop 24) 0) ++
            leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++
            leBytes64 (word64OfBytesLE (bs48.drop 40) 0)) = bs48.drop 8 := by
          simpa only [List.drop_drop] using pack_leBytes64_5 (bs := bs48.drop 8) (by simp [hbs48Len])
        rw [hdrop40]
        refine Entails.trans (by sep_perm)
          (sepImp_mp (ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗ ptsTo (sretPtr + 8#64) .full (bs48.drop 8)) _) :
        (ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗
          ptsTo (sretPtr + 8#64) .full
            (leBytes64 (word64OfBytesLE (bs48.drop 8) 0) ++
             leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++
             leBytes64 (word64OfBytesLE (bs48.drop 24) 0) ++
             leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++
             leBytes64 (word64OfBytesLE (bs48.drop 40) 0)) ∗
          ((ptsToU64 sretPtr .full (word64OfBytesLE bs48 0) ∗ ptsTo (sretPtr + 8#64) .full (bs48.drop 8)) -∗
            SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ⊢
          PollReadyUnitResultOwn m.Block sretPtr false)
      -- Reclaim `htail336` and `h1528_312` at `retPost []` (ElimBupd available!)
      ipm update hu328_336' consuming [htail336] by ptsTo_reclaim_len 336 htl336
      ipm have hu296' consuming [hu296_32, hu328_336'] by u_merge_ab (ab 0) 296 32 336 328
      ipm update hu1528_312' consuming [h1528_312] by ptsTo_reclaim_len 312 hbs312Len
      ipm have hu1520_320 consuming [hu1520_8, hu1528_312'] by u_merge_ab (ab 0) 1520 8 312 1528
      ipm have hu1520' consuming [hu1520_320, hu1840_5472'] by u_merge_ab (ab 0) 1520 320 5472 1840
      ipm have herr' consuming [herr] by sepForall2_elim pa1 sa1
      ipm goal apply hyp herr'
      ipm goal split left []; · ipm goal pure; exact ⟨trivial, hpaOut, hsaOut⟩
      ipm frame
    | some sessOpt =>
      cases sessOpt with
      | none =>
        ipm have [pure hw0Eq] consuming [hwandRes] by
          (by dsimp only [LoadPollPostWand]; exact Entails.rfl : LoadPollPostWand m.Block sretPtr (ab 0 + 296#64) (some none) w0 bs48 bs312 ⊢ _)
        subst hw0Eq
        simp only [show (vecNoneNicheWord + 2#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do prog_enter; hs_step_ops
        simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true from rfl, ↓reduceIte]
        v5_ipm_do prog_enter; hs_step_ops
        -- Now at `b39` (`ElimBupd` available via `BlockAbsorbsBupd` on `b39`'s `Op.store`!)
        ipm update hu1528_312' consuming [h1528_312] by ptsTo_reclaim_len 312 hbs312Len
        ipm have hu1520_320 consuming [hu1520_8, hu1528_312'] by u_merge_ab (ab 0) 1520 8 312 1528
        ipm have hu1520' consuming [hu1520_320, hu1840_5472'] by u_merge_ab (ab 0) 1520 320 5472 1840
        ipm have hsrPend consuming [hu296_32, htail336] by (by
          dsimp only [SessionRecordPendingOwn]
          refine sepConj_mono_right _ (sepImp_intro ?_)
          unfold SessionRecordRawOwn
          refine pure_sepConj_intro_left (ab0_bound hab (by decide)) ?_
          have hvec : (ptsToU64 (ab 0 + 296#64) .full 0#64 ∗ ptsToU64 (ab 0 + 296#64 + 8#64) .full 8#64 ∗
              ptsToU64 (ab 0 + 296#64 + 16#64) .full 0#64) ⊢
              RustVecVecU8Own m.Block (ab 0 + 296#64) .full [] := by
            unfold RustVecVecU8Own
            refine Entails.trans ?_ (sepExists_intro _ 0)
            refine Entails.trans ?_ (sepExists_intro _ 8#64)
            rw [pure_eq_emp ⟨ab0_bound hab (by decide), Nat.le_refl 0, by decide, by decide, by decide, by decide⟩, emp_sepConj]
            simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl
          have hopt : (ptsToU64 (ab 0 + 296#64 + 24#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 328#64) .full tail336) ⊢
              OptSessionStructureOwn m.Block (ab 0 + 296#64 + 0x18#64) .full none := by
            unfold OptSessionStructureOwn
            refine Entails.trans ?_ (sepExists_intro _ tail336)
            have h320 : (ab 0 + 296#64) + 0x18#64 = ab 0 + 320#64 := ab_add (ab 0) (a := 296) (b := 24) (c := 320) rfl
            have h328 : (ab 0 + 296#64 + 0x18#64) + 8#64 = ab 0 + 328#64 := by rw [h320]; exact ab_add (ab 0) (a := 320) (b := 8) (c := 328) rfl
            rw [pure_eq_emp ⟨by rw [h320]; exact ab0_bound hab (by decide), htl336⟩, emp_sepConj, h328]
            exact Entails.rfl
          exact Entails.trans (by sep_perm) (sepConj_mono hvec hopt) :
          (ptsToUninit (ab 0 + 296#64) 32 ∗ ptsTo (ab 0 + 328#64) .full tail336) ⊢
            SessionRecordPendingOwn m.Block (ab 0 + 296#64) 0#64 8#64 0#64 vecNoneNicheWord [] none)
        ipm have hok' consuming [hok] by
          sepForall7_elim (none : Option (List (List (BitVec 8)) × Option ProtoSessionData))
            0#64 8#64 0#64 vecNoneNicheWord pa1 sa1
        ipm goal apply hyp hok'
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpaOut, hsaOut⟩
        ipm frame
      | some pcPair =>
        rcases pcPair with ⟨prev, curr⟩
        ipm have [pure hw0Cap, hsrW] consuming [hwandRes] by
          (by dsimp only [LoadPollPostWand]; exact Entails.rfl : LoadPollPostWand m.Block sretPtr (ab 0 + 296#64) (some (some (prev, curr))) w0 bs48 bs312 ⊢ _)
        have hw0ne2 : (w0 + 2#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero_iff hw0Cap.2.1)
        have hw0ne1 : (w0 + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg1_add1_ne_zero_iff hw0Cap.1)
        simp only [hw0ne2, Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do prog_enter; hs_step_ops
        simp only [hw0ne1, Bool.false_eq_true, ↓reduceIte]
        -- `b34` (starts with `Op.store`, so `ElimBupd` available!): reclaim `htail336` and store `w4, w5, w6` + `memcpy(ab 0 + 352, ab 0 + 1528, 312)` → `b39`!
        ipm update hu328_336 consuming [htail336] by ptsTo_reclaim_len 336 htl336
        ipm have [hu328_24, hu352_312] consuming [hu328_336] by u_split_ab (ab 0) 328 24 312 352
        ipm have [hu328_8, hu336_16] consuming [hu328_24] by u_split_ab (ab 0) 328 8 16 336
        ipm have [hu336_8, hu344_8] consuming [hu336_16] by u_split_ab (ab 0) 336 8 8 344
        v5_ipm_do prog_enter; hs_step_ops
        hs_exec 6, 10, 3, 1, (E.memcpyOk .full bs312), memcpyUninitSpec, [hu352_312, h1528_312] by
          ipm goal split left []; · ipm goal pure; exact ⟨hbs312Len, ab0_bound hab (by decide), ab0_bound hab (by decide)⟩
          ipm frame
        ipm intro _; ipm intro [h352_312, h1528_312', pure _]
        v5_ipm_do (dsimp only [wpOps]; prog_term)
        -- Now at `b39` (`ElimBupd` available!): reclaim `h1528_312'` and pack `SessionRecordPendingOwn`!
        ipm update hu1528_312' consuming [h1528_312'] by ptsTo_reclaim_len 312 hbs312Len
        ipm have hu1520_320 consuming [hu1520_8, hu1528_312'] by u_merge_ab (ab 0) 1520 8 312 1528
        ipm have hu1520' consuming [hu1520_320, hu1840_5472'] by u_merge_ab (ab 0) 1520 320 5472 1840
        ipm goal apply by hs_pack_sep (by
          dsimp only [SessionRecordPendingOwn]
          refine sepConj_mono_right _ (sepImp_intro ?_)
          have hjoin : (ptsToU64 (ab 0 + 296#64 + 8#64) .full (word64OfBytesLE bs48 0) ∗
              ptsToU64 (ab 0 + 296#64 + 16#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
              ptsToU64 (ab 0 + 296#64 + 24#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
              ptsTo (ab 0 + 328#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 24) 0))) ∗
              ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 32) 0))) ∗
              ptsTo (ab 0 + 344#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 40) 0))) ∗
              ptsTo (ab 0 + 352#64) .full bs312) ⊢
              ptsTo (ab 0 + 296#64 + 8#64) .full (bs48 ++ bs312) := by
            have h48 := split_ptsTo_48_6x64 (ab 0 + 296#64 + 8#64) hbs48Len
            have happ := ptsTo_append (addr := ab 0 + 296#64 + 8#64) (dq := .full) (bs1 := bs48) (bs2 := bs312) (by simp [hbs48Len, hbs312Len])
            rw [show BitVec.ofNat 64 bs48.length = 48#64 by simp [hbs48Len]] at happ
            rw [happ, h48]
            dsimp only [ptsToU64, Val.encodeLE, Val.asInt]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_perm
          refine Entails.trans (by sep_perm :
            _ ⊢ (((ptsToU64 (ab 0 + 296#64) .full w0 ∗ ptsTo (ab 0 + 296#64 + 8#64) .full (bs48 ++ bs312)) -∗
                  SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr) ∗
                 ptsToU64 (ab 0 + 296#64) .full w0 ∗
                 (ptsToU64 (ab 0 + 296#64 + 8#64) .full (word64OfBytesLE bs48 0) ∗
                  ptsToU64 (ab 0 + 296#64 + 16#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
                  ptsToU64 (ab 0 + 296#64 + 24#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
                  ptsTo (ab 0 + 328#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 24) 0))) ∗
                  ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 32) 0))) ∗
                  ptsTo (ab 0 + 344#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 40) 0))) ∗
                  ptsTo (ab 0 + 352#64) .full bs312))) ?_
          exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hjoin)) (sepImp_mp _ _) :
          (ptsToUninit (ab 0 + 296#64) 32 ∗
            ptsTo (ab 0 + 328#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 24) 0))) ∗
            ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 32) 0))) ∗
            ptsTo (ab 0 + 344#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs48.drop 40) 0))) ∗
            ptsTo (ab 0 + 352#64) .full bs312 ∗
            ((ptsToU64 (ab 0 + 296#64) .full w0 ∗ ptsTo (ab 0 + 296#64 + 8#64) .full (bs48 ++ bs312)) -∗
              SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr)) ⊢
            SessionRecordPendingOwn m.Block (ab 0 + 296#64) w0
              (word64OfBytesLE bs48 0) (word64OfBytesLE (bs48.drop 8) 0) (word64OfBytesLE (bs48.drop 16) 0) prev curr)
        ipm frame; ipm intro hsrPend
        ipm have hok' consuming [hok] by
          sepForall7_elim (some (prev, curr)) w0 (word64OfBytesLE bs48 0)
            (word64OfBytesLE (bs48.drop 8) 0) (word64OfBytesLE (bs48.drop 16) 0) pa1 sa1
        ipm goal apply hyp hok'
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpaOut, hsaOut⟩
        ipm frame; ipm exit
        refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; sep_cancel
  -- Dispatch `b28` `condBr` (`dropFn == 0#64`): both `b29` and direct go to `hb30`!
  by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
  · rw [show (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true by simp [hdrop0]]
    simp only [↓reduceIte]
    ipm goal apply by hb30; ipm frame
  · rw [show (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hdrop0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    hs_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
    ipm intro _; ipm intro _
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hb30; ipm frame; ipm exit
    refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; sep_cancel

/-- Physical-memory budget consumed by Stage 1 (`b0..b38` pre-checks). -/
@[expose] def stage1Phys (sops : CliStoresSpqrOps) : Nat :=
  780000 + sops.pollPhys + sops.sessPollPhys

/-- Allocator-slot budget consumed by Stage 1 (`b0..b38` pre-checks). -/
@[expose] def stage1Slots (sops : CliStoresSpqrOps) : Nat :=
  128 + sops.pollSlots + sops.sessPollSlots

private theorem cliAddressOwn_borrow_ref (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢
      CliAddressRef block ptr dq nameBytes devId ∗
        (CliAddressRef block ptr dq nameBytes devId -∗ CliAddressOwn block ptr dq nameBytes devId) := by
  unfold CliAddressOwn CliAddressRef
  ipm enter as [⟨pad7, pure hp, hvec, hdev, hpad⟩]
  ipm goal split left [hvec, hdev]
  · ipm goal split left []; · ipm goal pure; exact hp.1
    ipm frame
  · ipm intro [pure _, hvec', hdev']
    ipm goal exists pad7
    ipm goal split left []; · ipm goal pure; exact hp
    ipm frame

private theorem word64_and1_of_cons {b : BitVec 8} {tl : List (BitVec 8)} (htl : tl.length = 39) :
    (word64OfBytesLE (b :: tl) 0 &&& 1#64) = (b.zeroExtend 64 &&& 1#64) := by
  have ht := word64_truncate8_cons b (rest := tl) (by omega)
  conv => rhs; rw [← ht]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.and_one_is_mod]

/-- Stage 1 pre-checks (`b0..b38`): `is_trusted_identity`, SPK + KPK signature checks, and
`load_session`. Either exits cleanly via `herr` on any Stage-1 error or reaches `b39` (`hb39`)
with `InitiateLocals`, `InitiateWakerSlots`, and `SessionRecordPendingOwn`. -/
theorem hs_stage1_prechecks (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqB dqFs dqSp : Dfrac} {tree : FsTree}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chSess : DirChanges} {bundle : PreKeyBundleData} {pa sa : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hremNe : remotePtr ≠ 0#64) (hremAl : remotePtr.toNat % 8 = 0)
    (hid80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrName : rName.length ≤ 8180)
    (hspkSig : bundle.signedPreKeySig.length < 2 ^ 61)
    (hkpkSig : bundle.kyberPreKeySig.length < 2 ^ 61)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hvalidPeers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hvalidSess : DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev))
    (hdeserBnd : ∀ bs,
      dirGetOpt tree.entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hpa : stage1Phys sops ≤ pa) (hsa : stage1Slots sops ≤ sa)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let peerEval := evalPeerIdentity tree.entries chIdPeers rName
    let sig1Ok := pops.sigVerify bundle.identityKey.publicKey
      bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig
    let sig2Ok := pops.sigVerify bundle.identityKey.publicKey
      (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig
    let loadRes := evalLoadSession sops.sessDec tree.entries chSess rName rDev
    let stage1Ok : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)) :=
      match peerEval with
      | none => none
      | some peerOpt =>
        let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
        if !trusted then none
        else if !sig1Ok then none
        else if !sig2Ok then none
        else loadRes
    (ctx ∗
      ptsToUninit (ab 0) 7312 ∗
      ptsToUninit sretPtr 48 ∗
      ptsToU32 sp0 dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      DirOwn m.Block (idPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜stage1Ok = none ∧ pa - stage1Phys sops ≤ pa' ∧ sa - stage1Slots sops ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗
          PollReadyUnitResultOwn m.Block sretPtr false ∗
          ptsToU32 sp0 dqSp 0#32 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗ retPost []) ∗
      (∀ₛ (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData))
          (prevCap prevBuf prevLen currWord0 : BitVec 64) (pa' sa' : Nat),
        (⌜stage1Ok = some sessOpt ∧ pa - stage1Phys sops ≤ pa' ∧ sa - stage1Slots sops ≤ sa'⌝ ∗
          ctx ∗
          ptsToUninit (ab 0) 128 ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordPendingOwn m.Block (ab 0 + 296#64) prevCap prevBuf prevLen currWord0
            (match sessOpt with | none => [] | some p => p.1)
            (match sessOpt with | none => none | some p => p.2) ∗
          ptsToUninit (ab 0 + 664#64) 832 ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5792 ∗
          ptsToUninit sretPtr 48 ∗
          ptsToU32 sp0 dqSp 0#32 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block (idPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 39
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 prevBuf,
           .int .w64 prevCap, .int .w64 currWord0, .int .w64 prevLen, .int .w64 (ab 0 + 128#64)])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 0
        [.int .w64 sretPtr, .int .w64 remotePtr, .int .w64 localPtr,
         .int .w64 sessPtr, .int .w64 (pl.atomAddr sessionStoreVtAtom.id),
         .int .w64 idPtr, .int .w64 (pl.atomAddr identityStoreVtAtom.id),
         .int .w64 bundlePtr, .int .w64 0#64] := by
  intro peerEval sig1Ok sig2Ok loadRes stage1Ok
  ipm enter as [hctx, huAll, hsret, hsp0, hrem, hpeers, hsess, hbun, hop, hfs, hhp, herr, hb39]
  -- Extract vtable slots for `is_trusted_identity` and its future vtable
  ipm have [hctx, [pure _, hvtTrust], hsret] consuming [hctx, hsret] by
    ctx_to_spatial (vt_slot_is_trusted_id E.hctx)
  ipm have [hctx, [pure _, hvtFut0, hvtFut8, hvtFut16, hvtFut24], hsret] consuming [hctx, hsret] by
    ctx_to_spatial E.hs.vt_is_trusted_id
  -- Rewrite `sp0` as `ab 0 + 7312 + 96` for `b0`'s load
  ipm have hsp0' consuming [hsp0] by (by
    have h7408 : (ab 0 + 7312#64) + 96#64 = sp0 := by
      rw [← hab.2.1]; exact ab_add (ab 0) (a := 7312) (b := 96) (c := 7408) rfl
    rw [h7408]; exact Entails.rfl :
    ptsToU32 sp0 dqSp 0#32 ⊢ ptsToU32 ((ab 0 + 7312#64) + 96#64) dqSp 0#32)
  -- Carve `ptsToUninit (ab 0) 7312` for `b0` and `b1` stores
  ipm have [hu0_128, hu128_7184] consuming [huAll] by u_split (m := 128) (n := 7184) rfl
  ipm have [hu0_8, hu8_120] consuming [hu0_128] by u_split (m := 8) (n := 120) rfl
  ipm have [hu128_168, hu296_7016] consuming [hu128_7184] by u_split_ab (ab 0) 128 168 7016 296
  ipm have [hu128_8, hu136_160] consuming [hu128_168] by u_split_ab (ab 0) 128 8 160 136
  ipm have [hu136_4, hu140_156] consuming [hu136_160] by u_split_ab (ab 0) 136 4 156 140
  ipm have [hu140_4, hu144_152] consuming [hu140_156] by u_split_ab (ab 0) 140 4 152 144
  ipm have [hu144_8, hu152_144] consuming [hu144_152] by u_split_ab (ab 0) 144 8 144 152
  ipm have [hu152_8, hu160_136] consuming [hu152_144] by u_split_ab (ab 0) 152 8 136 160
  ipm have [hu160_8, hu168_128] consuming [hu160_136] by u_split_ab (ab 0) 160 8 128 168
  ipm have [hu168_8, hu176_120] consuming [hu168_128] by u_split_ab (ab 0) 168 8 120 176
  ipm have [hu176_8, hu184_112] consuming [hu176_120] by u_split_ab (ab 0) 176 8 112 184
  ipm have [hu184_8, hu192_104] consuming [hu184_112] by u_split_ab (ab 0) 184 8 104 192
  ipm have [hu192_8, hu200_96] consuming [hu192_104] by u_split_ab (ab 0) 192 8 96 200
  ipm have [hu200_8, hu208_88] consuming [hu200_96] by u_split_ab (ab 0) 200 8 88 208
  ipm have [hu208_8, hu216_80] consuming [hu208_88] by u_split_ab (ab 0) 208 8 80 216
  ipm have [hu216_8, hu224_72] consuming [hu216_80] by u_split_ab (ab 0) 216 8 72 224
  ipm have [hu224_8, hu232_64] consuming [hu224_72] by u_split_ab (ab 0) 224 8 64 232
  ipm have [hu232_8, hu240_56] consuming [hu232_64] by u_split_ab (ab 0) 232 8 56 240
  ipm have [hu240_8, hu248_48] consuming [hu240_56] by u_split_ab (ab 0) 240 8 48 248
  ipm have [hu248_8, hu256_40] consuming [hu248_48] by u_split_ab (ab 0) 248 8 40 256
  ipm have [hu256_8, hu264_32] consuming [hu256_40] by u_split_ab (ab 0) 256 8 32 264
  ipm have [hu264_8, hu272_24] consuming [hu264_32] by u_split_ab (ab 0) 264 8 24 272
  ipm have [hu272_4, hu276_20] consuming [hu272_24] by u_split_ab (ab 0) 272 4 20 276
  ipm have [hu276_4, hu280_16] consuming [hu276_20] by u_split_ab (ab 0) 276 4 16 280
  ipm have [hu280_8, hu288_8] consuming [hu280_16] by u_split_ab (ab 0) 280 8 8 288
  ipm have [hu296_368, hu664_6648] consuming [hu296_7016] by u_split_ab (ab 0) 296 368 6648 664
  ipm have [hu664_800, hu1464_5848] consuming [hu664_6648] by u_split_ab (ab 0) 664 800 5848 1464
  ipm have [hu1464_2, hu1466_5846] consuming [hu1464_5848] by u_split_ab (ab 0) 1464 2 5846 1466
  ipm have [hu1466_6, hu1472_5840] consuming [hu1466_5846] by u_split_ab (ab 0) 1466 6 5840 1472
  ipm have [hu1472_8, hu1480_5832] consuming [hu1472_5840] by u_split_ab (ab 0) 1472 8 5832 1480
  ipm have [hu1480_8, hu1488_5824] consuming [hu1480_5832] by u_split_ab (ab 0) 1480 8 5824 1488
  ipm have [hu1488_8, hu1496_5816] consuming [hu1488_5824] by u_split_ab (ab 0) 1488 8 5816 1496
  ipm have [hu1496_8, hu1504_5808] consuming [hu1496_5816] by u_split_ab (ab 0) 1496 8 5808 1504
  ipm have [hu1504_8, hu1512_5800] consuming [hu1504_5808] by u_split_ab (ab 0) 1504 8 5800 1512
  ipm have [hu1512_8, hu1520_5792] consuming [hu1512_5800] by u_split_ab (ab 0) 1512 8 5792 1520
  ipm have [hu1520_1696, hu3216_4096] consuming [hu1520_5792] by u_split_ab (ab 0) 1520 1696 4096 3216
  ipm have [hu3216_8, hu3224_4088] consuming [hu3216_4096] by u_split_ab (ab 0) 3216 8 4088 3224
  ipm have [hu3224_2408, hu5632_1680] consuming [hu3224_4088] by u_split_ab (ab 0) 3224 2408 1680 5632
  ipm have [hu5632_48, hu5680_1632] consuming [hu5632_1680] by u_split_ab (ab 0) 5632 48 1632 5680
  -- Step `b0` → `b1` up to `Op.callInd` (`is_trusted_identity`)
  v5_ipm_do (prog_enter; dsimp +zetaHave only; prog_steps_block 200)
  v5_ipm_do (prog_enter; dsimp +zetaHave only; prog_steps_block 200)
  -- Reclaim the 3 dead writes (`0`, `1464`, `3216`), pack `InitiateLocals` and `InitiateWakerSlots`, and restore `sp0`!
  ipm have hsp0 consuming [hsp0'] by (by
    have h7408 : (ab 0 + 7312#64) + 96#64 = sp0 := by
      rw [← hab.2.1]; exact ab_add (ab 0) (a := 7312) (b := 96) (c := 7408) rfl
    rw [h7408]; exact Entails.rfl :
    ptsToU32 ((ab 0 + 7312#64) + 96#64) dqSp 0#32 ⊢ ptsToU32 sp0 dqSp 0#32)
  ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0) (bs := Val.encodeLE .w64 (.int .w64 0#64)) (n := 8) rfl
  ipm frame; ipm intro hu0_8'
  ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0 + 1464#64) (bs := Val.encodeLE .w16 (.int .w16 0#16)) (n := 2) rfl
  ipm frame; ipm intro hu1464_2'
  ipm goal apply by hs_reclaim_ptsTo_post (p := ab 0 + 3216#64) (bs := leBytes64 0#64) (n := 8) rfl
  ipm frame; ipm intro hu3216_8'
  ipm have hu0_128' consuming [hu0_8', hu8_120] by u_merge (m := 8) (n := 120) (k := 128) rfl rfl
  ipm have hu1464_8 consuming [hu1464_2', hu1466_6] by u_merge_ab (ab 0) 1464 2 6 1466
  ipm have hu664_808 consuming [hu664_800, hu1464_8] by u_merge_ab (ab 0) 664 800 8 1464
  ipm have hu3216_2416 consuming [hu3216_8', hu3224_2408] by u_merge_ab (ab 0) 3216 8 2408 3224
  ipm have hu1520_4112 consuming [hu1520_1696, hu3216_2416] by u_merge_ab (ab 0) 1520 1696 2416 3216
  ipm goal apply by hs_pack_sep (by
    unfold InitiateLocals
    dsimp only [ptsToU64, ptsToU32, Val.encodeLE, Val.asInt]
    sep_perm :
    (ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
      ptsTo (ab 0 + 136#64) .full (Val.encodeLE .w32 (.int .w32 0#32)) ∗
      ptsToUninit (ab 0 + 140#64) 4 ∗
      ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (.int .w64 remotePtr)) ∗
      ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (.int .w64 localPtr)) ∗
      ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w64 (.int .w64 sessPtr)) ∗
      ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr sessionStoreVtAtom.id))) ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w64 (.int .w64 idPtr)) ∗
      ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr identityStoreVtAtom.id))) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w64 (.int .w64 bundlePtr)) ∗
      ptsTo (ab 0 + 200#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 7295#64))) ∗
      ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w64 (.int .w64 remotePtr)) ∗
      ptsTo (ab 0 + 216#64) .full (Val.encodeLE .w64 (.int .w64 localPtr)) ∗
      ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w64 (.int .w64 sessPtr)) ∗
      ptsTo (ab 0 + 232#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr sessionStoreVtAtom.id))) ∗
      ptsTo (ab 0 + 240#64) .full (Val.encodeLE .w64 (.int .w64 idPtr)) ∗
      ptsTo (ab 0 + 248#64) .full (Val.encodeLE .w64 (.int .w64 (pl.atomAddr identityStoreVtAtom.id))) ∗
      ptsTo (ab 0 + 256#64) .full (Val.encodeLE .w64 (.int .w64 bundlePtr)) ∗
      ptsTo (ab 0 + 264#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
      ptsTo (ab 0 + 272#64) .full (Val.encodeLE .w32 (.int .w32 0#32)) ∗
      ptsToUninit (ab 0 + 276#64) 4 ∗
      ptsTo (ab 0 + 280#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 7295#64))) ∗
      ptsTo (ab 0 + 288#64) .full (Val.encodeLE .w64 (.int .w64 (bundlePtr + 120#64)))) ⊢
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr)
  ipm frame; ipm intro hloc
  ipm goal apply by hs_pack_sep (by
    unfold InitiateWakerSlots
    rw [show ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
        (hsEnvCtx pl ctx m pops sops) 0) = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id from hsSymAddr_0 pl]
    dsimp only [ptsToU64, Val.encodeLE, Val.asInt]
    sep_perm :
    (ptsTo (ab 0 + 1496#64) .full (Val.encodeLE .w64 (.int .w64
        ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
          (hsEnvCtx pl ctx m pops sops) 0))) ∗
      ptsTo (ab 0 + 1504#64) .full (Val.encodeLE .w64 (.int .w64
        ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
          (hsEnvCtx pl ctx m pops sops) 0))) ∗
      ptsTo (ab 0 + 1512#64) .full (Val.encodeLE .w64 (.int .w64 0#64))) ⊢
      InitiateWakerSlots pl (ab 0))
  ipm frame; ipm intro hwk
  -- Call `is_trusted_identity(idPtr, remotePtr, bundlePtr + 120, 0)` (`cc=1`)
  have hmc32 : mallocPhysCost 32 ≤ pa := by
    have : mallocPhysCost 32 ≤ 140000 := by decide
    dsimp only [stage1Phys] at hpa; omega
  have hsc32 : mallocSlotsCost 32 ≤ sa := by
    have : mallocSlotsCost 32 ≤ 32 := by decide
    dsimp only [stage1Slots] at hsa; omega
  hs_ind 1, 4, 2, (E.hs.is_trusted_id_ok idPtr remotePtr (bundlePtr + 120#64) 0#8 pa sa),
      isTrustedIdentitySpec, [hhp] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, hmc32, hsc32⟩
    ipm frame
  ipm intro futPtr; ipm intro vtRet; ipm intro [pure hvtRet, hfut, hhp]
  subst hvtRet
  hs_step_ops
  -- Call `poll_is_trusted_identity(ab 0 + 5632, futPtr, ab 0 + 1496)` (`cc=2`)
  have hpa1 : sops.pollPhys ≤ pa - mallocPhysCost 32 := by
    have : mallocPhysCost 32 ≤ 140000 := by decide
    dsimp only [stage1Phys] at hpa; omega
  have hsa1 : sops.pollSlots ≤ sa - mallocSlotsCost 32 := by
    have : mallocSlotsCost 32 ≤ 32 := by decide
    dsimp only [stage1Slots] at hsa; omega
  ipm have [hremRef, hremW] consuming [hrem] by cliAddressOwn_borrow_ref m.Block remotePtr dqR rName rDev
  ipm have [hik, hbunW] consuming [hbun] by preKeyBundleOwn_as_ik m.Block bundlePtr dqB bundle
  hs_ind_sret 2, 2,
      (E.hs.poll_is_trusted_id_ok (ab 0 + 5632#64) futPtr idPtr remotePtr (bundlePtr + 120#64) 0#8
        .full dqR dqB dqFs tree chIdPeers rName rDev bundle.identityKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
      isTrustedIdentityPollSpec, [hu5632_48, hfut, hpeers, hremRef, hik, hop, hfs, hhp] by
    ipm goal split left []; · ipm goal pure
                              exact ⟨rfl, rfl,
                                ab0_mod8 hab (by decide) (by decide), ab0_bound hab (by decide),
                                hid80, hrName, hvalidPeers, hpa1, hsa1⟩
    ipm frame
  ipm intro ⟨pure pa1, pure sa1, pure hpa1', hres, hfut, hpeers, hremRef, hik, hop, hfs, hhp⟩
  -- Restore `CliAddressOwn` and `PreKeyBundleOwn` immediately
  ipm have hrem consuming [hremW, hremRef] by sepImp_mp _ _
  ipm have hbun consuming [hbunW, hik] by sepImp_mp _ _
  -- Unpack `PollReadyBoolResultOwn` into `(w0, w1, w2, w3, w4, w5)` + proof facts so `b1 → b8..b11` is unified!
  let speW : BitVec 64 → List (BitVec 8) → SepProp := fun w bs =>
    match peerEval with
    | none => (ptsToU64 sretPtr .full w ∗ ptsTo (sretPtr + 8#64) .full bs) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full
    | some _ => emp
  have hunpack :
      PollReadyBoolResultOwn m.Block (ab 0 + 5632#64)
        (peerEval.map fun peerOpt => match peerOpt with | none => true | some known => known == bundle.identityKey) ⊢
      ∃ₛ (w0 : BitVec 64) (bs40 : List (BitVec 8)),
        ⌜w0 ≠ -3#64 ∧ bs40.length = 40 ∧
          (match peerEval with
           | none => w0 ≠ -2#64
           | some peerOpt =>
             let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
             w0 = resultOkNeg2Word ∧
               ((word64OfBytesLE bs40 0 &&& 1#64) == 0#64) = !trusted)⌝ ∗
        ptsToU64 (ab 0 + 5632#64) .full w0 ∗
        ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
        ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
        ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
        ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        speW w0 bs40 := by
    dsimp only [speW]
    cases hpe : peerEval with
    | none =>
      dsimp only [Option.map, PollReadyBoolResultOwn]
      ipm enter as [hsrc]
      ipm have [⟨w0, bs40, pure hp, hw0, hbs40, hrel⟩] consuming [hsrc] by
        relocHead_speAny m.Block (ab 0 + 5632#64) sretPtr hsret48
      ipm goal exists w0, bs40
      have hsp := split_ptsTo_40_5x64 (ab 0 + 5640#64) hp.2
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
      ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hbs40] by (by
        rw [show ab 0 + 5632#64 + 8#64 = ab 0 + 5640#64 by rw [BitVec.add_assoc]; rfl, hsp]; exact Entails.rfl :
        ptsTo (ab 0 + 5632#64 + 8#64) .full bs40 ⊢
          ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
          ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
          ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
          ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
          ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0))
      ipm goal split left []
      · ipm goal pure; exact ⟨hp.1.2, hp.2, hp.1.1⟩
      ipm frame
    | some peerOpt =>
      dsimp only [Option.map, PollReadyBoolResultOwn]
      ipm enter as [⟨tail39, pure hp, hw0, hb8, htl39⟩]
      let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
      let bs40 : List (BitVec 8) := (if trusted then 1#8 else 0#8) :: tail39
      have hl40 : bs40.length = 40 := by simp [bs40, hp.2]
      ipm have hbs40 consuming [hb8, htl39] by (by
        have ha1 := ptsTo_append (addr := ab 0 + 5640#64) (dq := .full)
          (bs1 := [if trusted then 1#8 else 0#8]) (bs2 := tail39) (by simp [hp.2])
        dsimp only [List.length_singleton] at ha1
        have h40 : ab 0 + 5632#64 + 8#64 = ab 0 + 5640#64 := ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl
        have h41 : ab 0 + 5632#64 + 9#64 = ab 0 + 5640#64 + 1#64 := by
          rw [ab_add (ab 0) (a := 5632) (b := 9) (c := 5641) rfl, ab_add (ab 0) (a := 5640) (b := 1) (c := 5641) rfl]
        dsimp only [ptsToU8]; rw [h40, h41, ← ha1]; exact Entails.rfl :
        (ptsToU8 (ab 0 + 5632#64 + 8#64) .full (if trusted then 1#8 else 0#8) ∗
          ptsTo (ab 0 + 5632#64 + 9#64) .full tail39) ⊢ ptsTo (ab 0 + 5640#64) .full bs40)
      have hsp := split_ptsTo_40_5x64 (ab 0 + 5640#64) hl40
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
      ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hbs40] by (by
        rw [hsp]; exact Entails.rfl :
        ptsTo (ab 0 + 5640#64) .full bs40 ⊢
          ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
          ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
          ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
          ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
          ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0))
      ipm goal exists resultOkNeg2Word, bs40
      ipm goal split left []
      · ipm goal pure
        refine ⟨by decide, hl40, rfl, ?_⟩
        dsimp only [bs40, trusted]
        rw [word64_and1_of_cons hp.2]
        have hb : ∀ b : Bool, (BitVec.zeroExtend 64 (if b = true then 1#8 else 0#8) &&& 1#64 == 0#64) = !b := by decide
        exact hb _
      · ipm frame
  ipm have [⟨w0, bs40, pure hw0P, hw0, hw1, hw2, hw3, hw4, hw5, hspeW⟩] consuming [hres] by hunpack
  -- Step tail of `b1` → `b8` (`w0 ≠ -3#64`)
  hs_step_ops
  have hw0add3 : (w0 + 3#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (neg3_add3_ne_zero_iff hw0P.1)
  simp only [hw0add3, Bool.not_false, ↓reduceIte]
  v5_ipm_do prog_enter; hs_step_ops
  -- Factor `b10..b13` (shared after `dropFn == 0` / `dropFn ≠ 0` in `b8`)
  have hb10 :
      (ctx ∗
        ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
        ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64 ∗
        ptsToU64 (ab 0 + 1472#64) .full futPtr ∗
        ptsToU64 (ab 0 + 1480#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
        ptsToU64 (ab 0 + 5632#64) .full w0 ∗
        ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs40 0) ∗
        ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
        ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
        ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        BoxedFuture32TrustOwn m.Block futPtr idPtr remotePtr (bundlePtr + 120#64) 0#8 1#8 ∗
        speW w0 bs40 ∗
        ptsToUninit (ab 0) 128 ∗
        InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (ab 0 + 296#64) 368 ∗
        ptsToUninit (ab 0 + 664#64) 808 ∗
        ptsToUninit (ab 0 + 1488#64) 8 ∗
        InitiateWakerSlots pl (ab 0) ∗
        ptsToUninit (ab 0 + 1520#64) 4112 ∗
        ptsToUninit (ab 0 + 5680#64) 1632 ∗
        ptsToUninit sretPtr 48 ∗ ptsToU32 sp0 dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗
        (∀ₛ (pa' sa' : Nat),
          (⌜stage1Ok = none ∧ pa - stage1Phys sops ≤ pa' ∧ sa - stage1Slots sops ≤ sa'⌝ ∗
            ctx ∗ ptsToUninit (ab 0) 7312 ∗
            PollReadyUnitResultOwn m.Block sretPtr false ∗
            ptsToU32 sp0 dqSp 0#32 ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block (idPtr + 40#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗ retPost []) ∗
        (∀ₛ (sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData))
            (prevCap prevBuf prevLen currWord0 : BitVec 64) (pa' sa' : Nat),
          (⌜stage1Ok = some sessOpt ∧ pa - stage1Phys sops ≤ pa' ∧ sa - stage1Slots sops ≤ sa'⌝ ∗
            ctx ∗
            ptsToUninit (ab 0) 128 ∗
            InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
            SessionRecordPendingOwn m.Block (ab 0 + 296#64) prevCap prevBuf prevLen currWord0
              (match sessOpt with | none => [] | some p => p.1)
              (match sessOpt with | none => none | some p => p.2) ∗
            ptsToUninit (ab 0 + 664#64) 832 ∗
            InitiateWakerSlots pl (ab 0) ∗
            ptsToUninit (ab 0 + 1520#64) 5792 ∗
            ptsToUninit sretPtr 48 ∗
            ptsToU32 sp0 dqSp 0#32 ∗
            CliAddressOwn m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block (idPtr + 40#64)
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 39
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 prevBuf,
             .int .w64 prevCap, .int .w64 currWord0, .int .w64 prevLen, .int .w64 (ab 0 + 128#64)])) ⊢
      hsWpBlock pl ctx m pops sops ab retPost tailPost 10
        [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 w0,
         .int .w64 futPtr, .int .w64 (word64OfBytesLE (bs40.drop 32) 0),
         .int .w64 (pl.atomAddr isTrustedIdentityFutVtAtom.id),
         .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
         .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
         .int .w64 (word64OfBytesLE bs40 0),
         .int .w64 (word64OfBytesLE (bs40.drop 16) 0)] := by
    ipm enter as [hctx, hvt8, hvt16, h1472, h1480, hw0, hw1, hw2, hw3, hw4, hw5, hfut, hspeW,
      hu0, hloc, hu296, hu664, hu1488, hwk, hu1520, hu5680, hsret, hsp0, hrem, hpeers, hsess, hbun, hop, hfs, hhp, herr, hb39]
    -- `b10` → `b11` (`32#64 == 0#64` is `false` folded automatically by `prog_steps_block`)
    v5_ipm_do (prog_enter; prog_steps_block 200)
    v5_ipm_do prog_enter; hs_step_ops
    -- Reclaim `hfut`, `1472`, `1480`, `5632..5680` right before `b11`'s `Op.call` (`__rust_dealloc`)!
    ipm have [pure hfutNz, hfRec] consuming [hfut] by reclaim_boxed32Trust
    ipm update [huFut, hblkFut] consuming [hfRec] by Entails.rfl
    ipm update hu1472 consuming [h1472] by u_reclaim8 _ _
    ipm update hu1480 consuming [h1480] by u_reclaim8 _ _
    ipm update hu5632 consuming [hw0] by u_reclaim8 _ _
    ipm update hu5640 consuming [hw1] by u_reclaim8 _ _
    ipm update hu5648 consuming [hw2] by u_reclaim8 _ _
    ipm update hu5656 consuming [hw3] by u_reclaim8 _ _
    ipm update hu5664 consuming [hw4] by u_reclaim8 _ _
    ipm update hu5672 consuming [hw5] by u_reclaim8 _ _
    ipm have hu1472_16 consuming [hu1472, hu1480] by u_merge_ab (ab 0) 1472 8 8 1480
    ipm have hu1472_24 consuming [hu1472_16, hu1488] by u_merge_ab (ab 0) 1472 16 8 1488
    ipm have hu664_832 consuming [hu664, hu1472_24] by u_merge_ab (ab 0) 664 808 24 1472
    ipm have hu5632_16 consuming [hu5632, hu5640] by u_merge_ab (ab 0) 5632 8 8 5640
    ipm have hu5632_24 consuming [hu5632_16, hu5648] by u_merge_ab (ab 0) 5632 16 8 5648
    ipm have hu5632_32 consuming [hu5632_24, hu5656] by u_merge_ab (ab 0) 5632 24 8 5656
    ipm have hu5632_40 consuming [hu5632_32, hu5664] by u_merge_ab (ab 0) 5632 32 8 5664
    ipm have hu5632_48 consuming [hu5632_40, hu5672] by u_merge_ab (ab 0) 5632 40 8 5672
    ipm have hu5632_1680 consuming [hu5632_48, hu5680] by u_merge_ab (ab 0) 5632 48 1632 5680
    ipm have hu1520_5792 consuming [hu1520, hu5632_1680] by u_merge_ab (ab 0) 1520 4112 1680 5632
    hs_exec 1, 4, 3, 0, (E.deallocOk futPtr 32 pa1 sa1), freeBlockNoRefundSpec, [huFut, hblkFut, hhp] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hfutNz⟩
      ipm frame
    ipm intro hhp
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    -- `b12`: branch on `!(w0 + 2 == 0)`
    v5_ipm_do prog_enter; hs_step_ops
    cases hpe : peerEval with
    | none =>
      have hw0ne2 : w0 ≠ -2#64 := by simpa [hpe] using hw0P.2.2
      have hstNone : stage1Ok = none := by simp [stage1Ok, hpe]
      rw [show (w0 + 2#64 == 0#64) = false from beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero_iff hw0ne2)]
      simp only [Bool.not_false, ↓reduceIte]
      ipm goal apply by hs_blk36_epilogue ab retPost tailPost sretPtr w0
        (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0)
        (word64OfBytesLE (bs40.drop 16) 0) (word64OfBytesLE (bs40.drop 24) 0)
        (word64OfBytesLE (bs40.drop 32) 0)
      ipm frame
      ipm intro [hs0, hs40]
      ipm have hs40' consuming [hs40] by (by
        rw [pack_leBytes64_5 hw0P.2.1]; exact Entails.rfl :
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 (word64OfBytesLE bs40 0) ++ leBytes64 (word64OfBytesLE (bs40.drop 8) 0) ++
           leBytes64 (word64OfBytesLE (bs40.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs40.drop 24) 0) ++
           leBytes64 (word64OfBytesLE (bs40.drop 32) 0)) ⊢
          ptsTo (sretPtr + 8#64) .full bs40)
      ipm have hspe consuming [hs0, hs40', hspeW] by (by
        dsimp only [speW]; rw [hpe]; dsimp only
        exact Entails.trans (by sep_perm : _ ⊢
          (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
            (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40))) (sepImp_mp _ _) :
        (ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40 ∗ speW w0 bs40) ⊢
          SignalProtocolErrorAnyOwn m.Block sretPtr .full)
      ipm have hunit consuming [hspe] by (by dsimp only [PollReadyUnitResultOwn]; exact Entails.rfl :
        SignalProtocolErrorAnyOwn m.Block sretPtr .full ⊢ PollReadyUnitResultOwn m.Block sretPtr false)
      ipm update huAll' consuming [hu0, hloc, hu296, hu664_832, hwk, hu1520_5792] by
        reclaim_alloca_from_stage1 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
      ipm have herr' consuming [herr] by sepForall2_elim pa1 sa1
      ipm goal apply hyp herr'
      ipm goal split left []
      · ipm goal pure
        have hmc : mallocPhysCost 32 ≤ 140000 := by decide
        have hsc : mallocSlotsCost 32 ≤ 32 := by decide
        exact ⟨hstNone, by dsimp only [stage1Phys] at hpa ⊢; omega, by dsimp only [stage1Slots] at hsa ⊢; omega⟩
      · ipm frame
    | some peerOpt =>
      have hw0Eq := hw0P.2.2
      rw [hpe] at hw0Eq; dsimp only at hw0Eq
      rw [hw0Eq.1]
      simp only [show (resultOkNeg2Word + 2#64 == 0#64) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- `b13`: branch on `(w1 &&& 1 == 0)` (`trusted == false` -> `b22`, `trusted == true` -> `b14`)
      v5_ipm_do (prog_enter; prog_steps_block 200)
      rw [hw0Eq.2]
      cases htr : (match peerOpt with | none => true | some known => known == bundle.identityKey) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hpa22 : 523712 ≤ pa1 := by
          have : mallocPhysCost 32 ≤ 140000 := by decide
          dsimp only [stage1Phys] at hpa; omega
        have hsa22 : 32 ≤ sa1 := by
          have : mallocSlotsCost 32 ≤ 32 := by decide
          dsimp only [stage1Slots] at hsa; omega
        have hstNone : stage1Ok = none := by simp [stage1Ok, hpe, htr]
        ipm have [hu1520_a, hu5632_a] consuming [hu1520_5792] by u_split_ab (ab 0) 1520 4112 1680 5632
        ipm have [hu5632_32a, hu5664_a] consuming [hu5632_a] by u_split_ab (ab 0) 5632 32 1648 5664
        ipm goal apply by hs_blk22_untrusted_err E hab retPost tailPost
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr (dqR := dqR) (rDev := rDev)
          hsret48 hremNe hremAl hrName hpa22 hsa22
        ipm frame
        ipm intro pa2; ipm intro sa2
        ipm intro [pure hpa2, hloc', hu5632_32a', hunit, hrem', hhp']
        ipm have hu5632_a' consuming [hu5632_32a', hu5664_a] by u_merge_ab (ab 0) 5632 32 1648 5664
        ipm have hu1520_5792' consuming [hu1520_a, hu5632_a'] by u_merge_ab (ab 0) 1520 4112 1680 5632
        ipm update huAll' consuming [hu0, hloc', hu296, hu664_832, hwk, hu1520_5792'] by
          reclaim_alloca_from_stage1 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
        ipm have herr' consuming [herr] by sepForall2_elim pa2 sa2
        ipm goal apply hyp herr'
        ipm goal split left []
        · ipm goal pure
          have hmc : mallocPhysCost 32 ≤ 140000 := by decide
          have hsc : mallocSlotsCost 32 ≤ 32 := by decide
          exact ⟨hstNone, by dsimp only [stage1Phys] at hpa ⊢; omega, by dsimp only [stage1Slots] at hsa ⊢; omega⟩
        · ipm frame; ipm exit
          refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; sep_cancel
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hpa14 : 350000 ≤ pa1 := by
          have : mallocPhysCost 32 ≤ 140000 := by decide
          dsimp only [stage1Phys] at hpa; omega
        have hsa14 : 64 ≤ sa1 := by
          have : mallocSlotsCost 32 ≤ 32 := by decide
          dsimp only [stage1Slots] at hsa; omega
        ipm have [hu1520_b, hu5632_b] consuming [hu1520_5792] by u_split_ab (ab 0) 1520 4112 1680 5632
        ipm have [hu5632_32b, hu5664_b] consuming [hu5632_b] by u_split_ab (ab 0) 5632 32 1648 5664
        ipm goal apply by hs_blk14_verify_sigs E hab retPost tailPost
          sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
          (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 8) 0)
          (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 16) 0)
          (dqB := dqB) hsret48 hspkSig hkpkSig hkpkLen hpa14 hsa14
        ipm frame
        by_cases hsigBoth : sig1Ok = true ∧ sig2Ok = true
        · ipm goal split left []
          · -- Signature check failed (vacuous under `hsigBoth`)
            ipm intro pa2; ipm intro sa2
            ipm intro [pure hsigErr, _, _, _, _, _]
            exfalso
            rcases hsigErr.1 with h1 | h2
            · exact Bool.false_ne_true (h1.symm.trans hsigBoth.1)
            · exact Bool.false_ne_true (h2.symm.trans hsigBoth.2)
          · -- Both signatures verified -> `b20` (`hs_blk20_load_session`)!
            ipm intro pa2; ipm intro sa2
            ipm intro [pure hsigOk, hloc', hsret', hu5632_32b', hbun', hhp']
            ipm have hu5632_b' consuming [hu5632_32b', hu5664_b] by u_merge_ab (ab 0) 5632 32 1648 5664
            ipm have hu1520_5792' consuming [hu1520_b, hu5632_b'] by u_merge_ab (ab 0) 1520 4112 1680 5632
            have hpa20 : 140000 + sops.sessPollPhys ≤ pa2 := by
              have : mallocPhysCost 32 ≤ 140000 := by decide
              dsimp only [stage1Phys] at hpa; omega
            have hsa20 : 32 + sops.sessPollSlots ≤ sa2 := by
              have : mallocSlotsCost 32 ≤ 32 := by decide
              dsimp only [stage1Slots] at hsa; omega
            have hstLoad : stage1Ok = loadRes := by
              simp [stage1Ok, hpe, htr, sig1Ok, sig2Ok, hsigOk.1, hsigOk.2.1]
            ipm goal apply by hs_blk20_load_session E hab retPost tailPost
              sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
              (dqR := dqR) (dqFs := dqFs) (tree := tree) (chSess := chSess) (rDev := rDev)
              hsret48 hrName hvalidSess hdeserBnd hpa20 hsa20
            ipm frame
            ipm goal split left []
            · ipm exit; refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; sep_cancel
            cases hld : loadRes with
            | none =>
              ipm goal split right []
              · -- `load_session` returned `Err`
                ipm intro pa3; ipm intro sa3
                ipm intro [pure hldErr, hctx'', hloc'', hu296'', hu664'', hwk'', hu1520'', hunit, hrem'', hsess'', hop'', hfs'', hhp'']
                ipm update huAll'' consuming [hu0, hloc'', hu296'', hu664'', hwk'', hu1520''] by
                  reclaim_alloca_from_stage1 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
                ipm have herr' consuming [herr] by sepForall2_elim pa3 sa3
                ipm goal apply hyp herr'
                ipm goal split left []
                · ipm goal pure
                  have hmc : mallocPhysCost 32 ≤ 140000 := by decide
                  have hsc : mallocSlotsCost 32 ≤ 32 := by decide
                  exact ⟨by rw [hstLoad, hld],
                    by dsimp only [stage1Phys] at hpa ⊢; omega,
                    by dsimp only [stage1Slots] at hsa ⊢; omega⟩
                · ipm frame
              · -- `load_session` returned `Ok` (vacuous under `hld : loadRes = none`)
                ipm intro sessOpt; ipm intro w0'; ipm intro w1'; ipm intro w2'; ipm intro w3'; ipm intro pa3; ipm intro sa3
                ipm intro [pure hldOk, _]
                dsimp only [loadRes] at hld; cases (hld.symm.trans hldOk.1)
            | some sessVal =>
              ipm goal split left []
              · -- `load_session` returned `Err` (vacuous under `hld : loadRes = some sessVal`)
                ipm intro pa3; ipm intro sa3
                ipm intro [pure hldErr, _]
                dsimp only [loadRes] at hld; cases (hld.symm.trans hldErr.1)
              · -- `load_session` returned `Ok` -> `hb39`!
                ipm intro sessOpt; ipm intro w0'; ipm intro w1'; ipm intro w2'; ipm intro w3'; ipm intro pa3; ipm intro sa3
                ipm intro [pure hldOk, hctx'', hloc'', hsrPend, hu664'', hwk'', hu1520'', hsret'', hrem'', hsess'', hop'', hfs'', hhp'']
                ipm have hb39' consuming [hb39] by sepForall7_elim sessOpt w0' w1' w2' w3' pa3 sa3
                ipm goal apply hyp hb39'
                ipm goal split left []
                · ipm goal pure
                  have hmc : mallocPhysCost 32 ≤ 140000 := by decide
                  have hsc : mallocSlotsCost 32 ≤ 32 := by decide
                  exact ⟨by rw [hstLoad]; exact hldOk.1,
                    by dsimp only [stage1Phys] at hpa ⊢; omega,
                    by dsimp only [stage1Slots] at hsa ⊢; omega⟩
                · ipm frame
        · ipm goal split right []
          · -- Signature check failed
            ipm intro pa2; ipm intro sa2
            ipm intro [pure hsigErr, hloc', hu5632_32b', hunit, hbun', hhp']
            have hstNone : stage1Ok = none := by
              rcases hsigErr.1 with h1 | h2
              · simp [stage1Ok, hpe, htr, sig1Ok, h1]
              · simp [stage1Ok, hpe, htr, sig2Ok, h2]
            ipm have hu5632_b' consuming [hu5632_32b', hu5664_b] by u_merge_ab (ab 0) 5632 32 1648 5664
            ipm have hu1520_5792' consuming [hu1520_b, hu5632_b'] by u_merge_ab (ab 0) 1520 4112 1680 5632
            ipm update huAll' consuming [hu0, hloc', hu296, hu664_832, hwk, hu1520_5792'] by
              reclaim_alloca_from_stage1 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
            ipm have herr' consuming [herr] by sepForall2_elim pa2 sa2
            ipm goal apply hyp herr'
            ipm goal split left []
            · ipm goal pure
              have hmc : mallocPhysCost 32 ≤ 140000 := by decide
              have hsc : mallocSlotsCost 32 ≤ 32 := by decide
              exact ⟨hstNone, by dsimp only [stage1Phys] at hpa ⊢; omega, by dsimp only [stage1Slots] at hsa ⊢; omega⟩
            · ipm frame; ipm exit
              refine Entails.trans (sepConj_mono_left _ (AtomSep.pers_elim _)) ?_; sep_cancel
          · -- Both signatures verified (vacuous under `¬ hsigBoth`)
            ipm intro pa2; ipm intro sa2
            ipm intro [pure hsigOk, _, _, _, _, _]
            exfalso; exact hsigBoth ⟨hsigOk.1, hsigOk.2.1⟩
  -- Dispatch `b8` `condBr` (`dropFn == 0#64`): both `b9` and direct go to `hb10`!
  by_cases hdrop0 : pl.atomAddr cliDropGlueGetIdentityClosureAtom.id = 0#64
  · rw [show (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true by simp [hdrop0]]
    simp only [↓reduceIte]
    ipm goal apply by hb10; ipm frame; ipm exit
    exact Entails.trans (AtomSep.sepConj_elim_right _ _) (by rw [sepConj_assoc]; exact Entails.rfl)
  · rw [show (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hdrop0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_enter; hs_step_ops
    hs_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
    ipm intro _; ipm intro _
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by hb10; ipm frame; ipm exit
    refine Entails.trans (sepConj_mono (AtomSep.pers_elim _) Entails.rfl) ?_
    refine Entails.trans (sepConj_mono
      (by sep_cancel : _ ⊢ ctx ∗
        ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 8#64) .discarded 32#64 ∗
        ptsToU64 (pl.atomAddr isTrustedIdentityFutVtAtom.id + 16#64) .discarded 8#64)
      (by rw [sepConj_assoc]; exact Entails.rfl)) ?_
    simp only [sepConj_assoc]; exact Entails.rfl

end HsStage1Prechecks

end LibsignalBinary.Proofs.Cli.HandshakeInitiate1
