/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` ProofLib V5 Infrastructure, Helpers, & Return Epilogues (`Cli.HandshakeDecryptPrekey1`)

Provides universal ProofLib V5 infrastructure (`mdpEnvCtx`, `mdpWpBlock`, `mdpWpOps`, `MdpEnv`,
direct/indirect call dispatchers, IPM helpers and macros), layout/word helpers, and shared
return/drop epilogues (`b565..b575`) for `message_decrypt_prekey<handshake::Coins>` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded Reaches StackBelow
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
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
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_cc cliHsMsgDecryptPrekey_ccTable
  cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustAllocSym rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
  cliDropGlueGetIdentityClosureAtom
  loadSessionSym storeSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym isTrustedIdentitySym getSignedPreKeySym getPreKeySym
  removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
  DynFutureVtableLoaded StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  hrm_memcpy_uninit_ok tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_toNat ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (ofNat64_sub_one)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 split_ptsTo_word128 leBytes64_word64_exact
)

/-! ## 1. Universal ProofLib V5 Infrastructure (`mdpEnvCtx`, `mdpWpBlock`, `mdpWpOps`) -/

@[expose] def mdpMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10928 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack +
    m.mallocStackNeed + m.freeStackNeed + m.reallocStackNeed

@[expose] def mdpSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match cliHsMsgDecryptPrekey_hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match cliHsMsgDecryptPrekey_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match cliHsMsgDecryptPrekey_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

abbrev MdpHab (sp0 : BitVec 64) (ab : AllocaId → BitVec 64) : Prop :=
  sp0.toNat % 16 = 0 ∧ ab 0 + 3312#64 = sp0 ∧
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 3312 ≤ 2 ^ 64 ∧ 3312 ≤ sp0.toNat

@[expose] def mdpEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Arm64EnvCtx where
  callConvs := cliHsMsgDecryptPrekey_ccTable
  symAddr := mdpSymAddr pl
  calls := fun sym ccId spec =>
    ∃ desc ∈ cliHsMsgDecryptPrekey_hints.callees,
      desc.sym = sym ∧ desc.ccId = ccId ∧
      ∀ calleeCc sig,
        cliHsMsgDecryptPrekey_ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (mdpMcs m pops sops) desc.flavor = some sig →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)
  callsInd := fun targetPc ccId spec =>
    ∀ calleeCc sig,
      cliHsMsgDecryptPrekey_ccTable.lookup ccId = some calleeCc →
      callConvToCallSig? calleeCc (mdpMcs m pops sops) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)

theorem mdp_callees_sym_unique :
    cliHsMsgDecryptPrekey_hints.callees.all (fun d =>
      (match cliHsMsgDecryptPrekey_hints.callees.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.flavor == .sysv) &&
      (match d.target with | .sym _ true => false | _ => true)) = true := by
  decide +kernel

theorem mdp_syms_resolve_ok :
    cliHsMsgDecryptPrekey_hints.syms.all (fun d =>
      (cliHsMsgDecryptPrekey_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (match cliHsMsgDecryptPrekey_hints.syms.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false)) = true := by
  decide +kernel

theorem mdp_dataRefs_resolve_ok :
    cliHsMsgDecryptPrekey_hints.dataRefs.all (fun d =>
      (cliHsMsgDecryptPrekey_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (cliHsMsgDecryptPrekey_hints.syms.find? (fun s => s.sym == d.sym)).isNone &&
      (match cliHsMsgDecryptPrekey_hints.dataRefs.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.symAddend == 0)) = true := by
  decide +kernel

theorem mdp_indCalls_ok :
    cliHsMsgDecryptPrekey_hints.indCalls.all (fun d =>
      (!d.isTail) && (d.flavor == .sysv) &&
      (match cliHsMsgDecryptPrekey_ccTable.lookup d.ccId with
       | some cc => (callConvToCallSig? cc 0 .sysv).isSome
       | none => false)) = true := by
  decide +kernel

theorem mdpSymAddr_callee (pl : LinkPlacement) {desc : Arm64AtomCalleeDesc}
    (hd : desc ∈ cliHsMsgDecryptPrekey_hints.callees) :
    mdpSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend ∧
    desc.flavor = .sysv ∧
    pl.isUndefWeakTarget desc.target = false := by
  have hall := List.all_eq_true.mp mdp_callees_sym_unique desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hfind, hflav⟩, hstrong⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold mdpSymAddr
    cases hf : cliHsMsgDecryptPrekey_hints.callees.find? (fun d' => d'.sym == desc.sym) with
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

theorem mdp_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) :
    Arm64ExtSound onExit ctx (mdpEnvCtx pl ctx m pops sops) (fun _ => mdpMcs m pops sops) .sysv := by
  intro sym ccId cc sig spec hExt hLk hSig
  rcases hExt with ⟨desc, hd, rfl, rfl, hFn⟩
  obtain ⟨hAddr, hFlav, _⟩ := mdpSymAddr_callee pl hd
  dsimp only [mdpEnvCtx] at hLk ⊢
  rw [hAddr]
  rw [← hFlav] at hSig
  exact (hFn cc sig hLk hSig).2

abbrev mdpWpBlock {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) blkId args

abbrev mdpWpOps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val) (k : List Val → SepProp) : SepProp :=
  wpOps (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    ab (fun o _ => onExit o) ops env k

@[expose] def mdpRegsOfGprs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64,
    x6 := xs.getD 6 0#64, x7 := xs.getD 7 0#64 }

@[expose] def mdpRegsOfSret (sret : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { mdpRegsOfGprs xs with x8 := sret }

@[expose] def mdpCheckCalleeGpr (sym : SymId) (ccId : CallConvId) (nA nR : Nat) : Bool :=
  decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (match cliHsMsgDecryptPrekey_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliHsMsgDecryptPrekey_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def mdpCheckCalleeSret (sym : SymId) (ccId : CallConvId) (nA : Nat) : Bool :=
  decide (nA ≤ 8) &&
  (match cliHsMsgDecryptPrekey_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliHsMsgDecryptPrekey_ccTable.lookup ccId == some (aapcs64Sret nA))

@[expose] def mdpCheckIndGpr (ccId : CallConvId) (nA nR : Nat) : Bool :=
  decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (cliHsMsgDecryptPrekey_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def mdpCheckIndSret (ccId : CallConvId) (nA : Nat) : Bool :=
  decide (nA ≤ 8) &&
  (cliHsMsgDecryptPrekey_ccTable.lookup ccId == some (aapcs64Sret nA))

theorem mdp_ext_calls_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit (mdpSymAddr pl sym) ctx abi)
    (hChk : mdpCheckCalleeGpr sym ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    MidProg.empty.fns sym = none ∧
    (mdpEnvCtx pl ctx m pops sops).calls sym ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (mdpRegsOfGprs xs))
        (fun xs rs => abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs rs))) := by
  unfold mdpCheckCalleeGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨hA, hR⟩, hfind⟩, hcc⟩
  refine ⟨rfl, ?_⟩
  cases hf : cliHsMsgDecryptPrekey_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliHsMsgDecryptPrekey_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := mdpSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = CallSig.c nA nR (mdpMcs m pops sops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (mdpMcs m pops sops) .sysv hA (by omega)))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem mdp_ext_calls_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit (mdpSymAddr pl sym) ctx abi)
    (hChk : mdpCheckCalleeSret sym ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    MidProg.empty.fns sym = none ∧
    (mdpEnvCtx pl ctx m pops sops).calls sym ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (mdpRegsOfSret sret xs))
        (fun sret xs => abi.post (mdpRegsOfSret sret xs) default)) := by
  unfold mdpCheckCalleeSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨hA, hfind⟩, hcc⟩
  refine ⟨rfl, ?_⟩
  cases hf : cliHsMsgDecryptPrekey_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliHsMsgDecryptPrekey_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := mdpSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = aapcs64SretCallSig nA (mdpMcs m pops sops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (mdpMcs m pops sops) .sysv hA))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem mdp_ext_ind_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (targetPc : BitVec 64) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hChk : mdpCheckIndGpr ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    (mdpEnvCtx pl ctx m pops sops).callsInd targetPc ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (mdpRegsOfGprs xs))
        (fun xs rs => abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs rs))) := by
  unfold mdpCheckIndGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨hA, hR⟩, hcc⟩
  intro calleeCc sig hLk hSig
  rw [hcc] at hLk; cases hLk
  have hSigEq : sig = CallSig.c nA nR (mdpMcs m pops sops) .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (mdpMcs m pops sops) .sysv hA (by omega)))
  subst hSigEq
  exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem mdp_ext_ind_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (targetPc : BitVec 64) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hChk : mdpCheckIndSret ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (mdpEnvCtx pl ctx m pops sops).callsInd targetPc ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (mdpRegsOfSret sret xs))
        (fun sret xs => abi.post (mdpRegsOfSret sret xs) default)) := by
  unfold mdpCheckIndSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨hA, hcc⟩
  intro calleeCc sig hLk hSig
  rw [hcc] at hLk; cases hLk
  have hSigEq : sig = aapcs64SretCallSig nA (mdpMcs m pops sops) .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (mdpMcs m pops sops) .sysv hA))
  subst hSigEq
  exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem mdp_wp_abi_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : mdpSymAddr pl sym = addr)
    (hChk : mdpCheckCalleeGpr sym ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (mdpRegsOfGprs xs) ∗
      (abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs []) -∗ mdpWpOps pl ctx m pops sops ab rest env k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := mdp_ext_calls_gpr sym ccId nA 0 hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_gpr0 hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem mdp_wp_abi_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : mdpSymAddr pl sym = addr)
    (hChk : mdpCheckCalleeGpr sym ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (mdpRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs [r0]) -∗
        mdpWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := mdp_ext_calls_gpr sym ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr1 hNone hExt hArgs hLen Entails.rfl fun r0 => ?_
  exact Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ r0))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem mdp_wp_abi_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : mdpSymAddr pl sym = addr)
    (hChk : mdpCheckCalleeGpr sym ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (mdpRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs [r0, r1]) -∗
        mdpWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := mdp_ext_calls_gpr sym ccId nA 2 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr2 hNone hExt hArgs hLen Entails.rfl fun r0 r1 => ?_
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (AtomSep.sepForall_elim _ r0) (AtomSep.sepForall_elim _ r1)))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem mdp_wp_abi_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : mdpSymAddr pl sym = addr)
    (hChk : mdpCheckCalleeSret sym ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (mdpRegsOfSret sretPtr xs) ∗
      (abi.post (mdpRegsOfSret sretPtr xs) default -∗ mdpWpOps pl ctx m pops sops ab rest env k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := mdp_ext_calls_sret sym ccId nA hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_sret hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem mdp_wp_ind_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : mdpCheckIndGpr ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (mdpRegsOfGprs xs) ∗
      (abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs []) -∗
        mdpWpOps pl ctx m pops sops ab rest env k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := mdp_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 0 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (mdpEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs []) -∗ mdpWpOps pl ctx m pops sops ab rest env k)
    (by
      rw [hArgs]
      change (abi.pre (mdpRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 0 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 0 _ _).post _ rets ∗ _) ⊢ mdpWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]
      cases rets with
      | nil =>
        simp only [matchGprList, List.reverse_nil, List.nil_append]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
      | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem mdp_wp_ind_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : mdpCheckIndGpr ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (mdpRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs [r0]) -∗
        mdpWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := mdp_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (mdpEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := ∀ₛ r0 : BitVec 64, abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs [r0]) -∗
      mdpWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)
    (by
      rw [hArgs]
      change (abi.pre (mdpRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 1 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 1 _ _).post _ rets ∗ _) ⊢ mdpWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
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

theorem mdp_wp_ind_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : mdpCheckIndGpr ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfGprs (aapcs64GprVals nA rb)) (mdpRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (mdpRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs [r0, r1]) -∗
        mdpWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := mdp_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 2 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (mdpEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := ∀ₛ r0 r1 : BitVec 64, abi.post (mdpRegsOfGprs xs) (mdpRegsOfGprs [r0, r1]) -∗
      mdpWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)
    (by
      rw [hArgs]
      change (abi.pre (mdpRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 2 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 2 _ _).post _ rets ∗ _) ⊢ mdpWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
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

theorem mdp_wp_ind_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ mdpMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : mdpCheckIndSret ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (mdpRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (mdpRegsOfSret sretPtr xs) ∗
      (abi.post (mdpRegsOfSret sretPtr xs) default -∗ mdpWpOps pl ctx m pops sops ab rest env k)) ⊢
    mdpWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := mdp_ext_ind_sret (m := m) (pops := pops) (sops := sops) targetPc ccId nA hStack hOk hChk hPreEq hPostEq
  have hLen1 : (xs ++ [sretPtr]).length = nA + 1 := by simp [hLen]
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (mdpEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := abi.post (mdpRegsOfSret sretPtr xs) default -∗ mdpWpOps pl ctx m pops sops ab rest env k)
    (by
      rw [hArgs]
      change (abi.pre (mdpRegsOfSret sretPtr xs) ∗ _) ⊢ (mkV4SretSpec ccId nA _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [matchGprList_map_w64 hLen1]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]
      exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4SretSpec ccId nA _ _).post _ rets ∗ _) ⊢ mdpWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [matchGprList_map_w64 hLen1]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]
      cases rets with
      | nil =>
        simp only [matchGprList, List.reverse_nil, List.nil_append]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
      | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem mdp_envs_rhs {Δp Δs : AtomSep.IPM.Env SepProp} {P Q : SepProp}
    (hPQ : P ⊢ Q) (hP : AtomSep.IPM.EnvsEntails Δp Δs P) :
    AtomSep.IPM.EnvsEntails Δp Δs Q :=
  Entails.trans hP hPQ

/-! ## 2. Bundled External Context `MdpEnv` & Shared Alloc/Mem Helpers -/

@[expose] def mdpAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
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

theorem mdp_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (mdpAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [mdpAllocSpec]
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

theorem mdp_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

/-- Bundled external proof context for `message_decrypt_prekey<Coins>` V5 stage proofs. -/
structure MdpEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortP : SepProp) where
  hpl    : CliHrmPlacement pl
  hctx   : ctx ⊢ CliHrmLoadedCtx pl
  hm     : ctx ⊢ m.Ctx
  hproto : CliExtProtocol onExit pl ctx m F K pops abortP
  hs     : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP
  hmlkem : pops.allowMlKem
  htry   : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
      mT sT sNm sDv rNm rDv tp pA sA,
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortP sretP stateP senderP receiverP
        smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA)

theorem MdpEnv.deallocOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP) (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  mdp_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hs.runtimeCtx E.hm

theorem MdpEnv.allocOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP) (req align pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (mdpAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) :=
  mdp_alloc_ok m req align pa sa E.hpl E.hs.runtimeCtx E.hm

theorem MdpEnv.noAllocShimOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hs.runtimeCtx

theorem MdpEnv.memcpyOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  hrm_memcpy_uninit_ok dq bs E.hpl E.hctx

theorem MdpEnv.dropGlueSSOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP) (ptr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    AbiCallOk onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
      ctx (dropGlueSessionStructureSpec m.Heap m.Block ptr sd pa sa m.freeStackNeed) :=
  handshake_drop_glue_session_structure_hrm_ok m ptr sd pa sa E.hpl E.hctx E.hs.runtimeCtx E.hm

/-! ## 3. `MdpArgs`, Word/Bitwise, & IPM Helpers -/

structure MdpArgs where
  (pollSretPtr futPtr cxPtr ctPtr remoteAddrPtr localAddrPtr : BitVec 64)
  (sessionStorePtr identityStorePtr preKeyStorePtr signedPreKeyStorePtr : BitVec 64)
  (kyberPreKeyStorePtr csprngPtr wakerVt : BitVec 64)

@[expose] def MdpArgsValid (a : MdpArgs) : Prop :=
  a.pollSretPtr ≠ 0#64 ∧ a.pollSretPtr.toNat % 8 = 0 ∧ a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
  a.futPtr ≠ 0#64 ∧ a.futPtr.toNat % 16 = 0 ∧ a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
  a.cxPtr ≠ 0#64 ∧ a.cxPtr.toNat % 8 = 0 ∧ a.cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
  a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧ a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
  a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧ a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
  a.sessionStorePtr ≠ 0#64 ∧ a.sessionStorePtr.toNat % 8 = 0 ∧ a.identityStorePtr ≠ 0#64 ∧ a.identityStorePtr.toNat % 8 = 0 ∧
  a.preKeyStorePtr ≠ 0#64 ∧ a.preKeyStorePtr.toNat % 8 = 0 ∧ a.signedPreKeyStorePtr ≠ 0#64 ∧ a.signedPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr ≠ 0#64 ∧ a.kyberPreKeyStorePtr.toNat % 8 = 0 ∧ a.csprngPtr ≠ 0#64

@[expose] def MdpWakerCtx (a : MdpArgs) : SepProp :=
  ptsToU64 a.cxPtr .full a.wakerVt ∗ ptsToU64 (a.cxPtr + 8#64) .full a.wakerVt ∗ ptsToU64 (a.cxPtr + 16#64) .full 0#64

theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ab0_bound {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    {off len : Nat} (hle : off + len ≤ 3200) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rcases hab with ⟨_, _, _, hb, _⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem ab0_ne_zero {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    {off : Nat} (hpos : 0 < off) (hle : off ≤ 3200) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  rcases hab with ⟨_, _, _, hb, _⟩
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)] at this
  simp at this; omega

theorem ab0_mod8 {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    {off : Nat} (h8 : off % 8 = 0) (hle : off ≤ 3200) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rcases hab with ⟨_, _, h16, hb, _⟩
  have hsum : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]
  rw [hsum]; omega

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

theorem u_split_ab (base : BitVec 64) (a m n c : Nat) (hc : a + m = c := by rfl) :
    ptsToUninit (base + BitVec.ofNat 64 a) (m + n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n :=
  u_split rfl (by subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add])

theorem u_merge_ab (base : BitVec 64) (a m n c : Nat) (hc : a + m = c := by rfl) :
    (ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) (m + n) :=
  u_merge rfl (by subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add])

theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) :
    leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have htake : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have htlen : (bs.take 4).length = 4 := by simp [hlen]
  have hdlen : (bs.drop 4).length = n := by simp [hlen]
  conv_lhs => rw [htake]
  rw [ptsTo_append (by rw [htlen, hdlen]; exact hbnd), htlen]
  have hle : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    have := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
    simpa [List.drop_zero] using this
  unfold ptsToU32; rw [hle]

theorem ptsToU32_pair_u64 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) := by
  have hbytes : leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
    unfold leBytes32 leBytes64
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve,
            by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
  have h1 : (leBytes32 (w.truncate 32)).length = 4 := rfl
  have h2 : (leBytes32 ((w >>> 32).truncate 32)).length = 4 := rfl
  rw [ptsToU64, ← hbytes, ptsTo_append (addr := p) (by rw [h1, h2]; decide)]; rfl

theorem split_tail40_for_exit (p : BitVec 64) {tail40 : List (BitVec 8)} (hlen : tail40.length = 40) :
    ptsTo p .full tail40 = (ptsToU32 p .full (word32OfBytesLE tail40 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU32 (p + 36#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) hlen, split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [hlen]),
      split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [hlen]),
      split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_tail40_words5 (p : BitVec 64) {tail40 : List (BitVec 8)} (hlen : tail40.length = 40) :
    ptsTo p .full tail40 = (ptsToU64 p .full (word64OfBytesLE tail40 0) ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) hlen, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hlen]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [hlen]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 tail40)))) = [] := by simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem zext32_or_shift32_lo (a b : BitVec 32) :
    ((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)).truncate 32 = a := by
  bv_solve

theorem zext32_or_shift32_hi (a b : BitVec 32) :
    (((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)) >>> 32).truncate 32 = b := by
  bv_solve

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

theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_reclaim (addr := p) (bs := leBytes64 w)

theorem forget_ptsTo_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n := by rfl) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  ptsTo_reclaim_len n h

theorem neg1_add1_ne_zero_iff {w : BitVec 64} (hne : w ≠ vecNoneNicheWord) : w + 1#64 ≠ 0#64 :=
  fun heq => hne (by dsimp only [vecNoneNicheWord]; bv_omega)

theorem neg2_add2_ne_zero_iff {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 :=
  fun heq => hne (by dsimp only [resultOkNeg2Word]; bv_omega)

theorem neg3_add3_ne_zero_iff {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 :=
  fun heq => hne (by bv_omega)

theorem mul24_bv_eq (c : Nat) (_h : c < 2 ^ 60) :
    ((BitVec.ofNat 64 c + (BitVec.ofNat 64 c <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * c) := by
  have h1 : BitVec.ofNat 64 (24 * c) = 24#64 * BitVec.ofNat 64 c := by rw [BitVec.ofNat_mul]
  rw [h1]; bv_omega

theorem mdp_reclaim_ptsTo_post {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} {Q : SepProp}
    [AtomSep.IPM.ElimBupd Q] (hlen : bs.length = n) :
    (ptsTo p .full bs ∗ (ptsToUninit p n -∗ Q)) ⊢ Q := by
  ipm enter as [hp, hw]
  ipm update hu consuming [hp] by ptsTo_reclaim_len n hlen
  ipm goal apply hyp hw
  ipm goal exact hu

theorem reclaim_vec_backing {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  ipm enter as [hbs, hun]
  ipm update hu1 consuming [hbs] by ptsTo_reclaim (addr := buf) (bs := bs)
  ipm have hall consuming [hu1, hun] by ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)
  rw [Nat.add_sub_of_le hle]; ipm update intro; ipm goal exact hall

/-! ## 4. IPM `ElimBupd` Instances, Macros, & Shared Cleanup/Return Epilogues (`b565..b575`) -/

section MdpEpilogues

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

instance instMdpElimBupdWpOpsCall
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (mdpWpOps pl ctx m pops sops ab (.call sym cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCall MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

instance instMdpElimBupdWpOpsCallInd
    {ab : AllocaId → BitVec 64} {target : VarId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (mdpWpOps pl ctx m pops sops ab (.callInd target cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCallInd MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) target cc argVars rest env k

instance instMdpElimUninitWpOpsCall
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (mdpWpOps pl ctx m pops sops ab (.call sym cc argVars :: rest) env k) :=
  instElimUninitArm64WpOpsProgCall MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

instance instMdpElimBupdWpOpsLoad
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (mdpWpOps pl ctx m pops sops ab (.load w addrVar :: rest) env k) :=
  instElimBupdArm64ProgWpOpsLoad MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

instance instMdpElimUninitWpOpsLoad
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (mdpWpOps pl ctx m pops sops ab (.load w addrVar :: rest) env k) :=
  instElimUninitArm64ProgWpOpsLoad MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

instance instMdpElimBupdWpBlock
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val}
    [hPost : ∀ rv, AtomSep.IPM.ElimBupd (retPost rv)]
    [hAbs : BlockAbsorbsBupd cliHsMsgDecryptPrekey_l1 blkId true] :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost blkId args) :=
  instElimBupdArm64WpBlockTermProgPost MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) blkId args

private theorem mdp_wpOps_elimBupd_pure_load {ab : AllocaId → BitVec 64} {env : List Val}
    {k : List Val → SepProp} :
    ∀ (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op),
      AtomSep.IPM.ElimBupd
        (mdpWpOps pl ctx m pops sops ab ((pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) env k) := by
  intro pures
  induction pures generalizing env with
  | nil => intro w av rest; exact instMdpElimBupdWpOpsLoad
  | cons p ps ih =>
    intro w av rest
    rw [List.map_cons, List.cons_append]
    dsimp only [mdpWpOps, wpOps, wpOp]
    cases h1 : p.1 with
    | bin bop w1 =>
      by_cases hd : bop.isDiv = true
      · simp only [hd, ↓reduceIte]
        have hL : ∀ ev, (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak .erased ev = emp := fun _ => rfl
        rw [hL]
        change AtomSep.IPM.ElimBupd (emp ∗ _)
        rw [emp_sepConj]
        exact ih w av rest
      · simp only [hd]
        exact ih w av rest
    | _ => exact ih w av rest

theorem mdp_wpBlock_elimBupd_of_pures_load {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : V4Block} (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op)
    (hBlk : cliHsMsgDecryptPrekey_l1.blocks[bid]? = some blk)
    (hOps : blk.ops = (pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost bid args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : mdpWpBlock pl ctx m pops sops ab retPost tailPost bid args =
      wpBlockStep A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o)
        (mdpWpBlock pl ctx m pops sops ab retPost tailPost) bid args :=
    wpBlockTerm_eq_step A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) bid args
  change (|==> mdpWpBlock pl ctx m pops sops ab retPost tailPost bid args) ⊢ _
  rw [hEq]
  dsimp only [wpBlockStep]
  rw [hBlk]; dsimp only
  rw [hOps]
  have hLeak : A.emitLeak .erased (.blockEntry bid) = emp := rfl
  rw [hLeak]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _
  rw [emp_sepConj]
  exact (mdp_wpOps_elimBupd_pure_load pures w av rest).elim_bupd

local instance instMdpElimBupdBlk567 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 567 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 232#64, []), (.bin .add .w64, [5, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk570 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 570 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 18446744073709551608#64, []), (.bin .add .w64, [1, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk572 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 572 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 224#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk574 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 574 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 352#64, []), (.bin .add .w64, [3, 0])] .w128 0 _ (by rfl) (by rfl)

set_option hygiene false in
macro "mdp_step_ops" : tactic =>
  `(tactic| v5_ipm_do ((try (refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.pers_elim _)) ?_)); (repeat (first | prog_pure | prog_load | prog_load_uninit | prog_store | prog_isa_raw)); (try (dsimp only [wpOps]; prog_term))))

set_option hygiene false in
macro "mdp_exec" sym:num "," ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| mdp_wp_abi_0)
    | 1 => `(term| mdp_wp_abi_1)
    | 2 => `(term| mdp_wp_abi_2)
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
    refine mdp_envs_rhs
      ($lem (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, mdpMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok)
        (by
          dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]))

set_option hygiene false in
macro "mdp_sret" sym:num "," ccId:num "," nA:num "," hok:term "," spec:ident ","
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
    refine mdp_envs_rhs
      (mdp_wp_abi_sret (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, mdpMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok)
        (by
          dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]))

set_option hygiene false in
macro "mdp_ind" ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| mdp_wp_ind_0)
    | 1 => `(term| mdp_wp_ind_1)
    | 2 => `(term| mdp_wp_ind_2)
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
    refine mdp_envs_rhs
      ($lem (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]))

set_option hygiene false in
macro "mdp_ind_sret" ccId:num "," nA:num "," hok:term "," spec:ident ","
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
    refine mdp_envs_rhs
      (mdp_wp_ind_sret (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, mdpMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, mdpRegsOfSret, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]))

/-- Shared `b575` (`+0x35dc`) epilogue: stores future state byte `st` at `futPtr + 0x2c0` and returns. -/
theorem mdp_blk575_ret (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (st : BitVec 64) (futPtr : BitVec 64) :
    (ptsToUninit (futPtr + 0x2c0#64) 1 ∗
      (ptsToU8 (futPtr + 0x2c0#64) .full (st.truncate 8) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 575 [.int .w64 st, .int .w64 futPtr] := by
  ipm enter as [hst, hret]
  v5_ipm_do prog_steps_block
  ipm goal apply hyp hret
  ipm exit
  dsimp only [Val.encodeLE, Val.asInt, ptsToU8]
  sep_cancel

/-- Shared `b574` (`+0x35bc`) exit: writes `w0` + 40-byte `tail40` into `pollSretPtr`,
sets state byte `1#8` at `futPtr + 0x2c0`, and returns. -/
theorem mdp_blk574_exit (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (futPtr pollSretPtr w0 w22 : BitVec 64) {tail40 : List (BitVec 8)}
    (hlen : tail40.length = 40) (hw22 : w22.truncate 32 = word32OfBytesLE tail40 0) :
    (ptsToUninit pollSretPtr 48 ∗
      ptsToUninit (futPtr + 0x2c0#64) 1 ∗
      ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗
      ((ptsToU64 pollSretPtr .full w0 ∗
        ptsTo (pollSretPtr + 8#64) .full tail40 ∗
        ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
        ptsTo (ab 0 + 896#64) .full (tail40.drop 4)) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 574
      [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 (ab 0 + 544#64), .int .w64 w22, .int .w64 w0] := by
  ipm enter as [hsret, hst, htail, hret]
  have hsplit : ptsTo (ab 0 + 896#64) .full (tail40.drop 4) =
      (ptsToU128 (ab 0 + 896#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
       ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
       ptsToU32 (ab 0 + 928#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
    rw [split_ptsTo_word128 (ab 0 + 896#64) (n := 20) (by simp [hlen]),
        split_ptsTo_word128 ((ab 0 + 896#64) + 16#64) (n := 4) (by simp [hlen]),
        split_ptsTo_word32 (((ab 0 + 896#64) + 16#64) + 16#64) (n := 0) (by simp [hlen])]
    have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [hlen]
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [ht0, ht1, ht2] consuming [htail] by Entails.of_eq hsplit
  ipm have [hs0, hsr1] consuming [hsret] by u_split (k := 48) (m := 8) (n := 40) rfl rfl
  ipm have [hs1, hsr2] consuming [hsr1] by u_split (k := 40) (m := 4) (n := 36) rfl rfl
  ipm have [hs2, hsr3] consuming [hsr2] by u_split (k := 36) (m := 16) (n := 20) rfl rfl
  ipm have [hs3, hs4] consuming [hsr3] by u_split (k := 20) (m := 16) (n := 4) rfl rfl
  ipm have hs2 consuming [hs2] by Entails.of_eq (by rw [ab_add pollSretPtr (a := 8) (b := 4) (c := 12) rfl] : ptsToUninit (pollSretPtr + 8#64 + 4#64) 16 = ptsToUninit (pollSretPtr + 12#64) 16)
  ipm have hs3 consuming [hs3] by Entails.of_eq (by rw [ab_add pollSretPtr (a := 8) (b := 4) (c := 12) rfl, ab_add pollSretPtr (a := 12) (b := 16) (c := 28) rfl] : ptsToUninit ((pollSretPtr + 8#64 + 4#64) + 16#64) 16 = ptsToUninit (pollSretPtr + 28#64) 16)
  ipm have hs4 consuming [hs4] by Entails.of_eq (by rw [ab_add pollSretPtr (a := 8) (b := 4) (c := 12) rfl, ab_add pollSretPtr (a := 12) (b := 16) (c := 28) rfl, ab_add pollSretPtr (a := 28) (b := 16) (c := 44) rfl] : ptsToUninit (((pollSretPtr + 8#64 + 4#64) + 16#64) + 16#64) 4 = ptsToUninit (pollSretPtr + 44#64) 4)
  ipm have ht0' consuming [ht0] by Entails.of_eq (by rw [ab_add (ab 0) (a := 544) (b := 352) (c := 896) rfl] : ptsToU128 (ab 0 + 896#64) .full _ = ptsToU128 (ab 0 + 544#64 + 352#64) .full _)
  ipm have ht1' consuming [ht1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 544) (b := 352) (c := 896) rfl, ab_add (ab 0) (a := 896) (b := 16) (c := 912) rfl] : ptsToU128 (ab 0 + 912#64) .full _ = ptsToU128 (ab 0 + 544#64 + 352#64 + 16#64) .full _)
  v5_ipm_do prog_steps_block
  ipm goal apply by mdp_blk575_ret ab retPost tailPost
  ipm goal split left [hst]
  · ipm goal exact hst
  ipm intro hst1
  ipm goal apply hyp hret
  ipm exit
  dsimp only [Val.encodeLE, ptsToU64, ptsToU32, ptsToU128]
  rw [split_tail40_for_exit (pollSretPtr + 8#64) hlen, hw22, hsplit,
      ab_add (ab 0) (a := 544) (b := 352) (c := 896) rfl,
      ab_add (ab 0) (a := 896) (b := 16) (c := 912) rfl]
  dsimp only [ptsToU32, ptsToU128]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

/-- Shared `b570..b571..b569` (`+0x357c..+0x359c`) inner drop loop over a slice of `RustVecU8Own`. -/
theorem mdp_blk570_drop_vec_slice [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (futPtr pollSretPtr x27 buf0 w22 w23 : BitVec 64) (pa sa : Nat) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (p : BitVec 64),
      rest.length + 1 < 2 ^ 60 →
      (RustVecU8SliceOwn m.Block p .full (v :: rest) ∗ m.Heap pa sa ∗
        ((ptsToUninit p (24 * (rest.length + 1)) ∗ m.Heap pa sa) -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 572
            [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 x27,
             .int .w64 buf0, .int .w64 w22, .int .w64 w23])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 570
        [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 x27,
         .int .w64 (BitVec.ofNat 64 (rest.length + 1)), .int .w64 buf0, .int .w64 w22, .int .w64 w23,
         .int .w64 (p + 8#64)] := by
  intro rest
  induction rest with
  | nil =>
    intro v p _
    ipm enter as [hsl, hheap, hcont]
    dsimp only [RustVecU8SliceOwn] at *
    ipm have [hv1, _hemp] from hyp hsl
    dsimp only [RustVecU8Own] at *
    ipm have ⟨pure eCap, pure eBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hv1
    rcases hp with ⟨_, hle, hc63, hbnz, _⟩
    ipm have hback consuming [hback] by Entails.of_eq vecBack_of_full
    have hsub8 : (p + 8#64) + 18446744073709551608#64 = p := by bv_omega
    ipm have hcap' consuming [hcap] by Entails.of_eq (by rw [hsub8] : ptsToU64 p .full _ = ptsToU64 ((p + 8#64) + 18446744073709551608#64) .full _)
    v5_ipm_do prog_steps_block
    by_cases hc0 : eCap = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte]
      ipm ctx clear [hback]
      v5_ipm_do prog_steps_block
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : BitVec.ofNat 64 eCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
      rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hvbs, hvrest, hvblk] from hyp hback
      v5_ipm_do prog_enter
      mdp_step_ops
      ipm update hvun consuming [hvbs, hvrest] by reclaim_vec_backing hle
      mdp_exec 1, 5, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hvun, hvblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbnz⟩
        ipm frame
      ipm intro hheap'
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply hyp hcont; ipm frame
  | cons v2 rest2 ih =>
    intro v p hlt
    ipm enter as [hsl, hheap, hcont]
    ipm have [hv1, hrest] consuming [hsl] by
      Entails.of_eq (rfl : RustVecU8SliceOwn m.Block p .full (v :: v2 :: rest2) =
        (RustVecU8Own m.Block p .full v ∗ RustVecU8SliceOwn m.Block (p + 24#64) .full (v2 :: rest2)))
    dsimp only [RustVecU8Own]
    ipm have ⟨pure eCap, pure eBuf, pure hp, hcap, hbuf, hlen, hback⟩ from hyp hv1
    rcases hp with ⟨_, hle, hc63, hbnz, _⟩
    ipm have hback consuming [hback] by Entails.of_eq vecBack_of_full
    have hsub8 : (p + 8#64) + 18446744073709551608#64 = p := by bv_omega
    ipm have hcap' consuming [hcap] by Entails.of_eq (by rw [hsub8] : ptsToU64 p .full _ = ptsToU64 ((p + 8#64) + 18446744073709551608#64) .full _)
    have hcnt : BitVec.ofNat 64 ((v2 :: rest2).length + 1) - 1#64 = BitVec.ofNat 64 (rest2.length + 1) :=
      ofNat64_sub_one (n := rest2.length + 2) (by omega) (by simp at hlt; omega)
    have hcntNz : BitVec.ofNat 64 (rest2.length + 1) ≠ 0#64 :=
      ofNat64_ne_zero (by omega) (by simp at hlt; omega)
    have hp24 : p + 32#64 = (p + 24#64) + 8#64 := by bv_omega
    v5_ipm_do prog_steps_block
    by_cases hc0 : eCap = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte]
      ipm ctx clear [hback]
      v5_ipm_do prog_steps_block
      rw [hcnt, beq_eq_false_iff_ne.mpr hcntNz, hp24]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply by ih v2 (p + 24#64) (by simp at hlt ⊢; omega)
      ipm goal split left [hrest]; · ipm goal exact hrest
      ipm goal split left [hheap]; · ipm goal exact hheap
      ipm intro hdone
      ipm have [hurest, hheap'] from hyp hdone
      ipm have huall consuming [hu24, hurest] by
        u_merge (m := 24) (n := 24 * (rest2.length + 1)) (k := 24 * (rest2.length + 1 + 1)) (by omega) rfl
      ipm goal apply hyp hcont; ipm frame
    · have hne0 : BitVec.ofNat 64 eCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
      rw [beq_eq_false_iff_ne.mpr hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hc0]
      ipm have [hvbs, hvrest, hvblk] from hyp hback
      v5_ipm_do prog_enter
      mdp_step_ops
      ipm update hvun consuming [hvbs, hvrest] by reclaim_vec_backing hle
      mdp_exec 1, 5, 3, 0, (E.deallocOk eBuf eCap pa sa), freeBlockNoRefundSpec, [hvun, hvblk, hheap] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbnz⟩
        ipm frame
      ipm intro hheap'
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      v5_ipm_do prog_steps_block
      rw [hcnt, beq_eq_false_iff_ne.mpr hcntNz, hp24]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update hu0 consuming [hcap'] by u_reclaim8 _ _
      ipm update hu1 consuming [hbuf] by u_reclaim8 _ _
      ipm update hu2 consuming [hlen] by u_reclaim8 _ _
      ipm have hu0 consuming [hu0] by Entails.of_eq (by rw [hsub8] : ptsToUninit ((p + 8#64) + 18446744073709551608#64) 8 = ptsToUninit p 8)
      ipm have hu12 consuming [hu0, hu1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
      ipm have hu24 consuming [hu12, hu2] by u_merge (m := 16) (n := 8) (k := 24) rfl rfl
      ipm goal apply by ih v2 (p + 24#64) (by simp at hlt ⊢; omega)
      ipm goal split left [hrest]; · ipm goal exact hrest
      ipm goal split left [hheap']; · ipm goal exact hheap'
      ipm intro hdone
      ipm have [hurest, hheap2] from hyp hdone
      ipm have huall consuming [hu24, hurest] by
        u_merge (m := 24) (n := 24 * (rest2.length + 1)) (k := 24 * (rest2.length + 1 + 1)) (by omega) rfl
      ipm goal apply hyp hcont; ipm frame

/-- Shared `b565..b574..b575` (`+0x3558..+0x35fc`) epilogue: drops `SessionRecordRawOwn` at
`futPtr + 0xe0`, writes `w0` + `tail40` into `pollSretPtr`, marks future `Ready`, and returns. -/
theorem mdp_blk565_drop_record_and_exit [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (futPtr pollSretPtr w0 w22 : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat)
    {tail40 : List (BitVec 8)}
    (hlen : tail40.length = 40) (hw22 : w22.truncate 32 = word32OfBytesLE tail40 0) :
    (SessionRecordRawOwn m.Block (futPtr + 0xe0#64) .full prev curr ∗
      ptsToUninit pollSretPtr 48 ∗
      ptsToUninit (futPtr + 0x2c0#64) 1 ∗
      ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗
      m.Heap pa sa ∗
      ((ptsToUninit (futPtr + 0xe0#64) 368 ∗
        ptsToU64 pollSretPtr .full w0 ∗
        ptsTo (pollSretPtr + 8#64) .full tail40 ∗
        ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
        ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗
        m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 565
      [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 (ab 0 + 544#64), .int .w64 w22, .int .w64 w0] := by
  ipm enter as [hrec, hsret, hst, htail, hheap, hret]
  dsimp only [SessionRecordRawOwn] at *
  ipm have ⟨pure _hrecBnd, hprev, hcurr⟩ from hyp hrec
  have hf248 : (futPtr + 0xe0#64) + 24#64 = futPtr + 248#64 := by bv_omega
  have h567 :
      (ptsToUninit (futPtr + 248#64) 344 ∗
       RustVecVecU8Own m.Block (futPtr + 0xe0#64) .full prev ∗
       ptsToUninit pollSretPtr 48 ∗ ptsToUninit (futPtr + 0x2c0#64) 1 ∗
       ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗ m.Heap pa sa ∗
       ((ptsToUninit (futPtr + 0xe0#64) 368 ∗ ptsToU64 pollSretPtr .full w0 ∗
         ptsTo (pollSretPtr + 8#64) .full tail40 ∗ ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
         ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗ m.Heap pa sa) -∗ retPost [])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 567
        [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 (ab 0 + 544#64), .int .w64 w22, .int .w64 w0] := by
    ipm enter as [huc, hpr, hsr, hst', htl, hh, hr]
    dsimp only [RustVecVecU8Own] at *
    ipm have ⟨pure cap, pure bufPtr, pure hp, hcap, hbuf, hlenw, hback⟩ from hyp hpr
    rcases hp with ⟨_, hle, hc63, hc24, hne, _, _⟩
    have h232 : (futPtr + 0xe0#64) + 8#64 = futPtr + 232#64 := by bv_omega
    have h240 : (futPtr + 0xe0#64) + 16#64 = (futPtr + 232#64) + 8#64 := by bv_omega
    ipm have hbuf consuming [hbuf] by Entails.of_eq (by rw [h232] : ptsToU64 ((futPtr + 0xe0#64) + 8#64) .full bufPtr = ptsToU64 (futPtr + 232#64) .full bufPtr)
    ipm have hlenw consuming [hlenw] by Entails.of_eq (by rw [h240] : ptsToU64 ((futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 prev.length) = ptsToU64 ((futPtr + 232#64) + 8#64) .full (BitVec.ofNat 64 prev.length))
    have h572 :
        ((if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap)) ∗
         ptsToU64 (futPtr + 224#64) .full (BitVec.ofNat 64 cap) ∗
         ptsToU64 (futPtr + 232#64) .full bufPtr ∗
         ptsToU64 ((futPtr + 232#64) + 8#64) .full (BitVec.ofNat 64 prev.length) ∗
         ptsToUninit (futPtr + 248#64) 344 ∗
         ptsToUninit pollSretPtr 48 ∗ ptsToUninit (futPtr + 0x2c0#64) 1 ∗
         ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗ m.Heap pa sa ∗
         ((ptsToUninit (futPtr + 0xe0#64) 368 ∗ ptsToU64 pollSretPtr .full w0 ∗
           ptsTo (pollSretPtr + 8#64) .full tail40 ∗ ptsToU8 (futPtr + 0x2c0#64) .full 1#8 ∗
           ptsTo (ab 0 + 896#64) .full (tail40.drop 4) ∗ m.Heap pa sa) -∗ retPost [])) ⊢
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 572
          [.int .w64 futPtr, .int .w64 pollSretPtr, .int .w64 (ab 0 + 544#64),
           .int .w64 bufPtr, .int .w64 w22, .int .w64 w0] := by
      ipm enter as [hout, hc, hb, hl, huc', hsr', hst2, htl', hh', hr']
      v5_ipm_do prog_steps_block
      by_cases hcap0 : cap = 0
      · subst hcap0
        simp only [beq_self_eq_true, ↓reduceIte]
        ipm ctx clear [hout]
        ipm update hu0 consuming [hc] by u_reclaim8 _ _
        ipm update hu1 consuming [hb] by u_reclaim8 _ _
        ipm update hu2 consuming [hl] by u_reclaim8 _ _
        ipm have hu01 consuming [hu0, hu1] by u_merge (p := futPtr + 224#64) (q := futPtr + 232#64) (m := 8) (n := 8) (k := 16) rfl (by bv_omega)
        ipm have hu24 consuming [hu01, hu2] by u_merge (p := futPtr + 224#64) (q := (futPtr + 232#64) + 8#64) (m := 16) (n := 8) (k := 24) rfl (by bv_omega)
        ipm have hu368 consuming [hu24, huc'] by u_merge (p := futPtr + 224#64) (q := futPtr + 248#64) (m := 24) (n := 344) (k := 368) rfl (by bv_omega)
        ipm goal apply by mdp_blk574_exit ab retPost tailPost futPtr pollSretPtr w0 w22 hlen hw22
        ipm goal split left [hsr']; · ipm goal exact hsr'
        ipm goal split left [hst2]; · ipm goal exact hst2
        ipm goal split left [htl']; · ipm goal exact htl'
        ipm intro hres; ipm have [hw0, ht40, hst1, htl2] from hyp hres
        ipm goal apply hyp hr'; ipm frame
      · have hcapNz : BitVec.ofNat 64 cap ≠ 0#64 := ofNat64_ne_zero hcap0 (by omega)
        rw [beq_eq_false_iff_ne.mpr hcapNz]; simp only [Bool.false_eq_true, ↓reduceIte, hcap0]
        ipm have [hub, hblk] from hyp hout
        v5_ipm_do prog_enter
        mdp_step_ops
        mdp_exec 1, 5, 3, 0, (E.deallocOk bufPtr (24 * cap) pa sa), freeBlockNoRefundSpec, [hub, hblk, hh'] by
          ipm goal split left []; · ipm goal pure; exact ⟨by simp, hne⟩
          ipm frame
        ipm intro hh2
        v5_ipm_do (dsimp only [wpOps]; prog_term)
        ipm update hu0 consuming [hc] by u_reclaim8 _ _
        ipm update hu1 consuming [hb] by u_reclaim8 _ _
        ipm update hu2 consuming [hl] by u_reclaim8 _ _
        ipm have hu01 consuming [hu0, hu1] by u_merge (p := futPtr + 224#64) (q := futPtr + 232#64) (m := 8) (n := 8) (k := 16) rfl (by bv_omega)
        ipm have hu24 consuming [hu01, hu2] by u_merge (p := futPtr + 224#64) (q := (futPtr + 232#64) + 8#64) (m := 16) (n := 8) (k := 24) rfl (by bv_omega)
        ipm have hu368 consuming [hu24, huc'] by u_merge (p := futPtr + 224#64) (q := futPtr + 248#64) (m := 24) (n := 344) (k := 368) rfl (by bv_omega)
        ipm goal apply by mdp_blk574_exit ab retPost tailPost futPtr pollSretPtr w0 w22 hlen hw22
        ipm goal split left [hsr']; · ipm goal exact hsr'
        ipm goal split left [hst2]; · ipm goal exact hst2
        ipm goal split left [htl']; · ipm goal exact htl'
        ipm intro hres; ipm have [hw0, ht40, hst1, htl2] from hyp hres
        ipm goal apply hyp hr'; ipm frame
    v5_ipm_do prog_steps_block
    cases prev with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
      ipm have hback' consuming [H3] by
        Entails.of_eq (by
          by_cases hc0 : cap = 0
          · simp [hc0]
          · simp [hc0, RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero] :
          (if cap = 0 then emp
           else RustVecU8SliceOwn m.Block bufPtr .full [] ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * 0)) (24 * (cap - 0)) ∗ m.Block bufPtr (24 * cap)) =
          (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap)))
      ipm goal apply by h572
      ipm frame
    | cons v rest =>
      have hlenNz : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 :=
        ofNat64_ne_zero (by omega) (by simp at hle hc63; omega)
      have hcapNz : cap ≠ 0 := by simp at hle; omega
      rw [show (v :: rest).length = rest.length + 1 from rfl, beq_eq_false_iff_ne.mpr hlenNz]
      simp only [Bool.false_eq_true, ↓reduceIte, hcapNz]
      ipm have [hsl, htailu, hblk] from hyp H3
      v5_ipm_do prog_steps_block
      ipm goal apply by mdp_blk570_drop_vec_slice E ab retPost tailPost futPtr pollSretPtr (ab 0 + 544#64) bufPtr w22 w0 pa sa rest v bufPtr (by simp at hle hc24; omega)
      ipm goal split left [hsl]; · ipm goal exact hsl
      ipm goal split left [hh]; · ipm goal exact hh
      ipm intro hloop
      ipm have [husl, hh2] from hyp hloop
      ipm have huall consuming [husl, htailu] by
        u_merge (m := 24 * (rest.length + 1)) (n := 24 * (cap - (rest.length + 1))) (k := 24 * cap) (by simp at hle; omega) rfl
      ipm have hout consuming [huall, hblk] by
        Entails.of_eq (by simp [hcapNz] :
          ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap) =
          if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap))
      ipm goal apply by h572
      ipm frame
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn] at *
    ipm have ⟨pure t336, pure hp, hw0c, ht336⟩ from hyp hcurr
    rcases hp with ⟨_, htlen⟩
    ipm have hw0c consuming [hw0c] by Entails.of_eq (by rw [hf248] : ptsToU64 ((futPtr + 0xe0#64) + 24#64) .full vecNoneNicheWord = ptsToU64 (futPtr + 248#64) .full vecNoneNicheWord)
    ipm have ht336 consuming [ht336] by Entails.of_eq (by rw [hf248] : ptsTo (((futPtr + 0xe0#64) + 24#64) + 8#64) .full t336 = ptsTo ((futPtr + 248#64) + 8#64) .full t336)
    v5_ipm_do prog_steps_block
    rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide]; simp only [↓reduceIte]
    ipm update hu0 consuming [hw0c] by u_reclaim8 _ _
    ipm update hu1 consuming [ht336] by ptsTo_reclaim_len 336 htlen
    ipm have huc consuming [hu0, hu1] by u_merge (m := 8) (n := 336) (k := 344) rfl rfl
    ipm goal apply by h567
    ipm frame
  | some sd =>
    dsimp only [OptSessionStructureOwn] at *
    have hpeek : SessionStructureOwn m.Block (futPtr + 248#64) .full sd ⊢
        ∃ₛ w0c : BitVec 64, ⌜w0c ≠ vecNoneNicheWord⌝ ∗ ptsToU64 (futPtr + 248#64) .full w0c ∗
          (ptsToU64 (futPtr + 248#64) .full w0c -∗ SessionStructureOwn m.Block (futPtr + 248#64) .full sd) := by
      unfold SessionStructureOwn
      refine pure_sepConj_elim_left fun hssBnd => ?_
      have hvec : RustVecU8Own m.Block (futPtr + 248#64) .full sd.localIdentityPublic ⊢
          ∃ₛ w0c : BitVec 64, ⌜w0c ≠ vecNoneNicheWord⌝ ∗ ptsToU64 (futPtr + 248#64) .full w0c ∗
            (ptsToU64 (futPtr + 248#64) .full w0c -∗ RustVecU8Own m.Block (futPtr + 248#64) .full sd.localIdentityPublic) := by
        unfold RustVecU8Own
        refine sepExists_elim fun cap0 => sepExists_elim fun buf0 => ?_
        simp only [↓reduceIte]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
        have hne : BitVec.ofNat 64 cap0 ≠ vecNoneNicheWord := by
          intro h; have := congrArg BitVec.toNat h
          rw [ofNat64_toNat (by omega)] at this
          dsimp only [vecNoneNicheWord] at this; simp at this; omega
        refine pure_sepConj_intro_left hne ?_
        refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
        refine Entails.trans ?_ (sepExists_intro _ cap0)
        refine Entails.trans ?_ (sepExists_intro _ buf0)
        rw [pure_eq_emp ⟨h1, h2, h3, h4, h5⟩, emp_sepConj]; sep_perm
      refine Entails.trans (sepConj_mono_left _ hvec) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_mono fun w0c => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
      refine pure_sepConj_elim_left fun hne => pure_sepConj_intro_left hne ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      exact pure_sepConj_intro_left hssBnd (Entails.trans (by sep_perm)
        (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 (futPtr + 248#64) .full w0c) _)))
    ipm have hcurr consuming [hcurr] by Entails.of_eq (by rw [hf248] : SessionStructureOwn m.Block ((futPtr + 0xe0#64) + 24#64) .full sd = SessionStructureOwn m.Block (futPtr + 248#64) .full sd)
    ipm have hcurr consuming [hcurr] by hpeek
    ipm have ⟨pure w0c, pure hne, hw0c, hbackc⟩ from hyp hcurr
    v5_ipm_do prog_steps_block
    rw [beq_eq_false_iff_ne.mpr (neg1_add1_ne_zero_iff hne)]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hss consuming [hw0c, hbackc] by sepImp_mp_swap _ _
    v5_ipm_do prog_enter
    mdp_step_ops
    mdp_exec 2, 9, 1, 1, (E.dropGlueSSOk (futPtr + 248#64) sd pa sa), dropGlueSessionStructureSpec, [hss, hheap] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro pure _r0
    ipm intro hpost
    ipm have [huc, hheap'] from hyp hpost
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm goal apply by h567
    ipm frame

end MdpEpilogues

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
