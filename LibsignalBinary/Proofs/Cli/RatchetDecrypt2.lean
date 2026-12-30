/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliV5RatchetDecryptDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli_ratchet::decrypt_signal` V5 Infrastructure & `SessionStructure` Clone (`Cli.RatchetDecrypt2`)

Universal ProofLib V5 infrastructure (`rdEnvCtx`, `rdWpBlock`, `rdWpOps`, `RdEnv`, direct/indirect
call dispatchers, IPM helpers) and `SessionStructure::clone` V5 proofs (`b14..b49`, `b273..b276`)
for `libsignal_cli_ratchet::decrypt_signal` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt2
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_intro sepImp_mp
  ptsTo_append ptsTo_nil ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.IPM (ptsToUninit_merge)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5RatchetDecryptDecomp (
  cliRatchetDecrypt_cc cliRatchetDecrypt_ccTable cliRatchetDecrypt_hints cliRatchetDecrypt_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustAllocSym rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoChainData ProtoChainOwn OptProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortizedChainCloneSpec)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  tryDecryptWithStateAtom
  vecU8ClonePhysCost vecU8CloneSlotsCost
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff reloc_protoChain ClonedVecParts
  max_malloc_req_lt_pow63 pack_clonedVecParts clonedVecParts_empty clonedVecParts_nonempty
  alloc_u8_pure memcpy_u8_pure memcpy_in_rd
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  RatchetSmallPoolFor RatchetSmallPool sepImp_mp_swap leBytes32_word32_exact ptsToU32_pair_u64
  Words96At ptsTo_eq_words96 Words104At ptsTo_eq_words104
  peek_rustVecU8_len unpack_rustVecU8_nonempty unpack_rustVecU8_full
  peek_vecProtoChain_len protoChain_peek_cap ppkIdTag ppkIdVal ppkIdField_pack
  stage1aPhys stage1aSlots stage1Phys stage1Slots
)

/-! ## 1. Universal ProofLib V5 Infrastructure (`rdEnvCtx`, `rdWpBlock`, `rdWpOps`) -/

@[expose] def rdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  12528 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack

@[expose] def rdSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match cliRatchetDecrypt_hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match cliRatchetDecrypt_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match cliRatchetDecrypt_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

abbrev RdHab (sp0 : BitVec 64) (ab : AllocaId → BitVec 64) : Prop :=
  sp0.toNat % 16 = 0 ∧ ab 0 + 3856#64 = sp0 ∧
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 3856 ≤ 2 ^ 64 ∧ 3856 ≤ sp0.toNat

@[expose] def rdEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Arm64EnvCtx where
  callConvs := cliRatchetDecrypt_ccTable
  symAddr := rdSymAddr pl
  calls := fun sym ccId spec =>
    ∃ desc ∈ cliRatchetDecrypt_hints.callees,
      desc.sym = sym ∧ desc.ccId = ccId ∧
      ∀ calleeCc sig,
        cliRatchetDecrypt_ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (rdMcs m pops sops) desc.flavor = some sig →
        pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)
  callsInd := fun targetPc ccId spec =>
    ∀ calleeCc sig,
      cliRatchetDecrypt_ccTable.lookup ccId = some calleeCc →
      callConvToCallSig? calleeCc (rdMcs m pops sops) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)

theorem rd_callees_sym_unique :
    cliRatchetDecrypt_hints.callees.all (fun d =>
      (match cliRatchetDecrypt_hints.callees.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.flavor == .sysv) &&
      (match d.target with | .sym _ true => false | _ => true)) = true := by
  decide +kernel

theorem rd_syms_resolve_ok :
    cliRatchetDecrypt_hints.syms.all (fun d =>
      (cliRatchetDecrypt_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (match cliRatchetDecrypt_hints.syms.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false)) = true := by
  decide +kernel

theorem rd_dataRefs_resolve_ok :
    cliRatchetDecrypt_hints.dataRefs.all (fun d =>
      (cliRatchetDecrypt_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (cliRatchetDecrypt_hints.syms.find? (fun s => s.sym == d.sym)).isNone &&
      (match cliRatchetDecrypt_hints.dataRefs.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d
       | none => false) &&
      (d.symAddend == 0)) = true := by
  decide +kernel

theorem rd_indCalls_ok :
    cliRatchetDecrypt_hints.indCalls.all (fun d =>
      (!d.isTail) && (d.flavor == .sysv) &&
      (match cliRatchetDecrypt_ccTable.lookup d.ccId with
       | some cc => (callConvToCallSig? cc 0 .sysv).isSome
       | none => false)) = true := by
  decide +kernel

theorem rdSymAddr_callee (pl : LinkPlacement) {desc : Arm64AtomCalleeDesc}
    (hd : desc ∈ cliRatchetDecrypt_hints.callees) :
    rdSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend ∧
    desc.flavor = .sysv ∧
    pl.isUndefWeakTarget desc.target = false := by
  have hall := List.all_eq_true.mp rd_callees_sym_unique desc hd
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hfind, hflav⟩, hstrong⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold rdSymAddr
    cases hf : cliRatchetDecrypt_hints.callees.find? (fun d' => d'.sym == desc.sym) with
    | none => rw [hf] at hfind; cases hfind
    | some d' =>
      rw [hf] at hfind
      have heq : d' = desc := LawfulBEq.eq_of_beq hfind
      subst heq; rfl
  · cases hfl : desc.flavor with
    | sysv => rfl
    | _ => rw [hfl] at hflav; exact absurd hflav (by decide)
  · cases ht : desc.target with
    | atom _ _ => rfl
    | sym s w =>
      rw [ht] at hstrong
      cases w with
      | false => rfl
      | true => cases hstrong

theorem rd_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) :
    Arm64ExtSound onExit ctx (rdEnvCtx pl ctx m pops sops) (fun _ => rdMcs m pops sops) .sysv := by
  intro sym ccId cc sig spec hExt hLk hSig
  rcases hExt with ⟨desc, hd, rfl, rfl, hFn⟩
  obtain ⟨hAddr, hFlav, _⟩ := rdSymAddr_callee pl hd
  dsimp only [rdEnvCtx] at hLk ⊢
  rw [hAddr]
  rw [← hFlav] at hSig
  exact (hFn cc sig hLk hSig).2

abbrev rdWpBlock {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) blkId args

abbrev rdWpOps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val) (k : List Val → SepProp) : SepProp :=
  wpOps (progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    ab (fun o _ => onExit o) ops env k

@[expose] def rdRegsOfGprs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64,
    x6 := xs.getD 6 0#64, x7 := xs.getD 7 0#64 }

@[expose] def rdRegsOfSret (sret : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { rdRegsOfGprs xs with x8 := sret }

@[expose] def rdCheckCalleeGpr (sym : SymId) (ccId nA nR : Nat) : Bool :=
  decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (match cliRatchetDecrypt_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliRatchetDecrypt_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def rdCheckCalleeSret (sym : SymId) (ccId nA : Nat) : Bool :=
  decide (nA ≤ 8) &&
  (match cliRatchetDecrypt_hints.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv)
   | none => false) &&
  (cliRatchetDecrypt_ccTable.lookup ccId == some (aapcs64Sret nA))

@[expose] def rdCheckIndGpr (ccId nA nR : Nat) : Bool :=
  decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (cliRatchetDecrypt_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def rdCheckIndSret (ccId nA : Nat) : Bool :=
  decide (nA ≤ 8) &&
  (cliRatchetDecrypt_ccTable.lookup ccId == some (aapcs64Sret nA))

theorem rd_ext_calls_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit (rdSymAddr pl sym) ctx abi)
    (hChk : rdCheckCalleeGpr sym ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfGprs (aapcs64GprVals nA rb)) (rdRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    MidProg.empty.fns sym = none ∧
    (rdEnvCtx pl ctx m pops sops).calls sym ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (rdRegsOfGprs xs))
        (fun xs rs => abi.post (rdRegsOfGprs xs) (rdRegsOfGprs rs))) := by
  unfold rdCheckCalleeGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨hA, hR⟩, hfind⟩, hcc⟩
  refine ⟨rfl, ?_⟩
  cases hf : cliRatchetDecrypt_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliRatchetDecrypt_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor with
      | sysv => rfl
      | _ => rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := rdSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = CallSig.c nA nR (rdMcs m pops sops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (rdMcs m pops sops) .sysv hA (by omega)))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem rd_ext_calls_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit (rdSymAddr pl sym) ctx abi)
    (hChk : rdCheckCalleeSret sym ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    MidProg.empty.fns sym = none ∧
    (rdEnvCtx pl ctx m pops sops).calls sym ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (rdRegsOfSret sret xs))
        (fun sret xs => abi.post (rdRegsOfSret sret xs) default)) := by
  unfold rdCheckCalleeSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨hA, hfind⟩, hcc⟩
  refine ⟨rfl, ?_⟩
  cases hf : cliRatchetDecrypt_hints.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨hccEq, hflav⟩
    have hMem : desc ∈ cliRatchetDecrypt_hints.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor with
      | sysv => rfl
      | _ => rw [hfl] at hflav; exact absurd hflav (by decide)
    subst hSymEq hccEq
    obtain ⟨hAddr, _, hStrong⟩ := rdSymAddr_callee pl hMem
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = aapcs64SretCallSig nA (rdMcs m pops sops) .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (rdMcs m pops sops) .sysv hA))
    subst hSigEq
    refine ⟨hStrong, ?_⟩
    rw [← hAddr]
    exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem rd_ext_ind_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (targetPc : BitVec 64) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hChk : rdCheckIndGpr ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfGprs (aapcs64GprVals nA rb)) (rdRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    (rdEnvCtx pl ctx m pops sops).callsInd targetPc ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (rdRegsOfGprs xs))
        (fun xs rs => abi.post (rdRegsOfGprs xs) (rdRegsOfGprs rs))) := by
  unfold rdCheckIndGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨hA, hR⟩, hcc⟩
  intro calleeCc sig hLk hSig
  rw [hcc] at hLk; cases hLk
  have hSigEq : sig = CallSig.c nA nR (rdMcs m pops sops) .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR (rdMcs m pops sops) .sysv hA (by omega)))
  subst hSigEq
  exact FnSpecAt.ofAbiCallOk hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem rd_ext_ind_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (targetPc : BitVec 64) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hChk : rdCheckIndSret ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (rdEnvCtx pl ctx m pops sops).callsInd targetPc ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (rdRegsOfSret sret xs))
        (fun sret xs => abi.post (rdRegsOfSret sret xs) default)) := by
  unfold rdCheckIndSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨hA, hcc⟩
  intro calleeCc sig hLk hSig
  rw [hcc] at hLk; cases hLk
  have hSigEq : sig = aapcs64SretCallSig nA (rdMcs m pops sops) .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret nA (rdMcs m pops sops) .sysv hA))
  subst hSigEq
  exact FnSpecAt.ofAbiCallOk_sret hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

theorem rd_wp_abi_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : rdSymAddr pl sym = addr)
    (hChk : rdCheckCalleeGpr sym ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfGprs (aapcs64GprVals nA rb)) (rdRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (rdRegsOfGprs xs) ∗
      (abi.post (rdRegsOfGprs xs) (rdRegsOfGprs []) -∗ rdWpOps pl ctx m pops sops ab rest env k)) ⊢
    rdWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := rd_ext_calls_gpr sym ccId nA 0 hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_gpr0 hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem rd_wp_abi_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : rdSymAddr pl sym = addr)
    (hChk : rdCheckCalleeGpr sym ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfGprs (aapcs64GprVals nA rb)) (rdRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (rdRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (rdRegsOfGprs xs) (rdRegsOfGprs [r0]) -∗
        rdWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)) ⊢
    rdWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := rd_ext_calls_gpr sym ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpProgOps_call_ext_gpr1 hNone hExt hArgs hLen Entails.rfl fun r0 => ?_
  exact Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ r0))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem rd_wp_abi_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : rdSymAddr pl sym = addr)
    (hChk : rdCheckCalleeSret sym ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (rdRegsOfSret sretPtr xs) ∗
      (abi.post (rdRegsOfSret sretPtr xs) default -∗ rdWpOps pl ctx m pops sops ab rest env k)) ⊢
    rdWpOps pl ctx m pops sops ab (.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNone, hExt⟩ := rd_ext_calls_sret sym ccId nA hStack hOk hChk hPreEq hPostEq
  exact wpProgOps_call_ext_sret hNone hExt hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))

theorem rd_wp_ind_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : rdCheckIndGpr ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfGprs (aapcs64GprVals nA rb)) (rdRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (rdRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (rdRegsOfGprs xs) (rdRegsOfGprs [r0]) -∗
        rdWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)) ⊢
    rdWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := rd_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 1 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (rdEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := ∀ₛ r0 : BitVec 64, abi.post (rdRegsOfGprs xs) (rdRegsOfGprs [r0]) -∗
      rdWpOps pl ctx m pops sops ab rest (.int .w64 r0 :: env) k)
    (by
      rw [hArgs]
      change (abi.pre (rdRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 1 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 1 _ _).post _ rets ∗ _) ⊢ rdWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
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

theorem rd_wp_ind_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : rdCheckIndGpr ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfGprs (aapcs64GprVals nA rb)) (rdRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (rdRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (rdRegsOfGprs xs) (rdRegsOfGprs [r0, r1]) -∗
        rdWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    rdWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := rd_ext_ind_gpr (m := m) (pops := pops) (sops := sops) targetPc ccId nA 2 hStack hOk hChk hPreEq hPostEq
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (rdEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := ∀ₛ r0 r1 : BitVec 64, abi.post (rdRegsOfGprs xs) (rdRegsOfGprs [r0, r1]) -∗
      rdWpOps pl ctx m pops sops ab rest (.int .w64 r1 :: .int .w64 r0 :: env) k)
    (by
      rw [hArgs]
      change (abi.pre (rdRegsOfGprs xs) ∗ _) ⊢ (mkV4GprSpec ccId nA 2 _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec]
      rw [matchGprList_map_w64 hLen]; exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4GprSpec ccId nA 2 _ _).post _ rets ∗ _) ⊢ rdWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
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

theorem rd_wp_ind_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {target : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ccId nA : Nat) {targetPc : BitVec 64} {abi : AbiSpec} {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hStack : abi.stackNeed ≤ rdMcs m pops sops)
    (hOk : AbiCallOk onExit targetPc ctx abi)
    (hTgt : (envGet env target).as64 = targetPc)
    (hChk : rdCheckIndSret ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (rdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (rdRegsOfSret sretPtr xs) ∗
      (abi.post (rdRegsOfSret sretPtr xs) default -∗ rdWpOps pl ctx m pops sops ab rest env k)) ⊢
    rdWpOps pl ctx m pops sops ab (.callInd target ccId argVars :: rest) env k := by
  have hInd := rd_ext_ind_sret (m := m) (pops := pops) (sops := sops) targetPc ccId nA hStack hOk hChk hPreEq hPostEq
  have hLen1 : (xs ++ [sretPtr]).length = nA + 1 := by simp [hLen]
  refine wpOps_callInd_mid
    (A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
    (hInd := by change (rdEnvCtx pl ctx m pops sops).callsInd _ ccId _; rw [hTgt]; exact hInd)
    (F := abi.post (rdRegsOfSret sretPtr xs) default -∗ rdWpOps pl ctx m pops sops ab rest env k)
    (by
      rw [hArgs]
      change (abi.pre (rdRegsOfSret sretPtr xs) ∗ _) ⊢ (mkV4SretSpec ccId nA _ _).pre _ ∗ _
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [matchGprList_map_w64 hLen1]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]
      exact Entails.rfl)
    (fun rets => by
      rw [hArgs]
      change ((mkV4SretSpec ccId nA _ _).post _ rets ∗ _) ⊢ rdWpOps pl ctx m pops sops ab rest (rets.reverse ++ env) k
      dsimp only [mkV4SretSpec, mkV4GprSpec]
      rw [matchGprList_map_w64 hLen1]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]
      cases rets with
      | nil =>
        simp only [matchGprList, List.reverse_nil, List.nil_append]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
      | cons _ _ => exact Entails.trans (by simp only [matchGprList]; sep_perm) (pure_sepConj_elim_left False.elim))

theorem rd_envs_rhs {Δp Δs : AtomSep.IPM.Env SepProp} {P Q : SepProp}
    (hPQ : P ⊢ Q) (hP : AtomSep.IPM.EnvsEntails Δp Δs P) :
    AtomSep.IPM.EnvsEntails Δp Δs Q :=
  Entails.trans hP hPQ

/-! ## 2. Bundled Environment `RdEnv`, Stack-Slot Bundles, & IPM Helpers -/

structure RdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv abortPre : SepProp) : Prop where
  hpl : CliHrmPlacement pl
  hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hproto : CliExtProtocol onExit pl ctx m F K pops abortPre
  hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre
  habort : ∀ curTree : FsTree, abortEnv ∗ fsTreeOwn .full curTree ⊢ abortPre
  htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
      mT sT sNm sDv rNm rDv tp pA sA,
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP smP nextP
        dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA)

@[expose] def DecArgSlots (spF : BitVec 64) (pl : LinkPlacement) (smPtr remotePtr localPtr sessPtr idPtr : BitVec 64) : SepProp :=
  let vt34 := pl.atomAddr sessionStoreVtAtom.id; let vt35 := pl.atomAddr identityStoreVtAtom.id; let loc8 := spF + 0xe8f#64
  ptsToU64 (spF + 192#64) .full smPtr ∗ ptsToU64 (spF + 200#64) .full remotePtr ∗
  ptsToU64 (spF + 208#64) .full localPtr ∗ ptsToU64 (spF + 216#64) .full sessPtr ∗
  ptsToU64 (spF + 224#64) .full vt34 ∗ ptsToU64 (spF + 232#64) .full idPtr ∗
  ptsToU64 (spF + 240#64) .full vt35 ∗ ptsToU64 (spF + 248#64) .full loc8 ∗
  ptsToU64 (spF + 256#64) .full smPtr ∗ ptsToU64 (spF + 264#64) .full remotePtr ∗
  ptsToU64 (spF + 272#64) .full localPtr ∗ ptsToU64 (spF + 280#64) .full sessPtr ∗
  ptsToU64 (spF + 288#64) .full vt34 ∗ ptsToU64 (spF + 296#64) .full idPtr ∗
  ptsToU64 (spF + 304#64) .full vt35 ∗ ptsToU64 (spF + 312#64) .full loc8

@[expose] def DecWakerCtx (spF : BitVec 64) (pl : LinkPlacement) : SepProp :=
  let wvt := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
  ptsToU64 (spF + 768#64) .full wvt ∗ ptsToU64 (spF + 776#64) .full wvt ∗ ptsToU64 (spF + 784#64) .full 0#64

@[expose] def DecClosureEnv (spF smPtr remotePtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 1488#64) .full remotePtr ∗ ptsToUninit (spF + 1496#64) 4 ∗ ptsToU8 (spF + 1500#64) .full 2#8 ∗
  ptsToUninit (spF + 1501#64) 3 ∗ ptsToU64 (spF + 1504#64) .full (spF + 1500#64) ∗
  ptsToU64 (spF + 1512#64) .full smPtr ∗ ptsToU64 (spF + 1520#64) .full (spF + 1488#64)

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ab0_bound {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (off sz : Nat) (h1 : off < 3856 := by omega) (h2 : off + sz ≤ 3856 := by omega) :
    (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rcases hab with ⟨_, _, _, h3856, _⟩
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem ab0_align8 {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (off : Nat) (h : off < 3856 := by omega) (h8 : off % 8 = 0 := by decide) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rcases hab with ⟨_, _, h16, h3856, _⟩
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  have hadd : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt hlt]
  omega

theorem ab0_ne_zero {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (off : Nat) (h1 : 1 ≤ off := by omega) (h2 : off < 3856 := by omega) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  rcases hab with ⟨_, _, _, h3856, _⟩
  intro hz
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)] at h
  simp only [BitVec.toNat_ofNat] at h; omega

theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hq; subst hk
  by_cases h0 : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm hn
    simp only [Nat.add_zero, ptsToUninit_zero, BitVec.add_zero, sepConj_emp]
    exact Entails.rfl
  · exact Entails.trans (AtomSep.extract_pers (AtomSep.ptsToUninit_va_bound (addr := p) (len := m + n) (hpos := by omega)))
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

section RdIpmInstances

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

instance instRdElimBupdWpOpsCall
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (rdWpOps pl ctx m pops sops ab (.call sym cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCall MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

instance instRdElimBupdWpOpsCallInd
    {ab : AllocaId → BitVec 64} {target : VarId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (rdWpOps pl ctx m pops sops ab (.callInd target cc argVars :: rest) env k) :=
  instElimBupdArm64WpOpsProgCallInd MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) target cc argVars rest env k

instance instRdElimUninitWpOpsCall
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (rdWpOps pl ctx m pops sops ab (.call sym cc argVars :: rest) env k) :=
  instElimUninitArm64WpOpsProgCall MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) sym cc argVars rest env k

instance instRdElimBupdWpOpsLoad
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (rdWpOps pl ctx m pops sops ab (.load w addrVar :: rest) env k) :=
  instElimBupdArm64ProgWpOpsLoad MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

instance instRdElimUninitWpOpsLoad
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (rdWpOps pl ctx m pops sops ab (.load w addrVar :: rest) env k) :=
  instElimUninitArm64ProgWpOpsLoad MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar rest env k

instance instRdElimBupdWpBlock
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val}
    [hPost : ∀ rv, AtomSep.IPM.ElimBupd (retPost rv)]
    [hAbs : BlockAbsorbsBupd cliRatchetDecrypt_l1 blkId true] :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost blkId args) :=
  instElimBupdArm64WpBlockTermProgPost MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
    cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) blkId args

private theorem rd_wpOps_elimBupd_pures_prefix {ab : AllocaId → BitVec 64} {env : List Val}
    {k : List Val → SepProp} (pures : List (CorePureOp × List VarId)) (tail : List Op)
    (hTail : ∀ env', AtomSep.IPM.ElimBupd (rdWpOps pl ctx m pops sops ab tail env' k)) :
    AtomSep.IPM.ElimBupd (rdWpOps pl ctx m pops sops ab
      ((pures.map fun p => .pure p.1 p.2) ++ tail) env k) := by
  induction pures generalizing env with
  | nil => exact hTail env
  | cons p ps ih =>
    rw [List.map_cons, List.cons_append]
    dsimp only [rdWpOps, wpOps, wpOp]
    cases h1 : p.1 with
    | bin bop w1 =>
      by_cases hd : bop.isDiv = true
      · simp only [hd, ↓reduceIte]
        have hL : ∀ ev, (progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak .erased ev = emp := fun _ => rfl
        rw [hL]; change AtomSep.IPM.ElimBupd (emp ∗ _); rw [emp_sepConj]; exact ih
      · simp only [hd]; exact ih
    | _ => exact ih

theorem rd_wpBlock_elimBupd_of_pures_load {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : V4Block} (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op)
    (hBlk : cliRatchetDecrypt_l1.blocks[bid]? = some blk)
    (hOps : blk.ops = (pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost bid args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : rdWpBlock pl ctx m pops sops ab retPost tailPost bid args =
      wpBlockStep A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o)
        (rdWpBlock pl ctx m pops sops ab retPost tailPost) bid args :=
    wpBlockTerm_eq_step A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) bid args
  change (|==> rdWpBlock pl ctx m pops sops ab retPost tailPost bid args) ⊢ _
  rw [hEq]; dsimp only [wpBlockStep]; rw [hBlk]; dsimp only; rw [hOps]
  have hLeak : A.emitLeak .erased (.blockEntry bid) = emp := rfl
  rw [hLeak]; change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  exact (rd_wpOps_elimBupd_pures_prefix pures (.load w av :: rest) (fun _ => instRdElimBupdWpOpsLoad)).elim_bupd

theorem rd_wpBlock_elimBupd_of_pures_call {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : V4Block} (pures : List (CorePureOp × List VarId)) (sym : SymId) (cc : CallConvId) (avs : List VarId) (rest : List Op)
    (hBlk : cliRatchetDecrypt_l1.blocks[bid]? = some blk)
    (hOps : blk.ops = (pures.map fun p => .pure p.1 p.2) ++ .call sym cc avs :: rest) :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost bid args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : rdWpBlock pl ctx m pops sops ab retPost tailPost bid args =
      wpBlockStep A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o)
        (rdWpBlock pl ctx m pops sops ab retPost tailPost) bid args :=
    wpBlockTerm_eq_step A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) bid args
  change (|==> rdWpBlock pl ctx m pops sops ab retPost tailPost bid args) ⊢ _
  rw [hEq]; dsimp only [wpBlockStep]; rw [hBlk]; dsimp only; rw [hOps]
  have hLeak : A.emitLeak .erased (.blockEntry bid) = emp := rfl
  rw [hLeak]; change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  exact (rd_wpOps_elimBupd_pures_prefix pures (.call sym cc avs :: rest) (fun _ => instRdElimBupdWpOpsCall)).elim_bupd

private theorem rd_wpOps_elimUninit_pures_prefix {ab : AllocaId → BitVec 64} {env : List Val}
    {k : List Val → SepProp} (pures : List (CorePureOp × List VarId)) (tail : List Op)
    (hTail : ∀ env', AtomSep.IPM.ElimUninit (rdWpOps pl ctx m pops sops ab tail env' k)) :
    AtomSep.IPM.ElimUninit (rdWpOps pl ctx m pops sops ab
      ((pures.map fun p => .pure p.1 p.2) ++ tail) env k) := by
  induction pures generalizing env with
  | nil => exact hTail env
  | cons p ps ih =>
    rw [List.map_cons, List.cons_append]
    dsimp only [rdWpOps, wpOps, wpOp]
    cases h1 : p.1 with
    | bin bop w1 =>
      by_cases hd : bop.isDiv = true
      · simp only [hd, ↓reduceIte]
        have hL : ∀ ev, (progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).emitLeak .erased ev = emp := fun _ => rfl
        rw [hL]; change AtomSep.IPM.ElimUninit (emp ∗ _); rw [emp_sepConj]; exact ih
      · simp only [hd]; exact ih
    | _ => exact ih

theorem rd_wpBlock_elimUninit_of_pures_load {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : V4Block} (pures : List (CorePureOp × List VarId)) (w : MemW) (av : VarId) (rest : List Op)
    (hBlk : cliRatchetDecrypt_l1.blocks[bid]? = some blk)
    (hOps : blk.ops = (pures.map fun p => .pure p.1 p.2) ++ .load w av :: rest) :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost bid args) := by
  refine ⟨fun addr len Q h => ?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : rdWpBlock pl ctx m pops sops ab retPost tailPost bid args =
      wpBlockStep A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o)
        (rdWpBlock pl ctx m pops sops ab retPost tailPost) bid args :=
    wpBlockTerm_eq_step A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) bid args
  rw [hEq]; dsimp only [wpBlockStep]; rw [hBlk]; dsimp only; rw [hOps]
  have hLeak : A.emitLeak .erased (.blockEntry bid) = emp := rfl
  rw [hLeak]; change _ ⊢ emp ∗ _; rw [emp_sepConj]
  exact (rd_wpOps_elimUninit_pures_prefix pures (.load w av :: rest) (fun _ => instRdElimUninitWpOpsLoad)).elim_uninit addr len Q (fun bs hbs => by
    have h1 := h bs hbs
    rw [hEq] at h1; dsimp only [wpBlockStep] at h1; rw [hBlk] at h1; dsimp only at h1; rw [hOps, hLeak] at h1
    change _ ⊢ emp ∗ _ at h1; rw [emp_sepConj] at h1; exact h1)

theorem rd_materialize_post (addr : BitVec 64) (len : Nat) {Q : SepProp}
    [AtomSep.IPM.ElimUninit Q] :
    (ptsToUninit addr len ∗
      (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗ Q)) ⊢ Q :=
  @AtomSep.IPM.ElimUninit.elim_uninit SepProp _ Q _ addr len _ fun bs hbs => by
    change (ptsTo addr .full bs ∗ (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗ Q)) ⊢ Q
    refine Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ bs)) ?_
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ (Entails.trans (pure_sepConj_intro_left hbs Entails.rfl) (Entails.of_eq (sepConj_emp _)))) (sepImp_mp _ _)))) ?_
    exact sepImp_mp_swap _ _

theorem ite_of_true {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : p) :
    (if p then a else b) = a := by split_ifs; rfl

theorem ite_of_false {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by split_ifs; rfl

theorem repack_ab_u64 {a b c : Nat} (base : BitVec 64) (v : BitVec 64) (P : SepProp)
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (ptsToU64 (base + BitVec.ofNat 64 c) .full v ∗
      (ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) .full v -∗ P)) ⊢ P := by
  rw [← ab_add base h]; exact sepImp_mp_swap _ _

theorem repack_ab_vec2 {a b c : Nat} (base buf : BitVec 64) (bs : List (BitVec 8)) (P : SepProp)
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (ptsToU64 (base + BitVec.ofNat 64 c) .full buf ∗ ptsTo buf .full bs ∗
      ((ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) .full buf ∗ ptsTo buf .full bs) -∗ P)) ⊢ P := by
  rw [← ab_add base h, ← sepConj_assoc]; exact sepImp_mp_swap _ _

theorem repack_ab_vec3 {a b1 c1 b2 c2 : Nat} (base buf lenW : BitVec 64) (bs : List (BitVec 8)) (P : SepProp)
    (h1 : BitVec.ofNat 64 (a + b1) = BitVec.ofNat 64 c1 := by rfl)
    (h2 : BitVec.ofNat 64 (a + b2) = BitVec.ofNat 64 c2 := by rfl) :
    (ptsToU64 (base + BitVec.ofNat 64 c1) .full buf ∗ ptsToU64 (base + BitVec.ofNat 64 c2) .full lenW ∗ ptsTo buf .full bs ∗
      ((ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b1) .full buf ∗
        ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b2) .full lenW ∗ ptsTo buf .full bs) -∗ P)) ⊢ P := by
  rw [← ab_add base h1, ← ab_add base h2]
  refine Entails.trans ?_ (sepImp_mp_swap
    (ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b1) .full buf ∗
      ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b2) .full lenW ∗ ptsTo buf .full bs) P)
  sep_perm

end RdIpmInstances

set_option hygiene false in
macro "rd_step_ops" : tactic =>
  `(tactic| v5_ipm_do (repeat (first | prog_pure | prog_load | prog_load_uninit | prog_store | prog_isa_raw); try (dsimp only [wpOps]; prog_term)))

set_option hygiene false in
macro "rd_exec" sym:num "," ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| rd_wp_abi_0)
    | 1 => `(term| rd_wp_abi_1)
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
    refine rd_envs_rhs
      ($lem (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, rdMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok)
        (by
          dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, rdWpOps]))

set_option hygiene false in
macro "rd_sret" sym:num "," ccId:num "," nA:num "," hok:term "," spec:ident ","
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
    refine rd_envs_rhs
      (rd_wp_abi_sret (xs := $xsList) $sym $ccId $nA
        (by dsimp [$spec:ident, rdMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok)
        (by
          dsimp only [rdSymAddr, cliRatchetDecrypt_hints, List.find?]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          first | exact LinkPlacement.resolveTarget_sym_zero _ _ _ | exact LinkPlacement.resolveTarget_atom_zero _ _)
        (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, rdWpOps]))

set_option hygiene false in
macro "rd_ind" ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 1 => `(term| rd_wp_ind_1)
    | 2 => `(term| rd_wp_ind_2)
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
    refine rd_envs_rhs
      ($lem (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, rdMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, rdWpOps]))

set_option hygiene false in
macro "rd_ind_sret" ccId:num "," nA:num "," hok:term "," spec:ident ","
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
    refine rd_envs_rhs
      (rd_wp_ind_sret (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, rdMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, rdRegsOfSret, rdRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, rdWpOps]))

/-! ## 3. Pure `SessionStructure` Clone Packing & Layout Helpers -/

theorem cap_add_one_ne_zero {c : Nat} (hc : c < 2 ^ 63) : BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by
  intro hz
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h
  simp only [BitVec.toNat_ofNat] at h; omega

theorem zext32_or_shift32_lo (a b : BitVec 32) : ((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)).truncate 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, show i < 64 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]

theorem zext32_or_shift32_hi (a b : BitVec 32) : (((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)) >>> 32).truncate 32 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha : a.getLsbD (32 + i) = false := BitVec.getLsbD_of_ge a (32 + i) (by omega)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, ha, show i < 64 by omega, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
    show 32 + i - 32 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]

@[expose] def regIdsWord (sd : ProtoSessionData) : BitVec 64 :=
  (sd.remoteRegistrationId.zeroExtend 64) ||| ((sd.localRegistrationId.zeroExtend 64) <<< 32)

theorem ptsToU32_regIds_eq (p : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 p .full sd.remoteRegistrationId ∗ ptsToU32 (p + 4#64) .full sd.localRegistrationId) =
      ptsToU64 p .full (regIdsWord sd) := by
  simpa only [regIdsWord, zext32_or_shift32_lo, zext32_or_shift32_hi] using ptsToU32_pair_u64 p (regIdsWord sd)

private def stage1bPhys (sd : ProtoSessionData) : Nat :=
  amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains

private def stage1bSlots (sd : ProtoSessionData) : Nat :=
  amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains

private def stage2Phys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey +
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState

private def stage2Slots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey +
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

private def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf wTs : BitVec 64) (wOpt0 wOpt1 wSpk : BitVec 32) : Option ProtoPendingPreKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ppk =>
    ∃ₛ padOpt : List (BitVec 8),
      ⌜padOpt.length = 4 ∧ wCap = BitVec.ofNat 64 ppk.baseKey.length ∧
        wOpt0 = ppkIdTag ppk.preKeyId ∧ wOpt1 = ppkIdVal ppk.preKeyId padOpt ∧
        wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗ ClonedVecParts block wBuf ppk.baseKey

private theorem pack_clonedOptPpk {block : BitVec 64 → Nat → SepProp} {ptr wCap wBuf wTs : BitVec 64}
    {wOpt0 wOpt1 wSpk : BitVec 32} {padEnd : List (BitVec 8)} {opt : Option ProtoPendingPreKeyData}
    (hptr : ptr.toNat + 48 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗
      ptsToU64 (ptr + 32#64) .full wTs ∗ ptsToU32 (ptr + 40#64) .full wSpk ∗
      ptsTo (ptr + 44#64) .full padEnd ∗ ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk opt) ⊢
    OptPendingPreKeyOwn block ptr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗
      ptsToU64 (ptr + 16#64) .full wCap ∗ ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗
      ptsToU64 (ptr + 32#64) .full wTs ∗ ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd) (pure_sepConj_elim_left fun hc => ?_)
    subst hc
    let b1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord; let b2 := b1 ++ leBytes32 wOpt0
    let b3 := b2 ++ leBytes32 wOpt1; let b4 := b3 ++ leBytes64 wTs; let b5 := b4 ++ leBytes32 wSpk; let b6 := b5 ++ padEnd
    have a1 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have a2 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b1) (bs2 := leBytes32 wOpt0) (by simp [b1])).symm
    have a3 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b2) (bs2 := leBytes32 wOpt1) (by simp [b2, b1])).symm
    have a4 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b3) (bs2 := leBytes64 wTs) (by simp [b3, b2, b1])).symm
    have a5 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b4) (bs2 := leBytes32 wSpk) (by simp [b4, b3, b2, b1])).symm
    have a6 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b5) (bs2 := padEnd) (by simp [b5, b4, b3, b2, b1, hpadEnd])).symm
    simp only [b1, b2, b3, b4, b5, List.length_append, show ∀ x, (leBytes64 x).length = 8 from fun _ => rfl,
      show ∀ x, (leBytes32 x).length = 4 from fun _ => rfl, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3 a4 a5 a6
    refine Entails.trans ?_ (sepExists_intro _ b6)
    rw [pure_eq_emp ⟨hptr, by simp [b6, b5, b4, b3, b2, b1, hpadEnd]⟩, emp_sepConj]; dsimp only [b6, b5, b4, b3, b2, b1]
    rw [← a6, ← a5, ← a4, ← a3, ← a2, ← a1]; dsimp only [ptsToU64, ptsToU32]; sep_frame
  | some ppk =>
    rcases ppk with ⟨baseKey, preKeyId, timestamp, signedPreKeyId⟩
    refine Entails.trans (by sep_perm : _ ⊢ ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk (some ⟨baseKey, preKeyId, timestamp, signedPreKeyId⟩) ∗
      ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗ ptsToU64 (ptr + 32#64) .full wTs ∗
      ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd) ?_
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]; rw [sepExists_sepConj_left]; refine sepExists_elim fun padOpt => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpadOpt, hc, ho0, ho1, hts, hspk⟩ => ?_; subst hc ho0 ho1 hts hspk
    refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨hptr, hpadEnd⟩, emp_sepConj]
    have hid := ppkIdField_pack (ptr + 24#64) preKeyId padOpt hpadOpt
    rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at hid; sep_rw [hid]
    sep_rw [pack_clonedVecParts (hdrPtr := ptr) (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]
    cases preKeyId <;> dsimp only <;> sep_perm

private def ClonedOptKyberParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf : BitVec 64) (wId : BitVec 32) : Option ProtoPendingKyberData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some pk => ⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗ ClonedVecParts block wBuf pk.ciphertext

private theorem pack_clonedOptKyber {block : BitVec 64 → Nat → SepProp} {ptr wCap wBuf : BitVec 64}
    {wId : BitVec 32} {pad : List (BitVec 8)} {opt : Option ProtoPendingKyberData}
    (hptr : ptr.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad ∗ ClonedOptKyberParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block ptr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptKyberParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗
      ptsToU64 (ptr + 16#64) .full wCap ∗ ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad) (pure_sepConj_elim_left fun hc => ?_)
    subst hc
    let b1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord; let b2 := b1 ++ leBytes32 wId; let b3 := b2 ++ pad
    have a1 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have a2 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b1) (bs2 := leBytes32 wId) (by simp [b1])).symm
    have a3 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b2) (bs2 := pad) (by simp [b2, b1, hpad])).symm
    simp only [b1, b2, List.length_append, show ∀ x, (leBytes64 x).length = 8 from fun _ => rfl,
      show ∀ x, (leBytes32 x).length = 4 from fun _ => rfl, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3
    refine Entails.trans ?_ (sepExists_intro _ b3)
    rw [pure_eq_emp ⟨hptr, by simp [b3, b2, b1, hpad]⟩, emp_sepConj]; dsimp only [b3, b2, b1]
    rw [← a3, ← a2, ← a1]; dsimp only [ptsToU64, ptsToU32]; sep_frame
  | some pk =>
    dsimp only [ClonedOptKyberParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗
      (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗ ClonedVecParts block wBuf pk.ciphertext) ∗
      ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad) (pure_sepConj_elim_left fun ⟨hc, hid⟩ => ?_)
    subst hc hid
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hptr, hpad⟩, emp_sepConj]
    sep_rw [pack_clonedVecParts (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]; sep_frame

private def Stage2DstRaw (block : BitVec 64 → Nat → SepProp)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk kybWId : BitVec 32) (scTail96 padPpkDst padKybDst : List (BitVec 8)) (sd : ProtoSessionData) : SepProp :=
  ptsToU64 (spF + 3264#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 3272#64) .full o1 ∗ ptsToU64 (spF + 3280#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 3288#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 3296#64) .full o2 ∗ ptsToU64 (spF + 3304#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 3312#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 3320#64) .full o3 ∗ ptsToU64 (spF + 3328#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 3344#64) .full rcOut ∗ ptsToU64 (spF + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 3360#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 3368#64) .full oAlice ∗ ptsToU64 (spF + 3376#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 3384#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 3392#64) .full oPq ∗ ptsToU64 (spF + 3400#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 3408#64) .full scW0 ∗ Words96At (spF + 3416#64) scTail96 ∗
  ptsToU64 (spF + 3512#64) .full ppkWCap ∗ ptsToU64 (spF + 3520#64) .full ppkWBuf ∗
  ptsToU64 (spF + 3528#64) .full ppkWCap ∗ ptsToU32 (spF + 3536#64) .full ppkWOpt0 ∗
  ptsToU32 (spF + 3540#64) .full ppkWOpt1 ∗ ptsToU64 (spF + 3544#64) .full ppkWTs ∗
  ptsToU32 (spF + 3552#64) .full ppkWSpk ∗ ptsTo (spF + 3556#64) .full padPpkDst ∗
  ptsToU64 (spF + 3560#64) .full kybWCap ∗ ptsToU64 (spF + 3568#64) .full kybWBuf ∗
  ptsToU64 (spF + 3576#64) .full kybWCap ∗ ptsToU32 (spF + 3584#64) .full kybWId ∗
  ptsTo (spF + 3588#64) .full padKybDst ∗ ptsToU32 (spF + 3592#64) .full sd.sessionVersion ∗
  ptsToU32 (spF + 3596#64) .full sd.previousCounter ∗ ptsToU64 (spF + 3600#64) .full (regIdsWord sd) ∗
  ClonedVecParts block o1 sd.localIdentityPublic ∗ ClonedVecParts block o2 sd.remoteIdentityPublic ∗
  ClonedVecParts block o3 sd.rootKey ∗ ClonedVecParts block oAlice sd.aliceBaseKey ∗
  ClonedVecParts block oPq sd.pqRatchetState ∗
  ((ptsToU64 (spF + 3408#64) .full scW0 ∗ Words96At (spF + 3416#64) scTail96) -∗ OptProtoChainOwn block (spF + 3408#64) .full sd.senderChain) ∗
  ((ptsToU64 (spF + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 3344#64) .full rcOut ∗
    ptsToU64 (spF + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn block (spF + 3336#64) .full sd.receiverChains) ∗
  ClonedOptPpkParts block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
  ClonedOptKyberParts block kybWCap kybWBuf kybWId sd.pendingKyberPreKey

private theorem pack_stage2_ss {block : BitVec 64 → Nat → SepProp}
    {spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk kybWId : BitVec 32} {scTail96 padPpkDst padKybDst : List (BitVec 8)} {sd : ProtoSessionData}
    (hcc0_bnd : (spF + 3264#64).toNat + 344 ≤ 2 ^ 64) (hpPpkDst : padPpkDst.length = 4) (hpKybDst : padKybDst.length = 4) :
    Stage2DstRaw block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf
      ppkWOpt0 ppkWOpt1 ppkWSpk kybWId scTail96 padPpkDst padKybDst sd ⊢
    SessionStructureOwn block (spF + 3264#64) .full sd := by
  dsimp only [Stage2DstRaw, SessionStructureOwn]; rw [pure_eq_emp hcc0_bnd, emp_sepConj, ← ptsToU32_regIds_eq (spF + 3600#64) sd]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv1 := pack_clonedVecParts (block := block) (hdrPtr := spF + 3264#64) (outBuf := o1) (bs := sd.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := block) (hdrPtr := spF + 3288#64) (outBuf := o2) (bs := sd.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := block) (hdrPtr := spF + 3312#64) (outBuf := o3) (bs := sd.rootKey) (by bv_omega)
  have hv4 := pack_clonedVecParts (block := block) (hdrPtr := spF + 3360#64) (outBuf := oAlice) (bs := sd.aliceBaseKey) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := block) (hdrPtr := spF + 3384#64) (outBuf := oPq) (bs := sd.pqRatchetState) (by bv_omega)
  have hppk := pack_clonedOptPpk (block := block) (ptr := spF + 3512#64) (wCap := ppkWCap) (wBuf := ppkWBuf) (wTs := ppkWTs)
    (wOpt0 := ppkWOpt0) (wOpt1 := ppkWOpt1) (wSpk := ppkWSpk) (opt := sd.pendingPreKey) (by bv_omega) hpPpkDst
  have hkyb := pack_clonedOptKyber (block := block) (ptr := spF + 3560#64) (wCap := kybWCap) (wBuf := kybWBuf)
    (wId := kybWId) (opt := sd.pendingKyberPreKey) (by bv_omega) hpKybDst
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hppk hkyb
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_rw [hv4]; sep_rw [hv5]
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 3408#64) .full scW0 ∗ Words96At (spF + 3416#64) scTail96) (OptProtoChainOwn block (spF + 3408#64) .full sd.senderChain)]
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 3344#64) .full rcOut ∗ ptsToU64 (spF + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn block (spF + 3336#64) .full sd.receiverChains)]
  sep_rw [hppk]; sep_rw [hkyb]; sep_perm

private theorem optKyber_peek (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full opt ⊢ ∃ₛ kw0 : BitVec 64, ⌜(kw0 + 1#64 = 0#64) ↔ opt = none⌝ ∗
      ptsToU64 ptr .full kw0 ∗ (ptsToU64 ptr .full kw0 -∗ OptPendingKyberOwn block ptr .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); rw [pure_eq_emp ⟨fun _ => rfl, fun _ => by decide⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  | some pk =>
    dsimp only [OptPendingKyberOwn, RustVecU8Own]; refine sepExists_elim fun pad => pure_sepConj_elim_left fun hp => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_; rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c))
    rw [pure_eq_emp ⟨fun hz => False.elim (cap_add_one_ne_zero hv.2.2.1 hz), fun h => by cases h⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp hp, emp_sepConj, sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

private theorem optPpk_peek (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full opt ⊢ ∃ₛ pw0 : BitVec 64, ⌜(pw0 + 1#64 = 0#64) ↔ opt = none⌝ ∗
      ptsToU64 ptr .full pw0 ∗ (ptsToU64 ptr .full pw0 -∗ OptPendingPreKeyOwn block ptr .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); rw [pure_eq_emp ⟨fun _ => rfl, fun _ => by decide⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn, RustVecU8Own]; refine sepExists_elim fun p1 => pure_sepConj_elim_left fun hp => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_; rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c))
    rw [pure_eq_emp ⟨fun hz => False.elim (cap_add_one_ne_zero hv.2.2.1 hz), fun h => by cases h⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p1); rw [pure_eq_emp hp, emp_sepConj, sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

private theorem optPpk_some_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full (some ppk) ⊢
      ∃ₛ padOpt padEnd : List (BitVec 8), ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ padOpt.length = 4⌝ ∗
        RustVecU8Own block ptr .full ppk.baseKey ∗ ptsToU32 (ptr + 24#64) .full (ppkIdTag ppk.preKeyId) ∗
        ptsToU32 (ptr + 28#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
        ptsToU64 (ptr + 32#64) .full ppk.timestamp ∗ ptsToU32 (ptr + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) .full padEnd := by
  dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hp48, hpEnd⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    rw [← sepConj_assoc, sepConj_comm (RustVecU8Own _ _ _ _), sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun padOpt => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpOpt => ?_
    refine Entails.trans ?_ (sepExists_intro _ padOpt); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, hpOpt⟩, emp_sepConj]; dsimp only [ppkIdTag, ppkIdVal, ptsToU32]; rw [leBytes32_word32_exact hpOpt]; sep_perm
  | some id =>
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8]); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, (rfl : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4)⟩, emp_sepConj]; dsimp only [ppkIdTag, ppkIdVal]; sep_perm

private theorem optPpk_some_pack (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) (ppk : ProtoPendingPreKeyData)
    {padOpt padEnd : List (BitVec 8)} (hp48 : (spF + 592#64).toNat + 48 ≤ 2 ^ 64) (hpEnd : padEnd.length = 4) (hpOpt : padOpt.length = 4) :
    (RustVecU8Own block (spF + 592#64) .full ppk.baseKey ∗ ptsToU32 (spF + 616#64) .full (ppkIdTag ppk.preKeyId) ∗
      ptsToU32 (spF + 620#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗ ptsToU64 (spF + 624#64) .full ppk.timestamp ∗
      ptsToU32 (spF + 632#64) .full ppk.signedPreKeyId ∗ ptsTo (spF + 636#64) .full padEnd) ⊢
    OptPendingPreKeyOwn block (spF + 592#64) .full (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hp48, hpEnd⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hid := ppkIdField_pack (spF + 616#64) ppk.preKeyId padOpt hpOpt
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid; sep_rw [hid]; cases ppk.preKeyId <;> dsimp only <;> sep_perm

private theorem optKyber_some_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pk : ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full (some pk) ⊢
      ∃ₛ padKyb : List (BitVec 8), ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ padKyb.length = 4⌝ ∗
        RustVecU8Own block ptr .full pk.ciphertext ∗ ptsToU32 (ptr + 24#64) .full pk.preKeyId ∗ ptsTo (ptr + 28#64) .full padKyb := by
  dsimp only [OptPendingKyberOwn]; refine sepExists_elim fun padKyb => Entails.trans ?_ (sepExists_intro _ padKyb)
  refine pure_sepConj_elim_left fun hp => ?_; rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem optKyber_some_pack (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) (pk : ProtoPendingKyberData)
    {padKyb : List (BitVec 8)} (hp32 : (spF + 640#64).toNat + 32 ≤ 2 ^ 64) (hpKyb : padKyb.length = 4) :
    (RustVecU8Own block (spF + 640#64) .full pk.ciphertext ∗ ptsToU32 (spF + 664#64) .full pk.preKeyId ∗ ptsTo (spF + 668#64) .full padKyb) ⊢
    OptPendingKyberOwn block (spF + 640#64) .full (some pk) := by
  dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ padKyb)
  rw [pure_eq_emp ⟨hp32, hpKyb⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

/-! ## 4. `receiver_chains` Clone Loop (`b29..b30 -> b31`) -/

section CloneV5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}

private theorem ptsTo104_split_ab (base : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ptsTo (base + 1552#64) .full bs ⊢
      ptsToU128 (base + 1552#64) .full (word128OfBytesLE (bs.take 96) 0) ∗
      ptsToU128 (base + 1568#64) .full (word128OfBytesLE ((bs.take 96).drop 16) 0) ∗
      ptsToU128 (base + 1584#64) .full (word128OfBytesLE ((bs.take 96).drop 32) 0) ∗
      ptsToU128 (base + 1600#64) .full (word128OfBytesLE ((bs.take 96).drop 48) 0) ∗
      ptsToU128 (base + 1616#64) .full (word128OfBytesLE ((bs.take 96).drop 64) 0) ∗
      ptsToU128 (base + 1632#64) .full (word128OfBytesLE ((bs.take 96).drop 80) 0) ∗
      ptsToU64 (base + 1648#64) .full (word64OfBytesLE (bs.drop 96) 0) :=
  Entails.of_eq (by
    rw [ptsTo_eq_words104 (base + 1552#64) hl]
    dsimp only [Words104At, Words96At]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)

private theorem ptsTo104_pack_ab (base : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    (ptsToU128 (base + 1552#64) .full (word128OfBytesLE (bs.take 96) 0) ∗
      ptsToU128 (base + 1568#64) .full (word128OfBytesLE ((bs.take 96).drop 16) 0) ∗
      ptsToU128 (base + 1584#64) .full (word128OfBytesLE ((bs.take 96).drop 32) 0) ∗
      ptsToU128 (base + 1600#64) .full (word128OfBytesLE ((bs.take 96).drop 48) 0) ∗
      ptsToU128 (base + 1616#64) .full (word128OfBytesLE ((bs.take 96).drop 64) 0) ∗
      ptsToU128 (base + 1632#64) .full (word128OfBytesLE ((bs.take 96).drop 80) 0) ∗
      ptsToU64 (base + 1648#64) .full (word64OfBytesLE (bs.drop 96) 0)) ⊢
    ptsTo (base + 1552#64) .full bs :=
  Entails.of_eq (by
    rw [ptsTo_eq_words104 (base + 1552#64) hl]
    dsimp only [Words104At, Words96At]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)

private theorem ptsToUninit104_split (p : BitVec 64) :
    ptsToUninit p 104 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
      ptsToUninit (p + 96#64) 8 := by
  refine Entails.trans (u_split (k := 104) (m := 16) (n := 88) rfl rfl) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split (k := 88) (m := 16) (n := 72) rfl (ab_add p (a := 16) (b := 16) (c := 32) rfl).symm) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split (k := 72) (m := 16) (n := 56) rfl (ab_add p (a := 32) (b := 16) (c := 48) rfl).symm) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split (k := 56) (m := 16) (n := 40) rfl (ab_add p (a := 48) (b := 16) (c := 64) rfl).symm) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split (k := 40) (m := 16) (n := 24) rfl (ab_add p (a := 64) (b := 16) (c := 80) rfl).symm) (sepConj_mono_right _ ?_)
  exact u_split (k := 24) (m := 16) (n := 8) rfl (ab_add p (a := 80) (b := 16) (c := 96) rfl).symm

private theorem ptsTo104_pack_enc (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    (ptsTo p .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.take 96) 0))) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE ((bs.take 96).drop 16) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE ((bs.take 96).drop 32) 0))) ∗
      ptsTo (p + 48#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE ((bs.take 96).drop 48) 0))) ∗
      ptsTo (p + 64#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE ((bs.take 96).drop 64) 0))) ∗
      ptsTo (p + 80#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE ((bs.take 96).drop 80) 0))) ∗
      ptsTo (p + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (word64OfBytesLE (bs.drop 96) 0)))) ⊢
    ptsTo p .full bs :=
  Entails.of_eq (by
    rw [ptsTo_eq_words104 p hl]
    dsimp only [Words104At, Words96At, Val.encodeLE, ptsToU128, ptsToU64]
    sep_perm)

local instance rd_elimBupd_blk31 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 31 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 592, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk30 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 30 args) :=
  rd_wpBlock_elimBupd_of_pures_call
    [(.allocaAddr 0 1552, []), (.const .w64 1#64, []), (.bin .sub .w64, [6, 0]),
     (.const .w64 104#64, []), (.bin .add .w64, [12, 0]), (.bin .add .w64, [5, 12])]
    7 7 [5, 14] _ (by rfl) (by rfl)

local instance rd_elimBupd_blk29 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 29 args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hEq : rdWpBlock pl ctx m pops sops ab retPost tailPost 29 args =
      wpBlockStep A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o)
        (rdWpBlock pl ctx m pops sops ab retPost tailPost) 29 args :=
    wpBlockTerm_eq_step A .erased (rdEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliRatchetDecrypt_l1 ab retPost tailPost (fun o _ => onExit o) 29 args
  change (|==> rdWpBlock pl ctx m pops sops ab retPost tailPost 29 args) ⊢ _
  rw [hEq]; dsimp only [wpBlockStep, cliRatchetDecrypt_l1, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hLeak : A.emitLeak .erased (.blockEntry 29) = emp := rfl
  rw [hLeak]; change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  dsimp only [wpOps, wpOp, wpTerm]
  have hLeakAll : ∀ ev, A.emitLeak .erased ev = emp := fun _ => rfl
  simp only [BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, hLeakAll]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  split
  · exact rd_elimBupd_blk31.elim_bupd
  · exact rd_elimBupd_blk30.elim_bupd

private theorem dec_clone_receiver_loop_v5 {PoolHeap : Nat → Nat → SepProp}
    (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (dstBase v25 v26 v24 : BitVec 64) :
    ∀ (chs : List ProtoChainData) (doneBytes totBytes pa sa : Nat) (srcCur fp v22 v23 : BitVec 64) (Frame : SepProp),
      1 ≤ chs.length → doneBytes + 104 * chs.length = totBytes → totBytes < 2 ^ 63 →
      dstBase.toNat + totBytes ≤ 2 ^ 64 → (∀ ch ∈ chs, ProtoChainCloneBounded ch) →
      amortizedChainSliceClonePhys chs ≤ pa → amortizedChainSliceCloneSlots chs ≤ sa →
      (∀ w19 w20 w22 w23,
        (ptsToUninit (ab 0 + 1552#64) 104 ∗
          ProtoChainSliceOwn m.Block (dstBase + BitVec.ofNat 64 doneBytes) .full chs ∗
          ProtoChainSliceOwn m.Block srcCur .full chs ∗
          PoolHeap (pa - amortizedChainSliceClonePhys chs) (sa - amortizedChainSliceCloneSlots chs) ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 31
          [.int .w64 w19, .int .w64 w20, .int .w64 fp, .int .w64 w22, .int .w64 w23,
           .int .w64 v25, .int .w64 v26, .int .w64 v24, .int .w64 dstBase]) →
      (ptsToUninit (ab 0 + 1552#64) 104 ∗
        ptsToUninit (dstBase + BitVec.ofNat 64 doneBytes) (104 * chs.length) ∗
        ProtoChainSliceOwn m.Block srcCur .full chs ∗ PoolHeap pa sa ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 29
        [.int .w64 srcCur, .int .w64 (BitVec.ofNat 64 doneBytes), .int .w64 (BitVec.ofNat 64 totBytes),
         .int .w64 fp, .int .w64 (BitVec.ofNat 64 chs.length), .int .w64 v22, .int .w64 v23,
         .int .w64 v25, .int .w64 v26, .int .w64 v24, .int .w64 dstBase] := by
  intro chs; induction chs with
  | nil => intro _ _ _ _ _ _ _ _ _ h1; simp at h1
  | cons ch rest ih =>
    intro doneBytes totBytes pa sa srcCur fp v22 v23 Frame _ htot htot63 hdst_bnd hbnd_all hpa hsa hk
    dsimp only [ProtoChainSliceOwn, amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hpa hsa ⊢
    have hch_bnd : ProtoChainCloneBounded ch := hbnd_all ch List.mem_cons_self
    have hrest_bnd : ∀ c ∈ rest, ProtoChainCloneBounded c := fun c hc => hbnd_all c (List.mem_cons_of_mem _ hc)
    have hne_tot : BitVec.ofNat 64 totBytes ≠ BitVec.ofNat 64 doneBytes := by
      intro heq; have := congrArg BitVec.toNat heq; rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at this
      simp at htot; omega
    have hdst_split : ptsToUninit (dstBase + BitVec.ofNat 64 doneBytes) (104 * (ch :: rest).length) =
        (ptsToUninit (dstBase + BitVec.ofNat 64 doneBytes) 104 ∗
          ptsToUninit (dstBase + BitVec.ofNat 64 (doneBytes + 104)) (104 * rest.length)) := by
      have hm : 104 * (ch :: rest).length = 104 + 104 * rest.length := by simp [Nat.mul_add]; omega
      rw [hm, ptsToUninit_add (by simp at htot; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hdst_split]
    have hsub_ne : (BitVec.ofNat 64 totBytes - BitVec.ofNat 64 doneBytes == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      exact hne_tot (by have := congrArg (· + BitVec.ofNat 64 doneBytes) hz; simpa [BitVec.sub_add_cancel] using this)
    ipm enter as [hsret, [hdst0, hdstRest], [hch, hrest], hph, hfr]
    v5_ipm_do prog_steps_block
    rw [hsub_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 30: call Chain::clone (sym 7, cc 7, 2 -> 1)
    v5_ipm_do (prog_enter; repeat prog_pure)
    have hsret_bnd : (ab 0 + 1552#64).toNat + 104 ≤ 2 ^ 64 := ab0_bound hab 1552 104
    rd_exec 7, 7, 2, 1, (hpool.chain_clone_ok m.Block (ab 0 + 1552#64) srcCur .full ch pa sa), amortizedChainCloneSpec,
      [hsret, hch, hph] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hsret_bnd, hch_bnd, by omega, by omega⟩
      ipm frame
    ipm intro r0
    ipm intro [hchOut, hchSrc, hph1]
    have hdst104 : (dstBase + BitVec.ofNat 64 doneBytes).toNat + 104 ≤ 2 ^ 64 := by
      simp at htot; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    ipm have ⟨pure raw104, pure hraw104, hrawPts, hrawBack⟩ consuming [hchOut] by
      reloc_protoChain m.Block .full ch (ab 0 + 1552#64) (dstBase + BitVec.ofNat 64 doneBytes) hdst104
    ipm have [hw0, hw1, hw2, hw3, hw4, hw5, hw6] consuming [hrawPts] by
      ptsTo104_split_ab (ab 0) hraw104
    ipm have [hd0, hd1, hd2, hd3, hd4, hd5, hd6] consuming [hdst0] by
      ptsToUninit104_split (dstBase + BitVec.ofNat 64 doneBytes)
    rd_step_ops
    ipm have hsretPts consuming [hw0, hw1, hw2, hw3, hw4, hw5, hw6] by
      ptsTo104_pack_ab (ab 0) hraw104
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, BitVec.sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, ptsToUninit_zero]
      ipm ctx clear [hdstRest]
      ipm update hsretU consuming [hsretPts] by AtomSep.IPM.ptsTo_reclaim_len 104 hraw104
      ipm exit
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      sep_rw [ptsTo104_pack_enc (dstBase + BitVec.ofNat 64 doneBytes) hraw104]
      refine Entails.trans ?_ (hk _ _ _ _)
      dsimp only [ProtoChainSliceOwn, amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots]
      simp only [Nat.add_zero, sepConj_emp, emp_sepConj]
      ipm enter; ipm frame
      ipm goal apply by sepImp_mp_swap _ _
      ipm frame!
    | cons ch' rest' =>
      have hrem_eq : BitVec.ofNat 64 ((ch' :: rest').length + 1) - 1#64 = BitVec.ofNat 64 (ch' :: rest').length :=
        RatchetDrop1.ofNat64_sub_one (by omega) (by simp only [List.length_cons] at htot ⊢; omega)
      have hrem_nz : (BitVec.ofNat 64 ((ch' :: rest').length + 1) - 1#64 != 0#64) = true := by
        rw [hrem_eq, bne_iff_ne]; intro hz
        have h := congrArg BitVec.toNat hz
        rw [ofNat64_toNat (by simp only [List.length_cons] at htot ⊢; omega)] at h
        simp only [List.length_cons, BitVec.toNat_ofNat, Nat.zero_mod] at h; omega
      have h19_eq : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 (doneBytes + 104) :=
        (BitVec.ofNat_add doneBytes 104).symm
      simp only [List.length_cons] at hrem_nz hrem_eq ⊢
      rw [hrem_nz]; simp only [↓reduceIte]
      rw [hrem_eq, h19_eq]
      ipm update hsretU consuming [hsretPts] by AtomSep.IPM.ptsTo_reclaim_len 104 hraw104
      ipm exit
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      sep_rw [ptsTo104_pack_enc (dstBase + BitVec.ofNat 64 doneBytes) hraw104]
      refine Entails.trans ?_
        (ih (doneBytes + 104) totBytes (pa - amortizedProtoChainClonePhys ch) (sa - amortizedProtoChainCloneSlots ch)
          (srcCur + 104#64) fp _ _ (ProtoChainOwn m.Block (dstBase + BitVec.ofNat 64 doneBytes) .full ch ∗
            ProtoChainOwn m.Block srcCur .full ch ∗ Frame)
          (by simp) (by simp only [List.length_cons] at htot ⊢; omega) htot63 hdst_bnd hrest_bnd (by omega) (by omega)
          (fun w19 w20 w22 w23 => by
            have hd_eq : dstBase + BitVec.ofNat 64 (doneBytes + 104) = dstBase + BitVec.ofNat 64 doneBytes + 104#64 := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have hp_sub := Nat.sub_sub pa (amortizedProtoChainClonePhys ch) (amortizedChainSliceClonePhys (ch' :: rest'))
            have hs_sub := Nat.sub_sub sa (amortizedProtoChainCloneSlots ch) (amortizedChainSliceCloneSlots (ch' :: rest'))
            refine Entails.trans ?_ (hk w19 w20 w22 w23)
            dsimp only [ProtoChainSliceOwn, amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hp_sub hs_sub ⊢
            rw [hd_eq, hp_sub, hs_sub]; sep_perm))
      simp only [List.length_cons]
      ipm enter; ipm frame
      ipm goal apply by sepImp_mp_swap _ _
      ipm frame!

private theorem ptsTo104_split_sc (base : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ptsTo (base + 1552#64) .full bs ⊢
      ptsToU64 (base + 1552#64) .full (word64OfBytesLE bs 0) ∗
      ptsToU128 (base + 1560#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
      ptsToU128 (base + 1576#64) .full (word128OfBytesLE ((bs.drop 8).drop 16) 0) ∗
      ptsToU128 (base + 1592#64) .full (word128OfBytesLE ((bs.drop 8).drop 32) 0) ∗
      ptsToU128 (base + 1608#64) .full (word128OfBytesLE ((bs.drop 8).drop 48) 0) ∗
      ptsToU128 (base + 1624#64) .full (word128OfBytesLE ((bs.drop 8).drop 64) 0) ∗
      ptsToU128 (base + 1640#64) .full (word128OfBytesLE ((bs.drop 8).drop 80) 0) :=
  Entails.of_eq (by
    rw [RatchetEncrypt1.split_ptsTo_word64 (base + 1552#64) (n := 96) hl,
      ptsTo_eq_words96 (base + 1552#64 + 8#64) (by simp [hl])]
    dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd])

private theorem ptsTo104_pack_sc (base : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    (ptsToU64 (base + 1552#64) .full (word64OfBytesLE bs 0) ∗
      ptsToU128 (base + 1560#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
      ptsToU128 (base + 1576#64) .full (word128OfBytesLE ((bs.drop 8).drop 16) 0) ∗
      ptsToU128 (base + 1592#64) .full (word128OfBytesLE ((bs.drop 8).drop 32) 0) ∗
      ptsToU128 (base + 1608#64) .full (word128OfBytesLE ((bs.drop 8).drop 48) 0) ∗
      ptsToU128 (base + 1624#64) .full (word128OfBytesLE ((bs.drop 8).drop 64) 0) ∗
      ptsToU128 (base + 1640#64) .full (word128OfBytesLE ((bs.drop 8).drop 80) 0)) ⊢
    ptsTo (base + 1552#64) .full bs :=
  Entails.of_eq (by
    rw [RatchetEncrypt1.split_ptsTo_word64 (base + 1552#64) (n := 96) hl,
      ptsTo_eq_words96 (base + 1552#64 + 8#64) (by simp [hl])]
    dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd])

private theorem ptsToUninit96_split_ab (base : BitVec 64) :
    ptsToUninit (base + 2912#64) 96 ⊢
      ptsToUninit (base + 2912#64) 16 ∗ ptsToUninit (base + 2928#64) 16 ∗
      ptsToUninit (base + 2944#64) 16 ∗ ptsToUninit (base + 2960#64) 16 ∗
      ptsToUninit (base + 2976#64) 16 ∗ ptsToUninit (base + 2992#64) 16 := by
  refine Entails.trans (u_split_ab base 2912 16 80 2928) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 2928 16 64 2944) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 2944 16 48 2960) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 2960 16 32 2976) (sepConj_mono_right _ ?_)
  exact u_split_ab base 2976 16 16 2992

private theorem ptsTo96_pack_enc_ab (base : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo (base + 2912#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE bs 0))) ∗
      ptsTo (base + 2928#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (base + 2944#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 32) 0))) ∗
      ptsTo (base + 2960#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 48) 0))) ∗
      ptsTo (base + 2976#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 64) 0))) ∗
      ptsTo (base + 2992#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 80) 0)))) ⊢
    Words96At (base + 2912#64) bs :=
  Entails.of_eq (by
    dsimp only [Words96At, Val.encodeLE, ptsToU128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd])

local instance rd_elimUninit_blk31 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 31 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 592, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk43 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 43 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w32 8#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 592, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk43 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 43 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.const .w32 8#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 592, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk27 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 27 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.const .w32 104#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 424, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk27 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 27 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.const .w32 104#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 424, [])] .w64 0 _ (by rfl) (by rfl)

/-! ## 5. `SessionStructure::clone` Stage 1a (`b14..b24 -> b25`) & Stage 1b (`b25..b30, b42..b43 -> b31`) -/

set_option maxHeartbeats 600000 in
private theorem dec_clone_stage1a_v5 {PoolHeap : Nat → Nat → SepProp}
    (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (_hab : RdHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (v19 v20 fp v21 v22 v23 : BitVec 64) (pa sa : Nat) (sd : ProtoSessionData) (Frame : SepProp)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1aPhys sd ≤ pa) (hsa : stage1aSlots sd ≤ sa)
    (hk : ∀ w19 o1 o2 o3,
      (ptsToU64 (ab 0 + 72#64) .full o3 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        RustVecU8Own m.Block (ab 0 + 344#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 368#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 392#64) .full sd.rootKey ∗
        ptsToU32 (ab 0 + 672#64) .full sd.sessionVersion ∗
        PoolHeap (pa - stage1aPhys sd) (sa - stage1aSlots sd) ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 25
        [.int .w64 w19, .int .w64 o1, .int .w64 fp,
         .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .int .w64 o2, .int .w64 v23,
         .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
         .int .w64 (BitVec.ofNat 64 sd.rootKey.length), .int .w64 (sd.sessionVersion.zeroExtend 64)]) :
    (ptsToUninit (ab 0 + 72#64) 8 ∗
      RustVecU8Own m.Block (ab 0 + 344#64) .full sd.localIdentityPublic ∗
      RustVecU8Own m.Block (ab 0 + 368#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own m.Block (ab 0 + 392#64) .full sd.rootKey ∗
      ptsToU32 (ab 0 + 672#64) .full sd.sessionVersion ∗ PoolHeap pa sa ∗ Frame) ⊢
    rdWpBlock pl ctx m pops sops ab retPost tailPost 14
      [.int .w64 v19, .int .w64 v20, .int .w64 fp, .int .w64 v21, .int .w64 v22, .int .w64 v23] := by
  rcases hcl_bnd with ⟨hm1, hm2, hm3, _⟩
  dsimp only [stage1aPhys, stage1aSlots] at hpa hsa
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - vecU8ClonePhysCost sd.localIdentityPublic
  let sa1 := sa - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic
  let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  -- Step 3: rootKey (b24 if len=0, b19+b20 if len!=0) -> b25
  have hstep3 : ∀ w19 o1 o2,
      (ptsToUninit (ab 0 + 72#64) 8 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 344#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 368#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 392#64) .full sd.rootKey ∗
        ptsToU32 (ab 0 + 672#64) .full sd.sessionVersion ∗ PoolHeap pa2 sa2 ∗ Frame) ⊢
      (if sd.rootKey.length = 0 then
        rdWpBlock pl ctx m pops sops ab retPost tailPost 24
          [.int .w64 w19, .int .w64 o1, .int .w64 fp,
           .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .int .w64 o2, .int .w64 v23,
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
           .int .w64 (BitVec.ofNat 64 sd.rootKey.length), .int .w64 (sd.sessionVersion.zeroExtend 64)]
       else
        rdWpBlock pl ctx m pops sops ab retPost tailPost 19
          [.int .w64 o1, .int .w64 fp,
           .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .int .w64 o2, .int .w64 v23,
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
           .int .w64 (BitVec.ofNat 64 sd.rootKey.length), .int .w64 (sd.sessionVersion.zeroExtend 64)]) := by
    intro w19 o1 o2
    have hp_end : pa2 - vecU8ClonePhysCost sd.rootKey = pa - stage1aPhys sd := by dsimp only [pa2, pa1, stage1aPhys]; omega
    have hs_end : sa2 - vecU8CloneSlotsCost sd.rootKey = sa - stage1aSlots sd := by dsimp only [sa2, sa1, stage1aSlots]; omega
    by_cases h30 : sd.rootKey.length = 0
    · simp only [h30, ↓reduceIte]
      have hnil := List.eq_nil_of_length_eq_zero h30
      have hp3 : pa2 = pa - stage1aPhys sd := by rw [← hp_end]; simp [vecU8ClonePhysCost, h30]
      have hs3 : sa2 = sa - stage1aSlots sd := by rw [← hs_end]; simp [vecU8CloneSlotsCost, h30]
      ipm enter as [hu72, hc1, hc2, hv1, hv2, hv3, hver, hph, hfr]
      v5_ipm_do prog_steps_block
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hp3, hs3]
      have hk' := hk w19 o1 o2 1#64
      simp only [h30] at hk' ⊢
      refine Entails.trans ?_ hk'
      have hc3 : emp ⊢ ClonedVecParts m.Block 1#64 sd.rootKey := hnil ▸ clonedVecParts_empty m.Block
      rw [← emp_sepConj (PoolHeap _ _)]; sep_rw [hc3]
      dsimp only [Val.encodeLE, ptsToU64]; sep_perm
    · simp only [h30, ↓reduceIte]
      ipm enter as [hu72, hc1, hc2, hv1, hv2, hv3, hver, hph, hfr]
      ipm have ⟨pure b3, pure hbnd3, h3buf, h3pts, h3back⟩ consuming [hv3] by
        unpack_rustVecU8_nonempty m.Block (ab 0 + 392#64) sd.rootKey h30
      ipm have h3buf consuming [h3buf] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 392) (b := 8) (c := 400) rfl] : ptsToU64 (ab 0 + 392#64 + 8#64) .full b3 = ptsToU64 (ab 0 + 400#64) .full b3)
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
      ipm intro _hemp
      v5_ipm_do (repeat prog_pure)
      obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hm3
        (by dsimp only [pa2, pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [h30, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa2, sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [h30, ↓reduceIte] at hsa ⊢; omega)
      rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa2 sa2), rdlAllocSpec, [hph] by
        ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
        ipm frame
      ipm intro o3
      ipm intro [pure ho3P, ho3U, ho3Blk, hph3]
      rcases ho3P with ⟨ho3Ne, _, ho3Bnd⟩
      rd_step_ops
      rw [beq_eq_false_iff_ne.mpr ho3Ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_store))
      have hlen3 : (BitVec.ofNat 64 sd.rootKey.length).toNat = sd.rootKey.length := ofNat64_toNat (by omega)
      rd_exec 2, 5, 3, 1, (memcpy_in_rd .full sd.rootKey hpl hctx), memcpyUninitSpec, [ho3U, h3pts] by
        ipm goal split left []; · ipm goal pure; exact ⟨hlen3.symm, ho3Bnd.2, by rw [hlen3]; exact hbnd3⟩
        ipm frame
      ipm intro _mr3
      ipm intro [ho3Pts, h3pts', pure _hmr3]
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm have hv3 consuming [h3buf, h3pts', h3back] by repack_ab_vec2 (a := 392) (b := 8) (c := 400) (ab 0) b3 sd.rootKey _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hlen3] at ho3Bnd ⊢
      have hp3 : pa2 - mallocPhysCost sd.rootKey.length = pa - stage1aPhys sd := by rw [← hp_end]; simp [vecU8ClonePhysCost, h30]
      have hs3 : sa2 - mallocSlotsCost sd.rootKey.length = sa - stage1aSlots sd := by rw [← hs_end]; simp [vecU8CloneSlotsCost, h30]
      rw [hp3, hs3]
      sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o3) h30 (by omega) ho3Ne ho3Bnd.2]
      refine Entails.trans ?_ (hk b3 o1 o2 o3)
      dsimp only [Val.encodeLE, ptsToU64]; sep_perm
  -- Step 2: remoteIdentityPublic (b23 if len=0, b17+b18 if len!=0) -> Step 3
  have hstep2 : ∀ (w19 o1 : BitVec 64) (u17 : Val),
      (ptsToUninit (ab 0 + 72#64) 8 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 344#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 368#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (ab 0 + 392#64) .full sd.rootKey ∗
        ptsToU32 (ab 0 + 672#64) .full sd.sessionVersion ∗ PoolHeap pa1 sa1 ∗ Frame) ⊢
      (if sd.remoteIdentityPublic.length = 0 then
        rdWpBlock pl ctx m pops sops ab retPost tailPost 23
          [.int .w64 w19, .int .w64 o1, .int .w64 fp,
           .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .int .w64 v23,
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .int .w64 (sd.sessionVersion.zeroExtend 64)]
       else
        rdWpBlock pl ctx m pops sops ab retPost tailPost 17
          [.int .w64 o1, .int .w64 fp,
           .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .int .w64 w19, .int .w64 v23,
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length), u17,
           .int .w64 (sd.sessionVersion.zeroExtend 64)]) := by
    intro w19 o1 u17
    by_cases h20 : sd.remoteIdentityPublic.length = 0
    · rw [ite_of_true h20]
      have hnil := List.eq_nil_of_length_eq_zero h20
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8ClonePhysCost, h20]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8CloneSlotsCost, h20]
      ipm enter as [hu72, hc1, hv1, hv2, hv3, hver, hph, hfr]
      ipm have [h3len, h3back] consuming [hv3] by peek_rustVecU8_len m.Block (ab 0 + 392#64) sd.rootKey
      ipm have h3len consuming [h3len] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 392) (b := 16) (c := 408) rfl] : ptsToU64 (ab 0 + 392#64 + 16#64) .full _ = ptsToU64 (ab 0 + 408#64) .full _)
      v5_ipm_do prog_steps_block
      ipm have hv3 consuming [h3len, h3back] by repack_ab_u64 (a := 392) (b := 16) (c := 408) (ab 0) _ _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      have hc2 : emp ⊢ ClonedVecParts m.Block 1#64 sd.remoteIdentityPublic := hnil ▸ clonedVecParts_empty m.Block
      rw [← hp2, ← hs2, ← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hc2]
      by_cases h30 : sd.rootKey.length = 0
      · have hb : (BitVec.ofNat 64 sd.rootKey.length != 0#64) = false := by simp [h30]
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h3 := hstep3 w19 o1 1#64; rw [ite_of_true h30] at h3
        refine Entails.trans ?_ h3; sep_perm
      · have hb : (BitVec.ofNat 64 sd.rootKey.length != 0#64) = true :=
          bne_iff_ne.mpr (fun hz => h30 ((ofNat64_eq_zero_iff (n := sd.rootKey.length) (by omega)).mp (beq_iff_eq.mpr hz)))
        rw [hb]; simp only [↓reduceIte]
        have h3 := hstep3 w19 o1 1#64; rw [ite_of_false h30] at h3
        refine Entails.trans ?_ h3; sep_perm
    · rw [ite_of_false h20]
      ipm enter as [hu72, hc1, hv1, hv2, hv3, hver, hph, hfr]
      ipm have ⟨pure b2, pure hbnd2, h2buf, h2pts, h2back⟩ consuming [hv2] by
        unpack_rustVecU8_nonempty m.Block (ab 0 + 368#64) sd.remoteIdentityPublic h20
      ipm have h2buf consuming [h2buf] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 368) (b := 8) (c := 376) rfl] : ptsToU64 (ab 0 + 368#64 + 8#64) .full b2 = ptsToU64 (ab 0 + 376#64) .full b2)
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
      ipm intro _hemp
      v5_ipm_do (repeat prog_pure)
      obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hm2
        (by dsimp only [pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [h20, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [h20, ↓reduceIte] at hsa ⊢; omega)
      rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa1 sa1), rdlAllocSpec, [hph] by
        ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
        ipm frame
      ipm intro o2
      ipm intro [pure ho2P, ho2U, ho2Blk, hph2]
      rcases ho2P with ⟨ho2Ne, _, ho2Bnd⟩
      rd_step_ops
      rw [beq_eq_false_iff_ne.mpr ho2Ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; repeat prog_pure)
      have hlen2 : (BitVec.ofNat 64 sd.remoteIdentityPublic.length).toNat = sd.remoteIdentityPublic.length := ofNat64_toNat (by omega)
      rd_exec 2, 5, 3, 1, (memcpy_in_rd .full sd.remoteIdentityPublic hpl hctx), memcpyUninitSpec, [ho2U, h2pts] by
        ipm goal split left []; · ipm goal pure; exact ⟨hlen2.symm, ho2Bnd.2, by rw [hlen2]; exact hbnd2⟩
        ipm frame
      ipm intro _mr2
      ipm intro [ho2Pts, h2pts', pure _hmr2]
      ipm have [h3len, h3back] consuming [hv3] by peek_rustVecU8_len m.Block (ab 0 + 392#64) sd.rootKey
      ipm have h3len consuming [h3len] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 392) (b := 16) (c := 408) rfl] : ptsToU64 (ab 0 + 392#64 + 16#64) .full _ = ptsToU64 (ab 0 + 408#64) .full _)
      rd_step_ops
      ipm have hv3 consuming [h3len, h3back] by repack_ab_u64 (a := 392) (b := 16) (c := 408) (ab 0) _ _
      ipm have hv2 consuming [h2buf, h2pts', h2back] by repack_ab_vec2 (a := 368) (b := 8) (c := 376) (ab 0) b2 sd.remoteIdentityPublic _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hlen2] at ho2Bnd ⊢
      sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o2) h20 (by omega) ho2Ne ho2Bnd.2]
      have hp2 : pa1 - mallocPhysCost sd.remoteIdentityPublic.length = pa2 := by simp [pa2, vecU8ClonePhysCost, h20]
      have hs2 : sa1 - mallocSlotsCost sd.remoteIdentityPublic.length = sa2 := by simp [sa2, vecU8CloneSlotsCost, h20]
      rw [hp2, hs2]
      by_cases h30 : sd.rootKey.length = 0
      · have hb : (BitVec.ofNat 64 sd.rootKey.length == 0#64) = true := by simp [h30]
        rw [hb]; simp only [↓reduceIte]
        have h3 := hstep3 b2 o1 o2; rw [ite_of_true h30] at h3
        refine Entails.trans ?_ h3; sep_perm
      · have hb : (BitVec.ofNat 64 sd.rootKey.length == 0#64) = false :=
          Bool.eq_false_iff.mpr (fun hz => h30 ((ofNat64_eq_zero_iff (n := sd.rootKey.length) (by omega)).mp hz))
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h3 := hstep3 b2 o1 o2; rw [ite_of_false h30] at h3
        refine Entails.trans ?_ h3; sep_perm
  -- Step 1: localIdentityPublic (b14 -> b22 if len=0, b15+b16 if len!=0) -> Step 2
  by_cases h10 : sd.localIdentityPublic.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h10
    have hp1 : pa1 = pa := by simp [pa1, vecU8ClonePhysCost, h10]
    have hs1 : sa1 = sa := by simp [sa1, vecU8CloneSlotsCost, h10]
    ipm enter as [hu72, hv1, hv2, hv3, hver, hph, hfr]
    ipm have [h1len, h1back] consuming [hv1] by peek_rustVecU8_len m.Block (ab 0 + 344#64) sd.localIdentityPublic
    ipm have h1len consuming [h1len] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 344) (b := 16) (c := 360) rfl] : ptsToU64 (ab 0 + 344#64 + 16#64) .full _ = ptsToU64 (ab 0 + 360#64) .full _)
    v5_ipm_do prog_steps_block
    have hb1 : (BitVec.ofNat 64 sd.localIdentityPublic.length == 0#64) = true := by simp [h10]
    rw [hb1]; simp only [↓reduceIte]
    ipm have [h2len, h2back] consuming [hv2] by peek_rustVecU8_len m.Block (ab 0 + 368#64) sd.remoteIdentityPublic
    ipm have h2len consuming [h2len] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 368) (b := 16) (c := 384) rfl] : ptsToU64 (ab 0 + 368#64 + 16#64) .full _ = ptsToU64 (ab 0 + 384#64) .full _)
    v5_ipm_do prog_steps_block
    ipm have hv1 consuming [h1len, h1back] by repack_ab_u64 (a := 344) (b := 16) (c := 360) (ab 0) _ _
    ipm have hv2 consuming [h2len, h2back] by repack_ab_u64 (a := 368) (b := 16) (c := 384) (ab 0) _ _
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    have hc1 : emp ⊢ ClonedVecParts m.Block 1#64 sd.localIdentityPublic := hnil ▸ clonedVecParts_empty m.Block
    rw [← hp1, ← hs1, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc1]
    by_cases h20 : sd.remoteIdentityPublic.length = 0
    · have hb2 : (BitVec.ofNat 64 sd.remoteIdentityPublic.length != 0#64) = false := by simp [h20]
      rw [hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := hstep2 v19 1#64 (.int .w64 0#64); rw [ite_of_true h20] at h2
      refine Entails.trans ?_ h2; sep_perm
    · have hb2 : (BitVec.ofNat 64 sd.remoteIdentityPublic.length != 0#64) = true :=
        bne_iff_ne.mpr (fun hz => h20 ((ofNat64_eq_zero_iff (n := sd.remoteIdentityPublic.length) (by omega)).mp (beq_iff_eq.mpr hz)))
      rw [hb2]; simp only [↓reduceIte]
      have h2 := hstep2 v22 1#64 ‹Val›; rw [ite_of_false h20] at h2
      refine Entails.trans ?_ h2; sep_perm
  · ipm enter as [hu72, hv1, hv2, hv3, hver, hph, hfr]
    ipm have ⟨pure b1, pure hbnd1, h1buf, h1len, h1pts, h1back⟩ consuming [hv1] by
      unpack_rustVecU8_full m.Block (ab 0 + 344#64) sd.localIdentityPublic h10
    ipm have h1buf consuming [h1buf] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 344) (b := 8) (c := 352) rfl] : ptsToU64 (ab 0 + 344#64 + 8#64) .full b1 = ptsToU64 (ab 0 + 352#64) .full b1)
    ipm have h1len consuming [h1len] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 344) (b := 16) (c := 360) rfl] : ptsToU64 (ab 0 + 344#64 + 16#64) .full _ = ptsToU64 (ab 0 + 360#64) .full _)
    v5_ipm_do prog_steps_block
    have hb1 : (BitVec.ofNat 64 sd.localIdentityPublic.length == 0#64) = false :=
      Bool.eq_false_iff.mpr (fun hz => h10 ((ofNat64_eq_zero_iff (n := sd.localIdentityPublic.length) (by omega)).mp hz))
    rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
    ipm intro _hemp
    v5_ipm_do (repeat prog_pure)
    obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hm1
      (by dsimp only [vecU8ClonePhysCost] at hpa; simp only [h10, ↓reduceIte] at hpa; omega)
      (by dsimp only [vecU8CloneSlotsCost] at hsa; simp only [h10, ↓reduceIte] at hsa; omega)
    rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa sa), rdlAllocSpec, [hph] by
      ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
      ipm frame
    ipm intro o1
    ipm intro [pure ho1P, ho1U, ho1Blk, hph1]
    rcases ho1P with ⟨ho1Ne, _, ho1Bnd⟩
    rd_step_ops
    rw [beq_eq_false_iff_ne.mpr ho1Ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    have hlen1 : (BitVec.ofNat 64 sd.localIdentityPublic.length).toNat = sd.localIdentityPublic.length := ofNat64_toNat (by omega)
    rd_exec 2, 5, 3, 1, (memcpy_in_rd .full sd.localIdentityPublic hpl hctx), memcpyUninitSpec, [ho1U, h1pts] by
      ipm goal split left []; · ipm goal pure; exact ⟨hlen1.symm, ho1Bnd.2, by rw [hlen1]; exact hbnd1⟩
      ipm frame
    ipm intro _mr1
    ipm intro [ho1Pts, h1pts', pure _hmr1]
    ipm have [h2len, h2back] consuming [hv2] by peek_rustVecU8_len m.Block (ab 0 + 368#64) sd.remoteIdentityPublic
    ipm have h2len consuming [h2len] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 368) (b := 16) (c := 384) rfl] : ptsToU64 (ab 0 + 368#64 + 16#64) .full _ = ptsToU64 (ab 0 + 384#64) .full _)
    rd_step_ops
    ipm have hv2 consuming [h2len, h2back] by repack_ab_u64 (a := 368) (b := 16) (c := 384) (ab 0) _ _
    ipm have hv1 consuming [h1buf, h1len, h1pts', h1back] by
      repack_ab_vec3 (a := 344) (b1 := 8) (c1 := 352) (b2 := 16) (c2 := 360) (ab 0) b1 _ sd.localIdentityPublic _
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hlen1] at ho1Bnd ⊢
    sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o1) h10 (by omega) ho1Ne ho1Bnd.2]
    have hp1 : pa - mallocPhysCost sd.localIdentityPublic.length = pa1 := by simp [pa1, vecU8ClonePhysCost, h10]
    have hs1 : sa - mallocSlotsCost sd.localIdentityPublic.length = sa1 := by simp [sa1, vecU8CloneSlotsCost, h10]
    rw [hp1, hs1]
    by_cases h20 : sd.remoteIdentityPublic.length = 0
    · have hb2 : (BitVec.ofNat 64 sd.remoteIdentityPublic.length == 0#64) = true := by simp [h20]
      rw [hb2]; simp only [↓reduceIte]
      have h2 := hstep2 b1 o1 (.int .w64 0#64); rw [ite_of_true h20] at h2
      refine Entails.trans ?_ h2; sep_perm
    · have hb2 : (BitVec.ofNat 64 sd.remoteIdentityPublic.length == 0#64) = false :=
        Bool.eq_false_iff.mpr (fun hz => h20 ((ofNat64_eq_zero_iff (n := sd.remoteIdentityPublic.length) (by omega)).mp hz))
      rw [hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := hstep2 v22 o1 ‹Val›; rw [ite_of_false h20] at h2
      refine Entails.trans ?_ h2; sep_perm

local instance rd_elimUninit_blk48 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 48 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 2944, [])] .w128 0 _ (by rfl) (by rfl)

private theorem optProtoChain_peek_none (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    OptProtoChainOwn block p .full none ⊢
      ptsToU64 p .full vecNoneNicheWord ∗ (ptsToU64 p .full vecNoneNicheWord -∗ OptProtoChainOwn block p .full none) := by
  dsimp only [OptProtoChainOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 p .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem unpack_vecProtoChain_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (chs : List ProtoChainData) (hne0 : chs.length ≠ 0) :
    VecProtoChainOwn block p .full chs ⊢
      ∃ₛ buf : BitVec 64, ⌜buf.toNat + 104 * chs.length ≤ 2 ^ 64 ∧ chs.length < 2 ^ 63 ∧ 104 * chs.length < 2 ^ 63⌝ ∗
        ptsToU64 (p + 8#64) .full buf ∗ ProtoChainSliceOwn block buf .full chs ∗
        ((ptsToU64 (p + 8#64) .full buf ∗ ProtoChainSliceOwn block buf .full chs) -∗ VecProtoChainOwn block p .full chs) := by
  conv_lhs => unfold VecProtoChainOwn
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, h104, hne, hal8, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨by omega, by omega, by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 8#64) .full buf ∗ _)
    (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ProtoChainSliceOwn block buf .full chs ∗ _)
      (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hp24, hle, hc63, h104, hne, hal8, hbnd⟩, emp_sepConj]; simp only [hcap_ne, ↓reduceIte]; sep_perm

private theorem pack_vecProtoChain_empty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      VecProtoChainOwn block p .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hp, by decide, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, List.length_nil, sepConj_emp]; sep_perm

private theorem pack_vecProtoChain_nonempty (block : BitVec 64 → Nat → SepProp) (p buf : BitVec 64)
    (chs : List ProtoChainData) (hp : p.toNat + 24 ≤ 2 ^ 64) (hne0 : chs.length ≠ 0)
    (hlen63 : chs.length < 2 ^ 63) (h104 : 104 * chs.length < 2 ^ 63) (hbufNe : buf ≠ 0#64)
    (hbufAl8 : buf.toNat % 8 = 0) (hbufBnd : buf.toNat + 104 * chs.length ≤ 2 ^ 64) :
    (ProtoChainSliceOwn block buf .full chs ∗ block buf (104 * chs.length) ∗
      (ptsToU64 p .full (BitVec.ofNat 64 chs.length) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length))) ⊢
      VecProtoChainOwn block p .full chs := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ chs.length); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hp, Nat.le_refl _, hlen63, h104, hbufNe, hbufAl8, hbufBnd⟩, emp_sepConj]
  simp only [hne0, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]; sep_perm

private theorem optProtoChain_none_wand (block : BitVec 64 → Nat → SepProp) (dst : BitVec 64)
    (hdst : dst.toNat + 104 ≤ 2 ^ 64) (tail96 : List (BitVec 8)) (htl : tail96.length = 96) :
    emp ⊢ ((ptsToU64 dst .full vecNoneNicheWord ∗ Words96At (dst + 8#64) tail96) -∗
      OptProtoChainOwn block dst .full none) := by
  refine sepImp_intro ?_; rw [emp_sepConj, ← ptsTo_eq_words96 (dst + 8#64) htl]
  dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ tail96)
  rw [pure_eq_emp ⟨hdst, htl⟩, emp_sepConj]; sep_perm

private theorem optProtoChain_some_wand (block : BitVec 64 → Nat → SepProp) (dst : BitVec 64)
    (ch : ProtoChainData) (raw104 : List (BitVec 8)) (hraw : raw104.length = 104) :
    (ptsTo dst .full raw104 -∗ ProtoChainOwn block dst .full ch) ⊢
      ((ptsToU64 dst .full (word64OfBytesLE raw104 0) ∗ Words96At (dst + 8#64) (raw104.drop 8)) -∗
        OptProtoChainOwn block dst .full (some ch)) := by
  refine sepImp_intro ?_; dsimp only [OptProtoChainOwn]
  rw [← ptsTo_eq_words96 (dst + 8#64) (by simp [hraw]), ← RatchetEncrypt1.split_ptsTo_word64 dst (n := 96) hraw]
  exact sepImp_mp _ _

set_option maxHeartbeats 800000 in
private theorem dec_clone_stage1b_v5 {PoolHeap : Nat → Nat → SepProp}
    (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (_hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (w19 o1 fp o2 : BitVec 64) (pa sa : Nat) (sd : ProtoSessionData) (Frame : SepProp)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1bPhys sd ≤ pa) (hsa : stage1bSlots sd ≤ sa)
    (hk : ∀ (p0 p2 scW0 rcOut : BitVec 64) (scTail96 : List (BitVec 8)),
      scTail96.length = 96 →
      (ptsToU64 (ab 0 + 64#64) .full scW0 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗
        ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
        OptProtoChainOwn m.Block (ab 0 + 488#64) .full sd.senderChain ∗
        VecProtoChainOwn m.Block (ab 0 + 416#64) .full sd.receiverChains ∗
        ptsToU32 (ab 0 + 676#64) .full sd.previousCounter ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        PoolHeap (pa - stage1bPhys sd) (sa - stage1bSlots sd) ∗ Frame) ⊢
      (if sd.pendingPreKey = none then
        rdWpBlock pl ctx m pops sops ab retPost tailPost 44
          [.int .w64 p0, .int .w64 fp, .int .w64 p2,
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut]
       else
        rdWpBlock pl ctx m pops sops ab retPost tailPost 32
          [.int .w64 p0, .int .w64 fp, .int .w64 p2,
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut])) :
    (ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 84#64) 4 ∗
      ptsToUninit (ab 0 + 96#64) 8 ∗
      ptsToUninit (ab 0 + 128#64) 8 ∗
      ptsToUninit (ab 0 + 168#64) 8 ∗
      ptsToUninit (ab 0 + 176#64) 8 ∗
      ptsToUninit (ab 0 + 1552#64) 104 ∗
      ptsToUninit (ab 0 + 2912#64) 96 ∗
      OptProtoChainOwn m.Block (ab 0 + 488#64) .full sd.senderChain ∗
      VecProtoChainOwn m.Block (ab 0 + 416#64) .full sd.receiverChains ∗
      ptsToU32 (ab 0 + 676#64) .full sd.previousCounter ∗
      OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
      PoolHeap pa sa ∗ Frame) ⊢
    rdWpBlock pl ctx m pops sops ab retPost tailPost 25
      [.int .w64 w19, .int .w64 o1, .int .w64 fp,
       .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .int .w64 o2, .int .w64 (ab 0 + 1552#64),
       .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
       .int .w64 (BitVec.ofNat 64 sd.rootKey.length), .int .w64 (sd.sessionVersion.zeroExtend 64)] := by
  rcases hcl_bnd with ⟨_, _, _, hsc_bnd, hrc_len_bnd, hrc_elem_bnd, _⟩
  dsimp only [stage1bPhys, stage1bSlots] at hpa hsa
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - amortizedOptChainClonePhys sd.senderChain
  let sa1 := sa - amortizedOptChainCloneSlots sd.senderChain
  have h3336_bnd : (ab 0 + 3336#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab 3336 24
  have h3408_bnd : (ab 0 + 3408#64).toNat + 104 ≤ 2 ^ 64 := ab0_bound hab 3408 104
  -- Common tail from b43 (receiverChains = []) or b27 (receiverChains ≠ []) -> b32/b44
  have hrc_tail : ∀ (scW0 : BitVec 64) (scTail96 : List (BitVec 8)), scTail96.length = 96 →
      (ptsToU64 (ab 0 + 64#64) .full scW0 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗
        ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        OptProtoChainOwn m.Block (ab 0 + 488#64) .full sd.senderChain ∗
        VecProtoChainOwn m.Block (ab 0 + 416#64) .full sd.receiverChains ∗
        ptsToU32 (ab 0 + 676#64) .full sd.previousCounter ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        PoolHeap pa1 sa1 ∗ Frame) ⊢
      (if sd.receiverChains.length = 0 then
        rdWpBlock pl ctx m pops sops ab retPost tailPost 43
          [.int .w64 w19, .int .w64 o1, .int .w64 fp, .int .w64 o2, .int .w64 (ab 0 + 1552#64),
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length), .int .w64 (sd.sessionVersion.zeroExtend 64)]
       else
        rdWpBlock pl ctx m pops sops ab retPost tailPost 27
          [.int .w64 o1, .int .w64 fp, .int .w64 (ab 0 + 1552#64),
           .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length), .int .w64 (sd.sessionVersion.zeroExtend 64)]) := by
    intro scW0 scTail96 hscLen
    have hp_end : pa1 - amortizedVecChainClonePhys sd.receiverChains = pa - stage1bPhys sd := by
      dsimp only [pa1, stage1bPhys]; omega
    have hs_end : sa1 - amortizedVecChainCloneSlots sd.receiverChains = sa - stage1bSlots sd := by
      dsimp only [sa1, stage1bSlots]; omega
    by_cases hrc0 : sd.receiverChains.length = 0
    · rw [ite_of_true hrc0]
      have hnil := List.eq_nil_of_length_eq_zero hrc0
      have hp_eq : pa1 = pa - stage1bPhys sd := by rw [← hp_end]; simp [amortizedVecChainClonePhys, hnil]
      have hs_eq : sa1 = sa - stage1bSlots sd := by rw [← hs_end]; simp [amortizedVecChainCloneSlots, hnil]
      ipm enter as [h64, h84, h96, h128, h168, h176, h1552, h2912, hscW, hscSrc, hrcSrc, hprev, hppk, hph, hfr]
      ipm have ⟨pure pw0, pure hpw0, hpwPts, hpwBack⟩ consuming [hppk] by
        optPpk_peek m.Block (ab 0 + 592#64) sd.pendingPreKey
      v5_ipm_do prog_steps_block
      ipm have hppk consuming [hpwPts, hpwBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 592#64) .full pw0) _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hp_eq, hs_eq]
      have hrcW : emp ⊢ ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full 8#64 ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) := by
        rw [hnil]; simp only [List.length_nil]
        refine sepImp_intro ?_; rw [emp_sepConj]
        refine Entails.trans ?_ (pack_vecProtoChain_empty m.Block (ab 0 + 3336#64) h3336_bnd)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      rw [← emp_sepConj (PoolHeap _ _)]; sep_rw [hrcW]
      by_cases hppk0 : sd.pendingPreKey = none
      · have hpw : (pw0 + 1#64 == 0#64) = true := beq_iff_eq.mpr (hpw0.mpr hppk0)
        rw [hpw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hk' := hk w19 (ab 0 + 1552#64) scW0 8#64 scTail96 hscLen
        rw [ite_of_true hppk0] at hk'
        refine Entails.trans ?_ hk'; sep_perm
      · have hpw : (pw0 + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (fun hz => hppk0 (hpw0.mp hz))
        rw [hpw]; simp only [Bool.not_false, ↓reduceIte]
        have hk' := hk o1 o2 scW0 8#64 scTail96 hscLen
        rw [ite_of_false hppk0] at hk'
        refine Entails.trans ?_ hk'; sep_perm
    · rw [ite_of_false hrc0]
      ipm enter as [h64, h84, h96, h128, h168, h176, h1552, h2912, hscW, hscSrc, hrcSrc, hprev, hppk, hph, hfr]
      ipm have ⟨pure srcBuf, pure hsrcP, hrcBuf, hrcSlice, hrcBack⟩ consuming [hrcSrc] by
        unpack_vecProtoChain_nonempty m.Block (ab 0 + 416#64) sd.receiverChains hrc0
      rcases hsrcP with ⟨hsrcBnd, hrcLt63, hrc104⟩
      ipm have hrcBuf consuming [hrcBuf] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 8) (c := 424) rfl] : ptsToU64 (ab 0 + 416#64 + 8#64) .full srcBuf = ptsToU64 (ab 0 + 424#64) .full srcBuf)
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
      ipm intro _hemp
      v5_ipm_do (repeat prog_pure)
      have htot_eq : BitVec.ofNat 64 sd.receiverChains.length * 104#64 = BitVec.ofNat 64 (104 * sd.receiverChains.length) := by
        rw [BitVec.mul_comm, ← BitVec.ofNat_mul]
      have htot_toNat : (BitVec.ofNat 64 sd.receiverChains.length * 104#64).toNat = 104 * sd.receiverChains.length := by
        rw [htot_eq, ofNat64_toNat (by omega)]
      have hpa_rc : mallocPhysCost (104 * sd.receiverChains.length) + amortizedChainSliceClonePhys sd.receiverChains ≤ pa1 := by
        dsimp only [pa1, amortizedVecChainClonePhys] at hpa ⊢; simp only [hrc0, ↓reduceIte] at hpa ⊢; omega
      have hsa_rc : mallocSlotsCost (104 * sd.receiverChains.length) + amortizedChainSliceCloneSlots sd.receiverChains ≤ sa1 := by
        dsimp only [sa1, amortizedVecChainCloneSlots] at hsa ⊢; simp only [hrc0, ↓reduceIte] at hsa ⊢; omega
      have h8_le : (8#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 sd.receiverChains.length * 104#64).toNat := by
        rw [htot_toNat]; change 8 ≤ _; omega
      rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa1 sa1), rdlAllocSpec, [hph] by
        ipm goal split left []; · ipm goal pure; exact ⟨by rw [htot_toNat]; omega, by rw [htot_toNat]; omega,
          by decide, h8_le, by rw [htot_toNat]; omega, by rw [htot_toNat]; omega⟩
        ipm frame
      ipm intro rcOut
      ipm intro [pure hrcOutP, hrcU, hrcBlk, hph2]
      rcases hrcOutP with ⟨hrcNe, hrcAl16, hrcBnd⟩
      rd_step_ops
      rw [beq_eq_false_iff_ne.mpr hrcNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [htot_toNat] at hrcBnd ⊢
      rw [htot_eq]
      refine Entails.trans ?_
        (dec_clone_receiver_loop_v5 hpool hab retPost tailPost
          rcOut (BitVec.ofNat 64 sd.localIdentityPublic.length)
          (BitVec.ofNat 64 sd.receiverChains.length) (sd.sessionVersion.zeroExtend 64)
          sd.receiverChains 0 (104 * sd.receiverChains.length)
          (pa1 - mallocPhysCost (104 * sd.receiverChains.length))
          (sa1 - mallocSlotsCost (104 * sd.receiverChains.length))
          srcBuf fp srcBuf (ab 0 + 1552#64)
          (ptsToU64 (ab 0 + 64#64) .full scW0 ∗
            ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
            ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
            ptsToU64 (ab 0 + 128#64) .full o2 ∗
            ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
            ptsToU64 (ab 0 + 176#64) .full o1 ∗
            Words96At (ab 0 + 2912#64) scTail96 ∗
            ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
              OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
            OptProtoChainOwn m.Block (ab 0 + 488#64) .full sd.senderChain ∗
            ptsToU64 (ab 0 + 424#64) .full srcBuf ∗
            ((ptsToU64 (ab 0 + 416#64 + 8#64) .full srcBuf ∗ ProtoChainSliceOwn m.Block srcBuf .full sd.receiverChains) -∗
              VecProtoChainOwn m.Block (ab 0 + 416#64) .full sd.receiverChains) ∗
            m.Block rcOut (104 * sd.receiverChains.length) ∗
            ptsToU32 (ab 0 + 676#64) .full sd.previousCounter ∗
            OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗ Frame)
          (by omega) (by omega) (by omega) hrcBnd.2 hrc_elem_bnd (by omega) (by omega)
          (fun w19' w20' w22' w23' => by
            ipm enter as [h1552, hdstSlice, hsrcSlice, hph3, hfrL]
            ipm have [h64, h84, h96, h128, h168, h176, h2912, hscW, hscSrc, hrcBuf, hrcBack, hrcBlk, hprev, hppk, hfr]
              consuming [hfrL] by Entails.rfl
            ipm have ⟨pure pw0, pure hpw0, hpwPts, hpwBack⟩ consuming [hppk] by
              optPpk_peek m.Block (ab 0 + 592#64) sd.pendingPreKey
            v5_ipm_do prog_steps_block
            ipm have hppk consuming [hpwPts, hpwBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 592#64) .full pw0) _
            ipm have hrcSrc consuming [hrcBuf, hsrcSlice, hrcBack] by
              (by rw [← ab_add (ab 0) (a := 416) (b := 8) (c := 424) rfl, ← sepConj_assoc]
                  exact sepImp_mp_swap (ptsToU64 (ab 0 + 416#64 + 8#64) .full srcBuf ∗ ProtoChainSliceOwn m.Block srcBuf .full sd.receiverChains) _ :
                (ptsToU64 (ab 0 + 424#64) .full srcBuf ∗ ProtoChainSliceOwn m.Block srcBuf .full sd.receiverChains ∗
                  ((ptsToU64 (ab 0 + 416#64 + 8#64) .full srcBuf ∗ ProtoChainSliceOwn m.Block srcBuf .full sd.receiverChains) -∗
                    VecProtoChainOwn m.Block (ab 0 + 416#64) .full sd.receiverChains)) ⊢
                  VecProtoChainOwn m.Block (ab 0 + 416#64) .full sd.receiverChains)
            ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
            have hp_eq : pa1 - mallocPhysCost (104 * sd.receiverChains.length) - amortizedChainSliceClonePhys sd.receiverChains = pa - stage1bPhys sd := by
              rw [← hp_end]; simp [amortizedVecChainClonePhys, hrc0]; omega
            have hs_eq : sa1 - mallocSlotsCost (104 * sd.receiverChains.length) - amortizedChainSliceCloneSlots sd.receiverChains = sa - stage1bSlots sd := by
              rw [← hs_end]; simp [amortizedVecChainCloneSlots, hrc0]; omega
            rw [hp_eq, hs_eq, show rcOut + BitVec.ofNat 64 0 = rcOut from BitVec.add_zero rcOut]
            have hrcW : (ProtoChainSliceOwn m.Block rcOut .full sd.receiverChains ∗ m.Block rcOut (104 * sd.receiverChains.length)) ⊢
                ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
                  ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
                  ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
                  VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) := by
              refine sepImp_intro ?_
              refine Entails.trans ?_ (pack_vecProtoChain_nonempty m.Block (ab 0 + 3336#64) rcOut sd.receiverChains h3336_bnd hrc0 hrcLt63 hrc104 hrcNe (by omega) hrcBnd.2)
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
            sep_rw [hrcW]
            by_cases hppk0 : sd.pendingPreKey = none
            · have hpw : (pw0 + 1#64 == 0#64) = true := beq_iff_eq.mpr (hpw0.mpr hppk0)
              rw [hpw]; simp only [↓reduceIte]
              have hk' := hk w19' w23' scW0 rcOut scTail96 hscLen
              rw [ite_of_true hppk0] at hk'
              refine Entails.trans ?_ hk'; sep_perm
            · have hpw : (pw0 + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (fun hz => hppk0 (hpw0.mp hz))
              rw [hpw]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hk' := hk w20' w22' scW0 rcOut scTail96 hscLen
              rw [ite_of_false hppk0] at hk'
              refine Entails.trans ?_ hk'; sep_perm))
      rw [show rcOut + BitVec.ofNat 64 0 = rcOut from BitVec.add_zero rcOut]; sep_perm
  -- Main dispatch on sd.senderChain at b25 -> b42 (none) or b26 (some)
  cases hsc : sd.senderChain with
  | none =>
    have hp1 : pa1 = pa := by simp [pa1, amortizedOptChainClonePhys, hsc]
    have hs1 : sa1 = sa := by simp [sa1, amortizedOptChainCloneSlots, hsc]
    ipm enter as [hu64, hu84, hu96, hu128, hu168, hu176, hu1552, hu2912, hscSrc, hrcSrc, hprev, hppk, hph, hfr]
    ipm have [hscW0, hscBack] consuming [hscSrc] by optProtoChain_peek_none m.Block (ab 0 + 488#64)
    v5_ipm_do prog_steps_block
    have hnone_cmp : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
    rw [hnone_cmp]; simp only [↓reduceIte]
    ipm have [hrcLen, hrcBack] consuming [hrcSrc] by peek_vecProtoChain_len m.Block (ab 0 + 416#64) sd.receiverChains
    ipm have hrcLen consuming [hrcLen] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 16) (c := 432) rfl] : ptsToU64 (ab 0 + 416#64 + 16#64) .full _ = ptsToU64 (ab 0 + 432#64) .full _)
    ipm have hu176 consuming [hu176] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 168) (b := 8) (c := 176) rfl] : ptsToUninit (ab 0 + 176#64) 8 = ptsToUninit (ab 0 + 168#64 + 8#64) 8)
    v5_ipm_do prog_steps_block
    ipm have hscSrc consuming [hscW0, hscBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 488#64) .full vecNoneNicheWord) _
    ipm have hrcSrc consuming [hrcLen, hrcBack] by repack_ab_u64 (a := 416) (b := 16) (c := 432) (ab 0) _ _
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [← hp1, ← hs1, ab_add (ab 0) (a := 168) (b := 8) (c := 176) rfl]
    by_cases hrc0 : sd.receiverChains.length = 0
    · have hrc_cmp : (BitVec.ofNat 64 sd.receiverChains.length != 0#64) = false := by simp [hrc0]
      rw [hrc_cmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (rd_materialize_post (ab 0 + 2912#64) 96)
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 2912#64) 96 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun scTail96 => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun htl => sepImp_intro ?_))))
      have ht := hrc_tail vecNoneNicheWord scTail96 htl; rw [ite_of_true hrc0] at ht
      refine Entails.trans ?_ ht
      rw [ptsTo_eq_words96 (ab 0 + 2912#64) htl]
      have hw := optProtoChain_none_wand m.Block (ab 0 + 3408#64) h3408_bnd scTail96 htl
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw
      rw [← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hw]
      dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hsc]; sep_perm
    · have hrc_cmp : (BitVec.ofNat 64 sd.receiverChains.length != 0#64) = true :=
        bne_iff_ne.mpr (fun hz => hrc0 ((ofNat64_eq_zero_iff (n := sd.receiverChains.length) (by omega)).mp (beq_iff_eq.mpr hz)))
      rw [hrc_cmp]; simp only [↓reduceIte]
      refine Entails.trans ?_ (rd_materialize_post (ab 0 + 2912#64) 96)
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 2912#64) 96 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun scTail96 => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun htl => sepImp_intro ?_))))
      have ht := hrc_tail vecNoneNicheWord scTail96 htl; rw [ite_of_false hrc0] at ht
      refine Entails.trans ?_ ht
      rw [ptsTo_eq_words96 (ab 0 + 2912#64) htl]
      have hw := optProtoChain_none_wand m.Block (ab 0 + 3408#64) h3408_bnd scTail96 htl
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw
      rw [← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hw]
      dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hsc]; sep_perm
  | some sc =>
    dsimp only [OptProtoChainOwn] at ⊢
    have hsc_bnd' : ProtoChainCloneBounded sc := by simpa only [hsc] using hsc_bnd
    ipm enter as [hu64, hu84, hu96, hu128, hu168, hu176, hu1552, hu2912, hscSrc, hrcSrc, hprev, hppk, hph, hfr]
    ipm have ⟨pure cap, pure hcap63, hscW0, hscBack⟩ consuming [hscSrc] by
      protoChain_peek_cap m.Block (ab 0 + 488#64) sc
    v5_ipm_do prog_steps_block
    have hsome_cmp : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (cap_add_one_ne_zero hcap63)
    rw [hsome_cmp]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have hscSrc consuming [hscW0, hscBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 488#64) .full (BitVec.ofNat 64 cap)) _
    v5_ipm_do (prog_enter; repeat prog_pure)
    have h192_296 : ab 0 + 192#64 + 296#64 = ab 0 + 488#64 := ab_add (ab 0) (a := 192) (b := 296) (c := 488) rfl
    have h1552_bnd : (ab 0 + 1552#64).toNat + 104 ≤ 2 ^ 64 := ab0_bound hab 1552 104
    have hpa_sc : amortizedProtoChainClonePhys sc ≤ pa := by
      dsimp only [amortizedOptChainClonePhys] at hpa; simp only [hsc] at hpa; omega
    have hsa_sc : amortizedProtoChainCloneSlots sc ≤ sa := by
      dsimp only [amortizedOptChainCloneSlots] at hsa; simp only [hsc] at hsa; omega
    rd_exec 7, 7, 2, 1, (hpool.chain_clone_ok m.Block (ab 0 + 1552#64) (ab 0 + 488#64) .full sc pa sa),
      amortizedChainCloneSpec, [hu1552, hscSrc, hph] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, by bv_omega, h1552_bnd, hsc_bnd', hpa_sc, hsa_sc⟩
      ipm frame
    ipm intro _r7
    ipm intro [hchOut, hscSrc', hph1]
    ipm have ⟨pure raw104, pure hraw104, hrawPts, hrawBack⟩ consuming [hchOut] by
      reloc_protoChain m.Block .full sc (ab 0 + 1552#64) (ab 0 + 3408#64) h3408_bnd
    ipm have [hw0, hw1, hw2, hw3, hw4, hw5, hw6] consuming [hrawPts] by ptsTo104_split_sc (ab 0) hraw104
    ipm have [hd0, hd1, hd2, hd3, hd4, hd5] consuming [hu2912] by ptsToUninit96_split_ab (ab 0)
    ipm have [hrcLen, hrcBack] consuming [hrcSrc] by peek_vecProtoChain_len m.Block (ab 0 + 416#64) sd.receiverChains
    ipm have hrcLen consuming [hrcLen] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 416) (b := 16) (c := 432) rfl] : ptsToU64 (ab 0 + 416#64 + 16#64) .full _ = ptsToU64 (ab 0 + 432#64) .full _)
    ipm have hu176 consuming [hu176] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 168) (b := 8) (c := 176) rfl] : ptsToUninit (ab 0 + 176#64) 8 = ptsToUninit (ab 0 + 168#64 + 8#64) 8)
    ipm have hw1 consuming [hw1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 8) (c := 1560) rfl] : ptsToU128 (ab 0 + 1560#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 8#64) .full _)
    ipm have hw2 consuming [hw2] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 24) (c := 1576) rfl] : ptsToU128 (ab 0 + 1576#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 24#64) .full _)
    ipm have hw3 consuming [hw3] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 40) (c := 1592) rfl] : ptsToU128 (ab 0 + 1592#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 40#64) .full _)
    ipm have hw4 consuming [hw4] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 56) (c := 1608) rfl] : ptsToU128 (ab 0 + 1608#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 56#64) .full _)
    ipm have hw5 consuming [hw5] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 72) (c := 1624) rfl] : ptsToU128 (ab 0 + 1624#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 72#64) .full _)
    ipm have hw6 consuming [hw6] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 88) (c := 1640) rfl] : ptsToU128 (ab 0 + 1640#64) .full _ = ptsToU128 (ab 0 + 1552#64 + 88#64) .full _)
    rd_step_ops
    ipm have hw1 consuming [hw1] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 8) (c := 1560) rfl] : ptsToU128 (ab 0 + 1552#64 + 8#64) .full _ = ptsToU128 (ab 0 + 1560#64) .full _)
    ipm have hw2 consuming [hw2] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 24) (c := 1576) rfl] : ptsToU128 (ab 0 + 1552#64 + 24#64) .full _ = ptsToU128 (ab 0 + 1576#64) .full _)
    ipm have hw3 consuming [hw3] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 40) (c := 1592) rfl] : ptsToU128 (ab 0 + 1552#64 + 40#64) .full _ = ptsToU128 (ab 0 + 1592#64) .full _)
    ipm have hw4 consuming [hw4] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 56) (c := 1608) rfl] : ptsToU128 (ab 0 + 1552#64 + 56#64) .full _ = ptsToU128 (ab 0 + 1608#64) .full _)
    ipm have hw5 consuming [hw5] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 72) (c := 1624) rfl] : ptsToU128 (ab 0 + 1552#64 + 72#64) .full _ = ptsToU128 (ab 0 + 1624#64) .full _)
    ipm have hw6 consuming [hw6] by Entails.of_eq (by rw [ab_add (ab 0) (a := 1552) (b := 88) (c := 1640) rfl] : ptsToU128 (ab 0 + 1552#64 + 88#64) .full _ = ptsToU128 (ab 0 + 1640#64) .full _)
    ipm have h1552Pts consuming [hw0, hw1, hw2, hw3, hw4, hw5, hw6] by ptsTo104_pack_sc (ab 0) hraw104
    ipm have hrcSrc consuming [hrcLen, hrcBack] by repack_ab_u64 (a := 416) (b := 16) (c := 432) (ab 0) _ _
    have hdropLen : (raw104.drop 8).length = 96 := by simp [hraw104]
    have hp1 : pa - amortizedProtoChainClonePhys sc = pa1 := by simp [pa1, amortizedOptChainClonePhys, hsc]
    have hs1 : sa - amortizedProtoChainCloneSlots sc = sa1 := by simp [sa1, amortizedOptChainCloneSlots, hsc]
    by_cases hrc0 : sd.receiverChains.length = 0
    · have hrc_cmp : (BitVec.ofNat 64 sd.receiverChains.length == 0#64) = true := by simp [hrc0]
      rw [hrc_cmp]; simp only [↓reduceIte]
      ipm update h1552U consuming [h1552Pts] by AtomSep.IPM.ptsTo_reclaim_len 104 hraw104
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hp1, hs1, ab_add (ab 0) (a := 168) (b := 8) (c := 176) rfl]
      sep_rw [ptsTo96_pack_enc_ab (ab 0) (raw104.drop 8)]
      have hw := optProtoChain_some_wand m.Block (ab 0 + 3408#64) sc raw104 hraw104
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw; sep_rw [hw]
      have ht := hrc_tail (word64OfBytesLE raw104 0) (raw104.drop 8) hdropLen; rw [ite_of_true hrc0] at ht
      refine Entails.trans ?_ ht
      dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hsc]; dsimp only [OptProtoChainOwn]; sep_perm
    · have hrc_cmp : (BitVec.ofNat 64 sd.receiverChains.length == 0#64) = false :=
        Bool.eq_false_iff.mpr (fun hz => hrc0 ((ofNat64_eq_zero_iff (n := sd.receiverChains.length) (by omega)).mp hz))
      rw [hrc_cmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm update h1552U consuming [h1552Pts] by AtomSep.IPM.ptsTo_reclaim_len 104 hraw104
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hp1, hs1, ab_add (ab 0) (a := 168) (b := 8) (c := 176) rfl]
      sep_rw [ptsTo96_pack_enc_ab (ab 0) (raw104.drop 8)]
      have hw := optProtoChain_some_wand m.Block (ab 0 + 3408#64) sc raw104 hraw104
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hw; sep_rw [hw]
      have ht := hrc_tail (word64OfBytesLE raw104 0) (raw104.drop 8) hdropLen; rw [ite_of_false hrc0] at ht
      refine Entails.trans ?_ ht
      dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hsc]; dsimp only [OptProtoChainOwn]; sep_perm

/-! ## 6. `SessionStructure::clone` Stage 2 (`b32/b44..b49 -> b56/b50`) & Top-Level `dec_inline_session_clone_v5` -/

local instance rd_elimUninit_blk35 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 35 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 656, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk45 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 45 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.const .w64 18446744073709551615#64, []), (.allocaAddr 0 456, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk38 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 38 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 448, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimUninit_blk46 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimUninit (rdWpBlock pl ctx m pops sops ab retPost tailPost 46 args) :=
  rd_wpBlock_elimUninit_of_pures_load [(.const .w32 1#32, []), (.zext .w32 .w64, [0]), (.allocaAddr 0 480, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk48 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 48 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 2944, [])] .w128 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk50 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 50 args) :=
  rd_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1488, [])] .w64 0 _ (by rfl) (by rfl)

local instance rd_elimBupd_blk56 {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {args : List Val} :
    AtomSep.IPM.ElimBupd (rdWpBlock pl ctx m pops sops ab retPost tailPost 56 args) :=
  ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

theorem rd_bupd_elim {Q : SepProp} [h : AtomSep.IPM.ElimBupd Q] : (|==> Q) ⊢ Q :=
  h.elim_bupd

/-- Reusable scratch slots in `ab 0` consumed and reclaimed by `dec_inline_session_clone_v5`. -/
@[expose] public def CloneScratchUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 8 ∗ ptsToUninit (spF + 28#64) 4 ∗
  ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 4 ∗ ptsToUninit (spF + 44#64) 4 ∗
  ptsToUninit (spF + 48#64) 8 ∗ ptsToUninit (spF + 56#64) 8 ∗ ptsToUninit (spF + 64#64) 8 ∗
  ptsToUninit (spF + 72#64) 8 ∗ ptsToUninit (spF + 84#64) 4 ∗ ptsToUninit (spF + 96#64) 8 ∗
  ptsToUninit (spF + 128#64) 8 ∗ ptsToUninit (spF + 168#64) 8 ∗ ptsToUninit (spF + 176#64) 8 ∗
  ptsToUninit (spF + 1552#64) 104 ∗ ptsToUninit (spF + 2912#64) 96

theorem rd_materialize_u64 (addr : BitVec 64) {Q : SepProp} [AtomSep.IPM.ElimUninit Q] :
    (ptsToUninit addr 8 ∗ (∀ₛ w : BitVec 64, ptsToU64 addr .full w -∗ Q)) ⊢ Q := by
  refine Entails.trans ?_ (rd_materialize_post addr 8)
  refine sepConj_mono_right _ (AtomSep.sepForall_intro fun bs => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (pure_sepConj_elim_left fun hbs => sepImp_intro ?_)))
  refine Entails.trans (sepConj_mono_left _ (AtomSep.sepForall_elim _ (word64OfBytesLE bs 0))) ?_
  rw [show ptsToU64 addr .full (word64OfBytesLE bs 0) = ptsTo addr .full bs from by
    dsimp only [ptsToU64]; rw [RatchetEncrypt1.leBytes64_word64_exact hbs]]
  exact sepImp_mp _ _

theorem rd_materialize_u32 (addr : BitVec 64) {Q : SepProp} [AtomSep.IPM.ElimUninit Q] :
    (ptsToUninit addr 4 ∗ (∀ₛ w : BitVec 32, ptsToU32 addr .full w -∗ Q)) ⊢ Q := by
  refine Entails.trans ?_ (rd_materialize_post addr 4)
  refine sepConj_mono_right _ (AtomSep.sepForall_intro fun bs => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _))
    (pure_sepConj_elim_left fun hbs => sepImp_intro ?_)))
  refine Entails.trans (sepConj_mono_left _ (AtomSep.sepForall_elim _ (word32OfBytesLE bs 0))) ?_
  rw [show ptsToU32 addr .full (word32OfBytesLE bs 0) = ptsTo addr .full bs from by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact hbs]]
  exact sepImp_mp _ _

private theorem words96_split_ab (base : BitVec 64) (bs : List (BitVec 8)) :
    Words96At (base + 2912#64) bs ⊢
      ptsToU128 (base + 2912#64) .full (word128OfBytesLE bs 0) ∗
      ptsToU128 (base + 2928#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (base + 2944#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
      ptsToU128 (base + 2960#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 (base + 2976#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗
      ptsToU128 (base + 2992#64) .full (word128OfBytesLE (bs.drop 80) 0) :=
  Entails.of_eq (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd])

private theorem words96_reclaim_ab (base : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 96) :
    (ptsToU128 (base + 2912#64) .full (word128OfBytesLE bs 0) ∗
      ptsToU128 (base + 2928#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (base + 2944#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
      ptsToU128 (base + 2960#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 (base + 2976#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗
      ptsToU128 (base + 2992#64) .full (word128OfBytesLE (bs.drop 80) 0)) ⊢
    |==> ptsToUninit (base + 2912#64) 96 := by
  have h1 : (ptsToU128 (base + 2912#64) .full (word128OfBytesLE bs 0) ∗
      ptsToU128 (base + 2928#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (base + 2944#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
      ptsToU128 (base + 2960#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 (base + 2976#64) .full (word128OfBytesLE (bs.drop 64) 0) ∗
      ptsToU128 (base + 2992#64) .full (word128OfBytesLE (bs.drop 80) 0)) = ptsTo (base + 2912#64) .full bs := by
    rw [ptsTo_eq_words96 (base + 2912#64) hl]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h1]; exact AtomSep.IPM.ptsTo_reclaim_len 96 hl

private theorem ptsToUninit344_split_b48 (base : BitVec 64) :
    ptsToUninit (base + 3264#64) 344 ⊢
      ptsToUninit (base + 3264#64) 8 ∗ ptsToUninit (base + 3272#64) 8 ∗ ptsToUninit (base + 3280#64) 8 ∗
      ptsToUninit (base + 3288#64) 8 ∗ ptsToUninit (base + 3296#64) 8 ∗ ptsToUninit (base + 3304#64) 8 ∗
      ptsToUninit (base + 3312#64) 8 ∗ ptsToUninit (base + 3320#64) 8 ∗ ptsToUninit (base + 3328#64) 8 ∗
      ptsToUninit (base + 3336#64) 8 ∗ ptsToUninit (base + 3344#64) 8 ∗ ptsToUninit (base + 3352#64) 8 ∗
      ptsToUninit (base + 3360#64) 8 ∗ ptsToUninit (base + 3368#64) 8 ∗ ptsToUninit (base + 3376#64) 8 ∗
      ptsToUninit (base + 3384#64) 8 ∗ ptsToUninit (base + 3392#64) 8 ∗ ptsToUninit (base + 3400#64) 8 ∗
      ptsToUninit (base + 3408#64) 8 ∗
      ptsToUninit (base + 3264#64 + 152#64) 16 ∗ ptsToUninit (base + 3264#64 + 168#64) 16 ∗
      ptsToUninit (base + 3264#64 + 184#64) 16 ∗ ptsToUninit (base + 3264#64 + 200#64) 16 ∗
      ptsToUninit (base + 3264#64 + 216#64) 16 ∗ ptsToUninit (base + 3264#64 + 232#64) 16 ∗
      ptsToUninit (base + 3512#64) 8 ∗ ptsToUninit (base + 3520#64) 8 ∗ ptsToUninit (base + 3528#64) 8 ∗
      ptsToUninit (base + 3536#64) 4 ∗ ptsToUninit (base + 3540#64) 4 ∗ ptsToUninit (base + 3544#64) 8 ∗
      ptsToUninit (base + 3552#64) 4 ∗ ptsToUninit (base + 3556#64) 4 ∗
      ptsToUninit (base + 3560#64) 8 ∗ ptsToUninit (base + 3568#64) 8 ∗ ptsToUninit (base + 3576#64) 8 ∗
      ptsToUninit (base + 3584#64) 4 ∗ ptsToUninit (base + 3588#64) 4 ∗
      ptsToUninit (base + 3592#64) 4 ∗ ptsToUninit (base + 3596#64) 4 ∗ ptsToUninit (base + 3600#64) 8 := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (u_split_ab base 3264 8 336 3272) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3272 8 328 3280) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3280 8 320 3288) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3288 8 312 3296) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3296 8 304 3304) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3304 8 296 3312) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3312 8 288 3320) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3320 8 280 3328) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3328 8 272 3336) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3336 8 264 3344) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3344 8 256 3352) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3352 8 248 3360) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3360 8 240 3368) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3368 8 232 3376) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3376 8 224 3384) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3384 8 216 3392) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3392 8 208 3400) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3400 8 200 3408) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3408 8 192 3416) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3416 16 176 3432) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3432 16 160 3448) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3448 16 144 3464) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3464 16 128 3480) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3480 16 112 3496) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3496 16 96 3512) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3512 8 88 3520) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3520 8 80 3528) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3528 8 72 3536) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3536 4 68 3540) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3540 4 64 3544) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3544 8 56 3552) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3552 4 52 3556) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3556 4 48 3560) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3560 8 40 3568) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3568 8 32 3576) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3576 8 24 3584) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3584 4 20 3588) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3588 4 16 3592) (sepConj_mono_right _ ?_)
  refine Entails.trans (u_split_ab base 3592 4 12 3596) (sepConj_mono_right _ ?_)
  exact u_split_ab base 3596 4 8 3600

private theorem b48_dst_scTail_pack (base : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo (base + 3264#64 + 152#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE bs 0))) ∗
      ptsTo (base + 3264#64 + 168#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (base + 3264#64 + 184#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 32) 0))) ∗
      ptsTo (base + 3264#64 + 200#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 48) 0))) ∗
      ptsTo (base + 3264#64 + 216#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 64) 0))) ∗
      ptsTo (base + 3264#64 + 232#64) .full (Val.encodeLE MemW.w128 (.v128 (word128OfBytesLE (bs.drop 80) 0)))) ⊢
    Words96At (base + 3416#64) bs :=
  Entails.of_eq (by
    dsimp only [Words96At, Val.encodeLE, ptsToU128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd])

set_option maxHeartbeats 1200000 in
private theorem dec_clone_stage2_v5 {PoolHeap : Nat → Nat → SepProp}
    (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (p0 fp p2 o1 o2 o3 scW0 rcOut : BitVec 64) (scTail96 : List (BitVec 8))
    (msgVer32 : BitVec 32) (pa sa : Nat) (sd : ProtoSessionData) (Frame : SepProp)
    (hscLen : scTail96.length = 96)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage2Phys sd ≤ pa) (hsa : stage2Slots sd ≤ sa)
    (hk_mismatch :
      (if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion) ≠ msgVer32 →
      (CloneScratchUninit (ab 0) ∗
        SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd ∗
        ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
        PoolHeap (pa - stage2Phys sd) (sa - stage2Slots sd) ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 56
        [.int .w64 fp, .int .w64 (BitVec.ofNat 64 sd.receiverChains.length), .int .w64 (msgVer32.zeroExtend 64)])
    (hk_match :
      (if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion) = msgVer32 →
      ∀ v0 v1 v3 v4 v5 : BitVec 64,
        (CloneScratchUninit (ab 0) ∗
          SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd ∗
          ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
          RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
          ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
          PoolHeap (pa - stage2Phys sd) (sa - stage2Slots sd) ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 50
          [.int .w64 v0, .int .w64 v1, .int .w64 fp, .int .w64 v3, .int .w64 v4,
           .int .w64 v5, .int .w64 (BitVec.ofNat 64 sd.receiverChains.length)]) :
    (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
      ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
      ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
      ptsToU64 (ab 0 + 128#64) .full o2 ∗ ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
      ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
      Words96At (ab 0 + 2912#64) scTail96 ∗ ptsToUninit (ab 0 + 3264#64) 344 ∗
      ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
      ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
      ClonedVecParts m.Block o3 sd.rootKey ∗
      ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
        OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
      ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
        ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
        VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
      RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
      RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
      OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
      ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
      PoolHeap pa sa ∗ Frame) ⊢
    (if sd.pendingPreKey = none then
      rdWpBlock pl ctx m pops sops ab retPost tailPost 44
        [.int .w64 p0, .int .w64 fp, .int .w64 p2,
         .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
         .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
         .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut]
     else
      rdWpBlock pl ctx m pops sops ab retPost tailPost 32
        [.int .w64 p0, .int .w64 fp, .int .w64 p2,
         .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
         .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
         .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut]) := by
  rcases hcl_bnd with ⟨_, _, _, _, _, _, hppk_bnd, hkyb_bnd, halice_bnd, hpq_bnd⟩
  dsimp only [stage2Phys, stage2Slots] at hpa hsa
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - optPendingPreKeyClonePhysCost sd.pendingPreKey
  let sa1 := sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey
  let pa2 := pa1 - optPendingKyberClonePhysCost sd.pendingKyberPreKey
  let sa2 := sa1 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey
  let pa3 := pa2 - vecU8ClonePhysCost sd.aliceBaseKey
  let sa3 := sa2 - vecU8CloneSlotsCost sd.aliceBaseKey
  -- Step 4: b48 -> b49 -> b56/b50
  have hstep_b48 : ∀ (ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice oPq ppkOpt1_64 : BitVec 64)
      (ppkWOpt0 ppkWSpk kybWId : BitVec 32) {regV : BitVec 128},
      regV.truncate 64 = regIdsWord sd →
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full kybWBuf ∗ ptsToU32 (ab 0 + 28#64) .full kybWId ∗
        ptsToU64 (ab 0 + 32#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 40#64) .full ppkWSpk ∗
        ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 ∗ ptsToU64 (ab 0 + 48#64) .full kybWCap ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗ ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗ ptsToUninit (ab 0 + 3264#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 (ppkOpt1_64.truncate 32) ppkWSpk sd.pendingPreKey ∗
        ClonedOptKyberParts m.Block kybWCap kybWBuf kybWId sd.pendingKyberPreKey ∗
        RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
        PoolHeap (pa - stage2Phys sd) (sa - stage2Slots sd) ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 48
        [.int .w64 ppkWTs, .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length), .int .w64 oAlice,
         .int .w64 fp, .int .w64 ppkWCap, .int .w64 oPq, .int .w64 ppkOpt1_64,
         .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length),
         .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
         .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut, .v128 regV] := by
    intro ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice oPq ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId regV hregV
    ipm enter as [hu8, h16, h28, h32, h40, h44, h48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
      h2912, hu3264, hc1, hc2, hc3, hcA, hcP, hscW, hrcW, hppkC, hkybC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
    ipm have [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18,
      ds0, ds1, ds2, ds3, ds4, ds5,
      d19, d20, d21, d22, d23, d24, d25, huPpkPad, d26, d27, d28, d29, huKybPad, d30, d31, d32]
      consuming [hu3264] by ptsToUninit344_split_b48 (ab 0)
    ipm have [w96_0, w96_1, w96_2, w96_3, w96_4, w96_5] consuming [h2912] by words96_split_ab (ab 0) scTail96
    ipm have h44 consuming [h44] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 40) (b := 4) (c := 44) rfl] : ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 = ptsToU32 (ab 0 + 40#64 + 4#64) .full ppkWOpt0)
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    -- Materialize 4B padding slots at 3556 and 3588 before entering b48 (using rd_elimUninit_blk48)
    refine Entails.trans ?_ (rd_materialize_post (ab 0 + 3556#64) 4)
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 3556#64) 4 ∗ _)
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun padPpkDst => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (pure_sepConj_elim_left fun hpPpkDst => sepImp_intro ?_))))
    refine Entails.trans ?_ (rd_materialize_post (ab 0 + 3588#64) 4)
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 3588#64) 4 ∗ _)
      (sepConj_mono_right _ (AtomSep.sepForall_intro fun padKybDst => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (pure_sepConj_elim_left fun hpKybDst => sepImp_intro ?_))))
    ipm enter
    v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load | prog_store | prog_isa_raw))
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    v5_ipm_do prog_steps_block
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    sep_rw [b48_dst_scTail_pack (ab 0) scTail96]
    rw [ab_add (ab 0) (a := 40) (b := 4) (c := 44) rfl]
    have heffVer : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) =
        (if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion) := by
      simp only [beq_iff_eq]
    have hreclaim :
        (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full kybWBuf ∗ ptsToU32 (ab 0 + 28#64) .full kybWId ∗
          ptsToU64 (ab 0 + 32#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 40#64) .full ppkWSpk ∗
          ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 ∗ ptsToU64 (ab 0 + 48#64) .full kybWCap ∗
          ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
          ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
          ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (ab 0 + 128#64) .full o2 ∗
          ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
          ptsToU128 (ab 0 + 2912#64) .full (word128OfBytesLE scTail96 0) ∗
          ptsToU128 (ab 0 + 2928#64) .full (word128OfBytesLE (scTail96.drop 16) 0) ∗
          ptsToU128 (ab 0 + 2944#64) .full (word128OfBytesLE (scTail96.drop 32) 0) ∗
          ptsToU128 (ab 0 + 2960#64) .full (word128OfBytesLE (scTail96.drop 48) 0) ∗
          ptsToU128 (ab 0 + 2976#64) .full (word128OfBytesLE (scTail96.drop 64) 0) ∗
          ptsToU128 (ab 0 + 2992#64) .full (word128OfBytesLE (scTail96.drop 80) 0)) ⊢
        |==> CloneScratchUninit (ab 0) := by
      dsimp only [CloneScratchUninit]
      ipm enter as [r8, r16, r28, r32, r40, r44, r48, r56, r64, r72, r84, r96, r128, r168, r176, r1552,
        w0, w1, w2, w3, w4, w5]
      ipm update r16 consuming [r16] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 16#64) kybWBuf
      ipm update r28 consuming [r28] by AtomSep.IPM.ptsToU32_to_uninit (ab 0 + 28#64) kybWId
      ipm update r32 consuming [r32] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 32#64) ppkWBuf
      ipm update r40 consuming [r40] by AtomSep.IPM.ptsToU32_to_uninit (ab 0 + 40#64) ppkWSpk
      ipm update r44 consuming [r44] by AtomSep.IPM.ptsToU32_to_uninit (ab 0 + 44#64) ppkWOpt0
      ipm update r48 consuming [r48] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 48#64) kybWCap
      ipm update r56 consuming [r56] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 56#64) _
      ipm update r64 consuming [r64] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 64#64) scW0
      ipm update r72 consuming [r72] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 72#64) o3
      ipm update r84 consuming [r84] by AtomSep.IPM.ptsToU32_to_uninit (ab 0 + 84#64) sd.previousCounter
      ipm update r96 consuming [r96] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 96#64) _
      ipm update r128 consuming [r128] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 128#64) o2
      ipm update r168 consuming [r168] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 168#64) _
      ipm update r176 consuming [r176] by AtomSep.IPM.ptsToU64_to_uninit (ab 0 + 176#64) o1
      ipm update r2912 consuming [w0, w1, w2, w3, w4, w5] by words96_reclaim_ab (ab 0) scTail96 hscLen
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      refine Entails.trans ?_ (AtomSep.bupd_intro _); sep_perm
    have hss := pack_stage2_ss (block := m.Block) (spF := ab 0) (o1 := o1) (o2 := o2) (o3 := o3)
      (oAlice := oAlice) (oPq := oPq) (scW0 := scW0) (rcOut := rcOut) (ppkWCap := ppkWCap)
      (ppkWBuf := ppkWBuf) (ppkWTs := ppkWTs) (kybWCap := kybWCap) (kybWBuf := kybWBuf)
      (ppkWOpt0 := ppkWOpt0) (ppkWOpt1 := ppkOpt1_64.truncate 32) (ppkWSpk := ppkWSpk) (kybWId := kybWId)
      (scTail96 := scTail96) (padPpkDst := padPpkDst) (padKybDst := padKybDst) (sd := sd)
      (ab0_bound hab 3264 344) hpPpkDst hpKybDst
    by_cases hvm : (if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion) = msgVer32
    · have hcond : (!(if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) - msgVer32 == 0#32) = false := by
        rw [heffVer, hvm, BitVec.sub_self]; rfl
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans ?_ (AtomSep.bupd_mono (hk_match hvm ppkWTs (BitVec.ofNat 64 sd.pqRatchetState.length) ppkWCap oPq (BitVec.ofNat 64 sd.aliceBaseKey.length)))
      refine Entails.trans ?_ (AtomSep.bupd_frame_r _ _)
      refine Entails.trans ?_ (sepConj_mono hreclaim (sepConj_mono_left _ hss))
      dsimp only [Stage2DstRaw, Val.encodeLE, ptsToU64, ptsToU32]; rw [hregV]; sep_perm
    · have hcond : (!(if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) - msgVer32 == 0#32) = true := by
        rw [heffVer]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hz; exact hvm (by bv_omega)
      rw [hcond]; simp only [↓reduceIte]
      refine Entails.trans ?_ rd_bupd_elim
      refine Entails.trans ?_ (AtomSep.bupd_mono (hk_mismatch hvm))
      refine Entails.trans ?_ (AtomSep.bupd_frame_r _ _)
      refine Entails.trans ?_ (sepConj_mono hreclaim (sepConj_mono_left _ hss))
      dsimp only [Stage2DstRaw, Val.encodeLE, ptsToU64, ptsToU32]; rw [hregV]; sep_perm
  -- Step 3: pqRatchetState (b47 if len=0, b40+b41 if len!=0) -> Step 4 (b48)
  have hstep_pq_zero : ∀ (ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice ppkOpt1_64 : BitVec 64)
      (ppkWOpt0 ppkWSpk kybWId : BitVec 32) {regV : BitVec 128},
      sd.pqRatchetState.length = 0 → regV.truncate 64 = regIdsWord sd →
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full kybWBuf ∗ ptsToU32 (ab 0 + 28#64) .full kybWId ∗
        ptsToU64 (ab 0 + 32#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 40#64) .full ppkWSpk ∗
        ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 ∗ ptsToU64 (ab 0 + 48#64) .full kybWCap ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗ ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗ ptsToUninit (ab 0 + 3264#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 (ppkOpt1_64.truncate 32) ppkWSpk sd.pendingPreKey ∗
        ClonedOptKyberParts m.Block kybWCap kybWBuf kybWId sd.pendingKyberPreKey ∗
        RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
        PoolHeap pa3 sa3 ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 47
        [.int .w64 ppkWTs, .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length), .int .w64 oAlice,
         .int .w64 fp, .int .w64 ppkWCap, .int .w64 ppkOpt1_64,
         .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length),
         .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
         .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut, .v128 regV] := by
    intro ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId regV hpq0 hregV
    have hp_end : pa3 - vecU8ClonePhysCost sd.pqRatchetState = pa - stage2Phys sd := by dsimp only [pa3, pa2, pa1, stage2Phys]; omega
    have hs_end : sa3 - vecU8CloneSlotsCost sd.pqRatchetState = sa - stage2Slots sd := by dsimp only [sa3, sa2, sa1, stage2Slots]; omega
    have hnil := List.eq_nil_of_length_eq_zero hpq0
    have hp_eq : pa3 = pa - stage2Phys sd := by rw [← hp_end]; simp [vecU8ClonePhysCost, hpq0]
    have hs_eq : sa3 = sa - stage2Slots sd := by rw [← hs_end]; simp [vecU8CloneSlotsCost, hpq0]
    ipm enter as [hu8, h16, h28, h32, h40, h44, h48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
      h2912, hu3264, hc1, hc2, hc3, hcA, hscW, hrcW, hppkC, hkybC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
    v5_ipm_do prog_steps_block
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hp_eq, hs_eq]
    have hcP : emp ⊢ ClonedVecParts m.Block 1#64 sd.pqRatchetState := hnil ▸ clonedVecParts_empty m.Block
    rw [← emp_sepConj (PoolHeap _ _)]; sep_rw [hcP]
    refine Entails.trans ?_ (hstep_b48 ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice 1#64 ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId hregV)
    sep_perm
  have hstep_pq_nz : ∀ (ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice ppkOpt1_64 : BitVec 64)
      (ppkWOpt0 ppkWSpk kybWId : BitVec 32) {regV : BitVec 128},
      sd.pqRatchetState.length ≠ 0 → regV.truncate 64 = regIdsWord sd →
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full kybWBuf ∗ ptsToU32 (ab 0 + 28#64) .full kybWId ∗
        ptsToU64 (ab 0 + 32#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 40#64) .full ppkWSpk ∗
        ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 ∗ ptsToU64 (ab 0 + 48#64) .full kybWCap ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗ ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗ ptsToUninit (ab 0 + 3264#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 (ppkOpt1_64.truncate 32) ppkWSpk sd.pendingPreKey ∗
        ClonedOptKyberParts m.Block kybWCap kybWBuf kybWId sd.pendingKyberPreKey ∗
        RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
        PoolHeap pa3 sa3 ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 40
        [.int .w64 ppkWTs, .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length), .int .w64 oAlice,
         .int .w64 fp, .int .w64 ppkWCap, .int .w64 kybWCap, .int .w64 ppkOpt1_64,
         .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length),
         .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
         .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut, .v128 regV] := by
    intro ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId regV hpq0 hregV
    have hp_end : pa3 - vecU8ClonePhysCost sd.pqRatchetState = pa - stage2Phys sd := by dsimp only [pa3, pa2, pa1, stage2Phys]; omega
    have hs_end : sa3 - vecU8CloneSlotsCost sd.pqRatchetState = sa - stage2Slots sd := by dsimp only [sa3, sa2, sa1, stage2Slots]; omega
    ipm enter as [hu8, h16, h28, h32, h40, h44, h48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
      h2912, hu3264, hc1, hc2, hc3, hcA, hscW, hrcW, hppkC, hkybC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
    ipm have ⟨pure bpq, pure hbpqBnd, hpqBuf, hpqPts, hpqBack⟩ consuming [hPsrc] by
      unpack_rustVecU8_nonempty m.Block (ab 0 + 464#64) sd.pqRatchetState hpq0
    ipm have hpqBuf consuming [hpqBuf] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 464) (b := 8) (c := 472) rfl] : ptsToU64 (ab 0 + 464#64 + 8#64) .full bpq = ptsToU64 (ab 0 + 472#64) .full bpq)
    v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load | prog_store))
    rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
    ipm intro _hemp
    v5_ipm_do (repeat (first | prog_pure | prog_isa_raw))
    obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa3) (sa := sa3) (by omega) hpq_bnd
      (by dsimp only [pa3, pa2, pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [hpq0, ↓reduceIte] at hpa ⊢; omega)
      (by dsimp only [sa3, sa2, sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [hpq0, ↓reduceIte] at hsa ⊢; omega)
    rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa3 sa3), rdlAllocSpec, [hph] by
      ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
      ipm frame
    ipm intro oPq
    ipm intro [pure hoPqP, hoPqU, hoPqBlk, hph4]
    rcases hoPqP with ⟨hoPqNe, _, hoPqBnd⟩
    rd_step_ops
    rw [beq_eq_false_iff_ne.mpr hoPqNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; repeat prog_pure)
    have hlenPq : (BitVec.ofNat 64 sd.pqRatchetState.length).toNat = sd.pqRatchetState.length := ofNat64_toNat (by omega)
    rd_exec 2, 5, 3, 1, (memcpy_in_rd .full sd.pqRatchetState hpl hctx), memcpyUninitSpec, [hoPqU, hpqPts] by
      ipm goal split left []; · ipm goal pure; exact ⟨hlenPq.symm, hoPqBnd.2, by rw [hlenPq]; exact hbpqBnd⟩
      ipm frame
    ipm intro _mrPq
    ipm intro [hoPqPts, hpqPts', pure _hmrPq]
    rd_step_ops
    ipm have hPsrc consuming [hpqBuf, hpqPts', hpqBack] by repack_ab_vec2 (a := 464) (b := 8) (c := 472) (ab 0) bpq sd.pqRatchetState _
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hlenPq] at hoPqBnd ⊢
    have hp_eq : pa3 - mallocPhysCost sd.pqRatchetState.length = pa - stage2Phys sd := by rw [← hp_end]; simp [vecU8ClonePhysCost, hpq0]
    have hs_eq : sa3 - mallocSlotsCost sd.pqRatchetState.length = sa - stage2Slots sd := by rw [← hs_end]; simp [vecU8CloneSlotsCost, hpq0]
    rw [hp_eq, hs_eq]
    sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oPq) hpq0 (by omega) hoPqNe hoPqBnd.2]
    refine Entails.trans ?_ rd_bupd_elim
    refine Entails.trans ?_ (AtomSep.bupd_mono (hstep_b48 ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice oPq ((ppkOpt1_64.truncate 32).zeroExtend 64) ppkWOpt0 ppkWSpk kybWId (by simp_all)))
    refine Entails.trans ?_ (AtomSep.bupd_frame_r _ _)
    refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := ab 0 + 8#64) (bs := leBytes64 ppkWTs) (len := 8) (by simp)))
    rw [show ((ppkOpt1_64.truncate 32).zeroExtend 64).truncate 32 = ppkOpt1_64.truncate 32 by bv_omega]
    dsimp only [Val.encodeLE, ptsToU64]; sep_perm
  -- Step 2: aliceBaseKey (b46 if len=0, b38+b39 if len!=0) -> Step 3 (b40/b47)
  have hstep_alice : ∀ (ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf ppkOpt1_64 : BitVec 64)
      (ppkWOpt0 ppkWSpk kybWId : BitVec 32) (regV : BitVec 128),
      regV.truncate 64 = regIdsWord sd →
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full kybWBuf ∗ ptsToU32 (ab 0 + 28#64) .full kybWId ∗
        ptsToU64 (ab 0 + 32#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 40#64) .full ppkWSpk ∗
        ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗ ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗ ptsToUninit (ab 0 + 3264#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 (ppkOpt1_64.truncate 32) ppkWSpk sd.pendingPreKey ∗
        ClonedOptKyberParts m.Block kybWCap kybWBuf kybWId sd.pendingKyberPreKey ∗
        RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
        PoolHeap pa2 sa2 ∗ Frame) ⊢
      (if sd.aliceBaseKey.length = 0 then
        rdWpBlock pl ctx m pops sops ab retPost tailPost 46
          [.int .w64 ppkWTs, .int .w64 fp, .int .w64 ppkWCap, .int .w64 kybWCap, .int .w64 ppkOpt1_64,
           .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut, .v128 regV]
       else
        rdWpBlock pl ctx m pops sops ab retPost tailPost 38
          [.int .w64 ppkWTs, .int .w64 fp, .int .w64 ppkWCap, .int .w64 kybWCap, .int .w64 ppkOpt1_64,
           .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length),
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut, .v128 regV]) := by
    intro ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId regV hregV
    by_cases ha0 : sd.aliceBaseKey.length = 0
    · rw [ite_of_true ha0]
      have hnil := List.eq_nil_of_length_eq_zero ha0
      have hp_eq : pa3 = pa2 := by simp [pa3, vecU8ClonePhysCost, ha0]
      have hs_eq : sa3 = sa2 := by simp [sa3, vecU8CloneSlotsCost, ha0]
      ipm enter as [hu8, h16, h28, h32, h40, h44, hu48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
        h2912, hu3264, hc1, hc2, hc3, hscW, hrcW, hppkC, hkybC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
      ipm have [hpqLen, hpqBack] consuming [hPsrc] by peek_rustVecU8_len m.Block (ab 0 + 464#64) sd.pqRatchetState
      ipm have hpqLen consuming [hpqLen] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 464) (b := 16) (c := 480) rfl] : ptsToU64 (ab 0 + 464#64 + 16#64) .full _ = ptsToU64 (ab 0 + 480#64) .full _)
      v5_ipm_do prog_steps_block
      ipm have hPsrc consuming [hpqLen, hpqBack] by repack_ab_u64 (a := 464) (b := 16) (c := 480) (ab 0) _ _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [← hp_eq, ← hs_eq]
      have hcA : emp ⊢ ClonedVecParts m.Block 1#64 sd.aliceBaseKey := hnil ▸ clonedVecParts_empty m.Block
      rw [← emp_sepConj (PoolHeap pa3 sa3)]; sep_rw [hcA]
      by_cases hpq0 : sd.pqRatchetState.length = 0
      · have hcmp : (BitVec.ofNat 64 sd.pqRatchetState.length != 0#64) = false := by simp [hpq0]
        rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (hstep_pq_zero ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf 1#64 ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId hpq0 hregV)
        dsimp only [Val.encodeLE, ptsToU64]; sep_perm
      · have hcmp : (BitVec.ofNat 64 sd.pqRatchetState.length != 0#64) = true :=
          bne_iff_ne.mpr (fun hz => hpq0 ((ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp (beq_iff_eq.mpr hz)))
        rw [hcmp]; simp only [↓reduceIte]
        refine Entails.trans ?_ (hstep_pq_nz ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf 1#64 ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId hpq0 hregV)
        dsimp only [Val.encodeLE, ptsToU64]; sep_perm
    · rw [ite_of_false ha0]
      ipm enter as [hu8, h16, h28, h32, h40, h44, hu48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
        h2912, hu3264, hc1, hc2, hc3, hscW, hrcW, hppkC, hkybC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
      ipm have ⟨pure bA, pure hbABnd, hAbuf, hApts, hAback⟩ consuming [hAsrc] by
        unpack_rustVecU8_nonempty m.Block (ab 0 + 440#64) sd.aliceBaseKey ha0
      ipm have hAbuf consuming [hAbuf] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 440) (b := 8) (c := 448) rfl] : ptsToU64 (ab 0 + 440#64 + 8#64) .full bA = ptsToU64 (ab 0 + 448#64) .full bA)
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
      ipm intro _hemp
      v5_ipm_do (repeat (first | prog_pure | prog_isa_raw))
      obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) halice_bnd
        (by dsimp only [pa2, pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [ha0, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa2, sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [ha0, ↓reduceIte] at hsa ⊢; omega)
      rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa2 sa2), rdlAllocSpec, [hph] by
        ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
        ipm frame
      ipm intro oAlice
      ipm intro [pure hoAP, hoAU, hoABlk, hph3]
      rcases hoAP with ⟨hoANe, _, hoABnd⟩
      rd_step_ops
      rw [beq_eq_false_iff_ne.mpr hoANe]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; repeat prog_pure)
      have hlenA : (BitVec.ofNat 64 sd.aliceBaseKey.length).toNat = sd.aliceBaseKey.length := ofNat64_toNat (by omega)
      rd_exec 2, 5, 3, 1, (memcpy_in_rd .full sd.aliceBaseKey hpl hctx), memcpyUninitSpec, [hoAU, hApts] by
        ipm goal split left []; · ipm goal pure; exact ⟨hlenA.symm, hoABnd.2, by rw [hlenA]; exact hbABnd⟩
        ipm frame
      ipm intro _mrA
      ipm intro [hoAPts, hApts', pure _hmrA]
      ipm have [hpqLen, hpqBack] consuming [hPsrc] by peek_rustVecU8_len m.Block (ab 0 + 464#64) sd.pqRatchetState
      ipm have hpqLen consuming [hpqLen] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 464) (b := 16) (c := 480) rfl] : ptsToU64 (ab 0 + 464#64 + 16#64) .full _ = ptsToU64 (ab 0 + 480#64) .full _)
      rd_step_ops
      ipm have hPsrc consuming [hpqLen, hpqBack] by repack_ab_u64 (a := 464) (b := 16) (c := 480) (ab 0) _ _
      ipm have hAsrc consuming [hAbuf, hApts', hAback] by repack_ab_vec2 (a := 440) (b := 8) (c := 448) (ab 0) bA sd.aliceBaseKey _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hlenA] at hoABnd ⊢
      have hp_eq : pa2 - mallocPhysCost sd.aliceBaseKey.length = pa3 := by simp [pa3, vecU8ClonePhysCost, ha0]
      have hs_eq : sa2 - mallocSlotsCost sd.aliceBaseKey.length = sa3 := by simp [sa3, vecU8CloneSlotsCost, ha0]
      rw [hp_eq, hs_eq]
      sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oAlice) ha0 (by omega) hoANe hoABnd.2]
      by_cases hpq0 : sd.pqRatchetState.length = 0
      · have hcmp : (BitVec.ofNat 64 sd.pqRatchetState.length == 0#64) = true := by simp [hpq0]
        rw [hcmp]; simp only [↓reduceIte]
        refine Entails.trans ?_ (hstep_pq_zero ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId hpq0 (by simp_all))
        dsimp only [Val.encodeLE, ptsToU64]; sep_perm
      · have hcmp : (BitVec.ofNat 64 sd.pqRatchetState.length == 0#64) = false :=
          Bool.eq_false_iff.mpr (fun hz => hpq0 ((ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp hz))
        rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (hstep_pq_nz ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf oAlice ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId hpq0 (by simp_all))
        dsimp only [Val.encodeLE, ptsToU64]; sep_perm
  -- Step 1: pendingKyberPreKey (b45 if none, b35+b275/b276 or b36+b37 if some) -> Step 2 (b38/b46)
  have hstep_kyb : ∀ (ppkWCap ppkWBuf ppkWTs ppkOpt1_64 : BitVec 64) (ppkWOpt0 ppkWSpk : BitVec 32),
      (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
        ptsToU64 (ab 0 + 32#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 40#64) .full ppkWSpk ∗
        ptsToU32 (ab 0 + 44#64) .full ppkWOpt0 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 64#64) .full scW0 ∗ ptsToU64 (ab 0 + 72#64) .full o3 ∗
        ptsToU32 (ab 0 + 84#64) .full sd.previousCounter ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (ab 0 + 128#64) .full o2 ∗ ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (ab 0 + 176#64) .full o1 ∗ ptsToUninit (ab 0 + 1552#64) 104 ∗
        Words96At (ab 0 + 2912#64) scTail96 ∗ ptsToUninit (ab 0 + 3264#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (ab 0 + 3408#64) .full scW0 ∗ Words96At (ab 0 + 3416#64) scTail96) -∗
          OptProtoChainOwn m.Block (ab 0 + 3408#64) .full sd.senderChain) ∗
        ((ptsToU64 (ab 0 + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (ab 0 + 3344#64) .full rcOut ∗
          ptsToU64 (ab 0 + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (ab 0 + 3336#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 (ppkOpt1_64.truncate 32) ppkWSpk sd.pendingPreKey ∗
        RustVecU8Own m.Block (ab 0 + 440#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (ab 0 + 464#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (ab 0 + 592#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (ab 0 + 640#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0 + 680#64) .full (regIdsWord sd) ∗
        PoolHeap pa1 sa1 ∗ Frame) ⊢
      (if sd.pendingKyberPreKey = none then
        rdWpBlock pl ctx m pops sops ab retPost tailPost 45
          [.int .w64 ppkWTs, .int .w64 fp, .int .w64 ppkWCap, .int .w64 ppkOpt1_64,
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut]
       else
        rdWpBlock pl ctx m pops sops ab retPost tailPost 35
          [.int .w64 ppkWTs, .int .w64 fp, .int .w64 ppkWCap, .int .w64 ppkOpt1_64,
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (sd.sessionVersion.zeroExtend 64), .int .w64 rcOut]) := by
    intro ppkWCap ppkWBuf ppkWTs ppkOpt1_64 ppkWOpt0 ppkWSpk
    have hreg_trunc : ((regIdsWord sd).zeroExtend 128).truncate 64 = regIdsWord sd := by bv_omega
    cases hkyb : sd.pendingKyberPreKey with
    | none =>
      rw [ite_of_true rfl]
      have hp_eq : pa2 = pa1 := by simp [pa2, optPendingKyberClonePhysCost, hkyb]
      have hs_eq : sa2 = sa1 := by simp [sa2, optPendingKyberCloneSlotsCost, hkyb]
      ipm enter as [hu8, hu16, hu28, h32, h40, h44, hu48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
        h2912, hu3264, hc1, hc2, hc3, hscW, hrcW, hppkC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
      ipm have [hAlen, hAback] consuming [hAsrc] by peek_rustVecU8_len m.Block (ab 0 + 440#64) sd.aliceBaseKey
      ipm have hAlen consuming [hAlen] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 440) (b := 16) (c := 456) rfl] : ptsToU64 (ab 0 + 440#64 + 16#64) .full _ = ptsToU64 (ab 0 + 456#64) .full _)
      v5_ipm_do prog_steps_block
      ipm have hAsrc consuming [hAlen, hAback] by repack_ab_u64 (a := 440) (b := 16) (c := 456) (ab 0) _ _
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [← hp_eq, ← hs_eq]
      by_cases ha0 : sd.aliceBaseKey.length = 0
      · have hcmp : (BitVec.ofNat 64 sd.aliceBaseKey.length != 0#64) = false := by simp [ha0]
        rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (rd_materialize_u64 (ab 0 + 16#64))
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 16#64) 8 ∗ _)
          (sepConj_mono_right _ (AtomSep.sepForall_intro fun kybWBuf => sepImp_intro ?_))
        refine Entails.trans ?_ (rd_materialize_u32 (ab 0 + 28#64))
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 28#64) 4 ∗ _)
          (sepConj_mono_right _ (AtomSep.sepForall_intro fun kybWId => sepImp_intro ?_))
        have ht := hstep_alice ppkWCap ppkWBuf ppkWTs vecNoneNicheWord kybWBuf ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId _ hreg_trunc
        rw [ite_of_true ha0] at ht
        refine Entails.trans ?_ ht
        have hkc : emp ⊢ ClonedOptKyberParts m.Block vecNoneNicheWord kybWBuf kybWId sd.pendingKyberPreKey := by
          rw [hkyb]; dsimp only [ClonedOptKyberParts]; exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (Entails.of_eq (sepConj_emp _))
        rw [← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hkc]; rw [hkyb]; sep_perm
      · have hcmp : (BitVec.ofNat 64 sd.aliceBaseKey.length != 0#64) = true :=
          bne_iff_ne.mpr (fun hz => ha0 ((ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp (beq_iff_eq.mpr hz)))
        rw [hcmp]; simp only [↓reduceIte]
        refine Entails.trans ?_ (rd_materialize_u64 (ab 0 + 16#64))
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 16#64) 8 ∗ _)
          (sepConj_mono_right _ (AtomSep.sepForall_intro fun kybWBuf => sepImp_intro ?_))
        refine Entails.trans ?_ (rd_materialize_u32 (ab 0 + 28#64))
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 28#64) 4 ∗ _)
          (sepConj_mono_right _ (AtomSep.sepForall_intro fun kybWId => sepImp_intro ?_))
        have ht := hstep_alice ppkWCap ppkWBuf ppkWTs vecNoneNicheWord kybWBuf ppkOpt1_64 ppkWOpt0 ppkWSpk kybWId _ hreg_trunc
        rw [ite_of_false ha0] at ht
        refine Entails.trans ?_ ht
        have hkc : emp ⊢ ClonedOptKyberParts m.Block vecNoneNicheWord kybWBuf kybWId sd.pendingKyberPreKey := by
          rw [hkyb]; dsimp only [ClonedOptKyberParts]; exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (Entails.of_eq (sepConj_emp _))
        rw [← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hkc]; rw [hkyb]; sep_perm
    | some pk =>
      rw [ite_of_false (by intro h; cases h)]
      have hkyb_bnd' : pk.ciphertext.length ≤ MAX_MALLOC_REQ := by simpa only [hkyb] using hkyb_bnd
      ipm enter as [hu8, hu16, hu28, h32, h40, h44, hu48, h56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
        h2912, hu3264, hc1, hc2, hc3, hscW, hrcW, hppkC, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
      ipm have ⟨pure padKyb, pure hpkP, hpkVec, hpkId, hpkPad⟩ consuming [hkybS] by
        optKyber_some_unpack m.Block (ab 0 + 640#64) pk
      rcases hpkP with ⟨hpk32, hpkPadLen⟩
      ipm have hpkId consuming [hpkId] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 640) (b := 24) (c := 664) rfl] : ptsToU32 (ab 0 + 640#64 + 24#64) .full _ = ptsToU32 (ab 0 + 664#64) .full _)
      ipm have hpkPad consuming [hpkPad] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 640) (b := 28) (c := 668) rfl] : ptsTo (ab 0 + 640#64 + 28#64) .full _ = ptsTo (ab 0 + 668#64) .full _)
      by_cases hct0 : pk.ciphertext.length = 0
      · have hnil := List.eq_nil_of_length_eq_zero hct0
        have hp_eq : pa2 = pa1 := by simp [pa2, optPendingKyberClonePhysCost, hkyb, vecU8ClonePhysCost, hct0]
        have hs_eq : sa2 = sa1 := by simp [sa2, optPendingKyberCloneSlotsCost, hkyb, vecU8CloneSlotsCost, hct0]
        ipm have [hctLen, hctBack] consuming [hpkVec] by peek_rustVecU8_len m.Block (ab 0 + 640#64) pk.ciphertext
        ipm have hctLen consuming [hctLen] by
          Entails.of_eq (by rw [ab_add (ab 0) (a := 640) (b := 16) (c := 656) rfl] : ptsToU64 (ab 0 + 640#64 + 16#64) .full _ = ptsToU64 (ab 0 + 656#64) .full _)
        v5_ipm_do prog_steps_block
        have hcmp0 : (BitVec.ofNat 64 pk.ciphertext.length == 0#64) = true := by simp [hct0]
        rw [hcmp0]; simp only [↓reduceIte]
        ipm have [hAlen, hAback] consuming [hAsrc] by peek_rustVecU8_len m.Block (ab 0 + 440#64) sd.aliceBaseKey
        ipm have hAlen consuming [hAlen] by
          Entails.of_eq (by rw [ab_add (ab 0) (a := 440) (b := 16) (c := 456) rfl] : ptsToU64 (ab 0 + 440#64 + 16#64) .full _ = ptsToU64 (ab 0 + 456#64) .full _)
        v5_ipm_do prog_steps_block
        ipm have hAsrc consuming [hAlen, hAback] by repack_ab_u64 (a := 440) (b := 16) (c := 456) (ab 0) _ _
        ipm have hpkVec consuming [hctLen, hctBack] by repack_ab_u64 (a := 640) (b := 16) (c := 656) (ab 0) _ _
        ipm have hkybS consuming [hpkVec, hpkId, hpkPad] by optKyber_some_pack m.Block (ab 0) pk hpk32 hpkPadLen
        have hkc : emp ⊢ ClonedOptKyberParts m.Block (BitVec.ofNat 64 pk.ciphertext.length) 1#64 pk.preKeyId sd.pendingKyberPreKey := by
          rw [hkyb]; dsimp only [ClonedOptKyberParts]
          refine Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl) (sepConj_mono_right _ ?_)
          exact hnil ▸ clonedVecParts_empty m.Block
        by_cases ha0 : sd.aliceBaseKey.length = 0
        · have hcmpA : (BitVec.ofNat 64 sd.aliceBaseKey.length != 0#64) = false := by simp [ha0]
          rw [hcmpA]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
          rw [← hp_eq, ← hs_eq, ← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hkc]
          have ht := hstep_alice ppkWCap ppkWBuf ppkWTs (BitVec.ofNat 64 pk.ciphertext.length) 1#64 ppkOpt1_64 ppkWOpt0 ppkWSpk pk.preKeyId _ hreg_trunc
          rw [ite_of_true ha0] at ht
          refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hkyb]; sep_perm
        · have hcmpA : (BitVec.ofNat 64 sd.aliceBaseKey.length != 0#64) = true :=
            bne_iff_ne.mpr (fun hz => ha0 ((ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp (beq_iff_eq.mpr hz)))
          rw [hcmpA]; simp only [↓reduceIte]
          ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
          rw [← hp_eq, ← hs_eq, ← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hkc]
          have ht := hstep_alice ppkWCap ppkWBuf ppkWTs (BitVec.ofNat 64 pk.ciphertext.length) 1#64 ppkOpt1_64 ppkWOpt0 ppkWSpk pk.preKeyId _ hreg_trunc
          rw [ite_of_false ha0] at ht
          refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hkyb]; sep_perm
      · ipm have ⟨pure bK, pure hbKBnd, hKbuf, hKlen, hKpts, hKback⟩ consuming [hpkVec] by
          unpack_rustVecU8_full m.Block (ab 0 + 640#64) pk.ciphertext hct0
        ipm have hKbuf consuming [hKbuf] by
          Entails.of_eq (by rw [ab_add (ab 0) (a := 640) (b := 8) (c := 648) rfl] : ptsToU64 (ab 0 + 640#64 + 8#64) .full bK = ptsToU64 (ab 0 + 648#64) .full bK)
        ipm have hKlen consuming [hKlen] by
          Entails.of_eq (by rw [ab_add (ab 0) (a := 640) (b := 16) (c := 656) rfl] : ptsToU64 (ab 0 + 640#64 + 16#64) .full _ = ptsToU64 (ab 0 + 656#64) .full _)
        v5_ipm_do prog_steps_block
        have hcmp0 : (BitVec.ofNat 64 pk.ciphertext.length == 0#64) = false :=
          Bool.eq_false_iff.mpr (fun hz => hct0 ((ofNat64_eq_zero_iff (n := pk.ciphertext.length) (by omega)).mp hz))
        rw [hcmp0]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
        rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
        ipm intro _hemp
        v5_ipm_do (repeat prog_pure)
        obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hkyb_bnd'
          (by dsimp only [pa1, optPendingKyberClonePhysCost, vecU8ClonePhysCost] at hpa ⊢; simp only [hkyb, hct0, ↓reduceIte] at hpa ⊢; omega)
          (by dsimp only [sa1, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost] at hsa ⊢; simp only [hkyb, hct0, ↓reduceIte] at hsa ⊢; omega)
        rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa1 sa1), rdlAllocSpec, [hph] by
          ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
          ipm frame
        ipm intro oK
        ipm intro [pure hoKP, hoKU, hoKBlk, hph2]
        rcases hoKP with ⟨hoKNe, _, hoKBnd⟩
        rd_step_ops
        rw [beq_eq_false_iff_ne.mpr hoKNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_store))
        have hlenK : (BitVec.ofNat 64 pk.ciphertext.length).toNat = pk.ciphertext.length := ofNat64_toNat (by omega)
        rd_exec 2, 5, 3, 1, (memcpy_in_rd .full pk.ciphertext hpl hctx), memcpyUninitSpec, [hoKU, hKpts] by
          ipm goal split left []; · ipm goal pure; exact ⟨hlenK.symm, hoKBnd.2, by rw [hlenK]; exact hbKBnd⟩
          ipm frame
        ipm intro _mrK
        ipm intro [hoKPts, hKpts', pure _hmrK]
        ipm have [hAlen, hAback] consuming [hAsrc] by peek_rustVecU8_len m.Block (ab 0 + 440#64) sd.aliceBaseKey
        ipm have hAlen consuming [hAlen] by
          Entails.of_eq (by rw [ab_add (ab 0) (a := 440) (b := 16) (c := 456) rfl] : ptsToU64 (ab 0 + 440#64 + 16#64) .full _ = ptsToU64 (ab 0 + 456#64) .full _)
        rd_step_ops
        ipm have hAsrc consuming [hAlen, hAback] by repack_ab_u64 (a := 440) (b := 16) (c := 456) (ab 0) _ _
        ipm have hpkVec consuming [hKbuf, hKlen, hKpts', hKback] by
          repack_ab_vec3 (a := 640) (b1 := 8) (c1 := 648) (b2 := 16) (c2 := 656) (ab 0) bK _ pk.ciphertext _
        ipm have hkybS consuming [hpkVec, hpkId, hpkPad] by optKyber_some_pack m.Block (ab 0) pk hpk32 hpkPadLen
        ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        rw [hlenK] at hoKBnd ⊢
        have hp_eq : pa1 - mallocPhysCost pk.ciphertext.length = pa2 := by simp [pa2, optPendingKyberClonePhysCost, hkyb, vecU8ClonePhysCost, hct0]
        have hs_eq : sa1 - mallocSlotsCost pk.ciphertext.length = sa2 := by simp [sa2, optPendingKyberCloneSlotsCost, hkyb, vecU8CloneSlotsCost, hct0]
        rw [hp_eq, hs_eq]
        sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oK) hct0 (by omega) hoKNe hoKBnd.2]
        have hkc : ClonedVecParts m.Block oK pk.ciphertext ⊢
            ClonedOptKyberParts m.Block (BitVec.ofNat 64 pk.ciphertext.length) oK pk.preKeyId sd.pendingKyberPreKey := by
          rw [hkyb]; dsimp only [ClonedOptKyberParts]; exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl
        sep_rw [hkc]
        by_cases ha0 : sd.aliceBaseKey.length = 0
        · have hcmpA : (BitVec.ofNat 64 sd.aliceBaseKey.length == 0#64) = true := by simp [ha0]
          rw [hcmpA]; simp only [↓reduceIte]
          have ht := hstep_alice ppkWCap ppkWBuf ppkWTs (BitVec.ofNat 64 pk.ciphertext.length) oK ppkOpt1_64 ppkWOpt0 ppkWSpk pk.preKeyId _ hreg_trunc
          rw [ite_of_true ha0] at ht
          refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hkyb]; sep_perm
        · have hcmpA : (BitVec.ofNat 64 sd.aliceBaseKey.length == 0#64) = false :=
            Bool.eq_false_iff.mpr (fun hz => ha0 ((ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp hz))
          rw [hcmpA]; simp only [Bool.false_eq_true, ↓reduceIte]
          have ht := hstep_alice ppkWCap ppkWBuf ppkWTs (BitVec.ofNat 64 pk.ciphertext.length) oK ppkOpt1_64 ppkWOpt0 ppkWSpk pk.preKeyId _ hreg_trunc
          rw [ite_of_false ha0] at ht
          refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hkyb]; sep_perm
  -- Step 0: pendingPreKey (b44 if none, b32+b273/b274 or b33+b34 if some) -> Step 1 (b35/b45)
  cases hppk : sd.pendingPreKey with
  | none =>
    rw [ite_of_true rfl]
    have hp_eq : pa1 = pa := by simp [pa1, optPendingPreKeyClonePhysCost, hppk]
    have hs_eq : sa1 = sa := by simp [sa1, optPendingPreKeyCloneSlotsCost, hppk]
    ipm enter as [hu8, hu16, hu28, hu32, hu40, hu44, hu48, hu56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
      h2912, hu3264, hc1, hc2, hc3, hscW, hrcW, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
    ipm have ⟨pure kw0, pure hkw0, hkwPts, hkwBack⟩ consuming [hkybS] by
      optKyber_peek m.Block (ab 0 + 640#64) sd.pendingKyberPreKey
    v5_ipm_do prog_steps_block
    ipm have hkybS consuming [hkwPts, hkwBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 640#64) .full kw0) _
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [← hp_eq, ← hs_eq]
    by_cases hkyb0 : sd.pendingKyberPreKey = none
    · have hkw : (kw0 + 1#64 == 0#64) = true := beq_iff_eq.mpr (hkw0.mpr hkyb0)
      rw [hkw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (rd_materialize_u64 (ab 0 + 32#64))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 32#64) 8 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun ppkWBuf => sepImp_intro ?_))
      refine Entails.trans ?_ (rd_materialize_u32 (ab 0 + 40#64))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 40#64) 4 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun ppkWSpk => sepImp_intro ?_))
      refine Entails.trans ?_ (rd_materialize_u32 (ab 0 + 44#64))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 44#64) 4 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun ppkWOpt0 => sepImp_intro ?_))
      have ht := hstep_kyb vecNoneNicheWord ppkWBuf p0 p2 ppkWOpt0 ppkWSpk
      rw [ite_of_true hkyb0] at ht
      refine Entails.trans ?_ ht
      have hpc : emp ⊢ ClonedOptPpkParts m.Block vecNoneNicheWord ppkWBuf p0 ppkWOpt0 (p2.truncate 32) ppkWSpk sd.pendingPreKey := by
        rw [hppk]; dsimp only [ClonedOptPpkParts]; exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (Entails.of_eq (sepConj_emp _))
      rw [← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hpc]; dsimp only [Val.encodeLE, ptsToU64]; rw [hppk]; sep_perm
    · have hkw : (kw0 + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (fun hz => hkyb0 (hkw0.mp hz))
      rw [hkw]; simp only [Bool.not_false, ↓reduceIte]
      refine Entails.trans ?_ (rd_materialize_u64 (ab 0 + 32#64))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 32#64) 8 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun ppkWBuf => sepImp_intro ?_))
      refine Entails.trans ?_ (rd_materialize_u32 (ab 0 + 40#64))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 40#64) 4 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun ppkWSpk => sepImp_intro ?_))
      refine Entails.trans ?_ (rd_materialize_u32 (ab 0 + 44#64))
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 44#64) 4 ∗ _)
        (sepConj_mono_right _ (AtomSep.sepForall_intro fun ppkWOpt0 => sepImp_intro ?_))
      have ht := hstep_kyb vecNoneNicheWord ppkWBuf p0 p2 ppkWOpt0 ppkWSpk
      rw [ite_of_false hkyb0] at ht
      refine Entails.trans ?_ ht
      have hpc : emp ⊢ ClonedOptPpkParts m.Block vecNoneNicheWord ppkWBuf p0 ppkWOpt0 (p2.truncate 32) ppkWSpk sd.pendingPreKey := by
        rw [hppk]; dsimp only [ClonedOptPpkParts]; exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (Entails.of_eq (sepConj_emp _))
      rw [← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hpc]; dsimp only [Val.encodeLE, ptsToU64]; rw [hppk]; sep_perm
  | some ppk =>
    rw [ite_of_false (by intro h; cases h)]
    have hppk_bnd' : ppk.baseKey.length ≤ MAX_MALLOC_REQ := by simpa only [hppk] using hppk_bnd
    ipm enter as [hu8, hu16, hu28, hu32, hu40, hu44, hu48, hu56, h64, h72, h84, h96, h128, h164, h168, h176, hu1552,
      h2912, hu3264, hc1, hc2, hc3, hscW, hrcW, hAsrc, hPsrc, hppkS, hkybS, hregS, hph, hfr]
    ipm have ⟨pure padOpt, pure padEnd, pure hppkP, hppkVec, hppkTag, hppkVal, hppkTs, hppkSpk, hppkEnd⟩ consuming [hppkS] by
      optPpk_some_unpack m.Block (ab 0 + 592#64) ppk
    rcases hppkP with ⟨hppk48, hpadEndLen, hpadOptLen⟩
    ipm have hppkTag consuming [hppkTag] by Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 24) (c := 616) rfl] : ptsToU32 (ab 0 + 592#64 + 24#64) .full _ = ptsToU32 (ab 0 + 616#64) .full _)
    ipm have hppkVal consuming [hppkVal] by Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 28) (c := 620) rfl] : ptsToU32 (ab 0 + 592#64 + 28#64) .full _ = ptsToU32 (ab 0 + 620#64) .full _)
    ipm have hppkTs consuming [hppkTs] by Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 32) (c := 624) rfl] : ptsToU64 (ab 0 + 592#64 + 32#64) .full _ = ptsToU64 (ab 0 + 624#64) .full _)
    ipm have hppkSpk consuming [hppkSpk] by Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 40) (c := 632) rfl] : ptsToU32 (ab 0 + 592#64 + 40#64) .full _ = ptsToU32 (ab 0 + 632#64) .full _)
    ipm have hppkEnd consuming [hppkEnd] by Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 44) (c := 636) rfl] : ptsTo (ab 0 + 592#64 + 44#64) .full _ = ptsTo (ab 0 + 636#64) .full _)
    ipm have hu44 consuming [hu44] by
      Entails.of_eq (by rw [ab_add (ab 0) (a := 40) (b := 4) (c := 44) rfl] : ptsToUninit (ab 0 + 44#64) 4 = ptsToUninit (ab 0 + 40#64 + 4#64) 4)
    have hval_trunc : ((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64).truncate 32 = ppkIdVal ppk.preKeyId padOpt := by bv_omega
    by_cases hbk0 : ppk.baseKey.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero hbk0
      have hp_eq : pa1 = pa := by simp [pa1, optPendingPreKeyClonePhysCost, hppk, vecU8ClonePhysCost, hbk0]
      have hs_eq : sa1 = sa := by simp [sa1, optPendingPreKeyCloneSlotsCost, hppk, vecU8CloneSlotsCost, hbk0]
      ipm have [hbkLen, hbkBack] consuming [hppkVec] by peek_rustVecU8_len m.Block (ab 0 + 592#64) ppk.baseKey
      ipm have hbkLen consuming [hbkLen] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 16) (c := 608) rfl] : ptsToU64 (ab 0 + 592#64 + 16#64) .full _ = ptsToU64 (ab 0 + 608#64) .full _)
      v5_ipm_do prog_steps_block
      have hcmp0 : (BitVec.ofNat 64 ppk.baseKey.length == 0#64) = true := by simp [hbk0]
      rw [hcmp0]; simp only [↓reduceIte]
      ipm have ⟨pure kw0, pure hkw0, hkwPts, hkwBack⟩ consuming [hkybS] by
        optKyber_peek m.Block (ab 0 + 640#64) sd.pendingKyberPreKey
      v5_ipm_do prog_steps_block
      ipm have hkybS consuming [hkwPts, hkwBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 640#64) .full kw0) _
      ipm have hppkVec consuming [hbkLen, hbkBack] by repack_ab_u64 (a := 592) (b := 16) (c := 608) (ab 0) _ _
      ipm have hppkS consuming [hppkVec, hppkTag, hppkVal, hppkTs, hppkSpk, hppkEnd] by
        optPpk_some_pack m.Block (ab 0) ppk hppk48 hpadEndLen hpadOptLen
      have hpc : emp ⊢ ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp
          (ppkIdTag ppk.preKeyId) (((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64).truncate 32) ppk.signedPreKeyId sd.pendingPreKey := by
        rw [hppk, hval_trunc]; dsimp only [ClonedOptPpkParts]
        refine Entails.trans ?_ (sepExists_intro _ padOpt)
        refine Entails.trans (pure_sepConj_intro_left ⟨hpadOptLen, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl) (sepConj_mono_right _ ?_)
        exact hnil ▸ clonedVecParts_empty m.Block
      by_cases hkyb0 : sd.pendingKyberPreKey = none
      · have hkw : (kw0 + 1#64 == 0#64) = true := beq_iff_eq.mpr (hkw0.mpr hkyb0)
        rw [hkw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do prog_steps_block
        ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        rw [← hp_eq, ← hs_eq, ab_add (ab 0) (a := 40) (b := 4) (c := 44) rfl, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hpc]
        have ht := hstep_kyb (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp ((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64)
          (ppkIdTag ppk.preKeyId) ppk.signedPreKeyId
        rw [ite_of_true hkyb0] at ht
        refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hppk]; sep_perm
      · have hkw : (kw0 + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (fun hz => hkyb0 (hkw0.mp hz))
        rw [hkw]; simp only [Bool.not_false, ↓reduceIte]
        ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        rw [← hp_eq, ← hs_eq, ab_add (ab 0) (a := 40) (b := 4) (c := 44) rfl, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hpc]
        have ht := hstep_kyb (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp ((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64)
          (ppkIdTag ppk.preKeyId) ppk.signedPreKeyId
        rw [ite_of_false hkyb0] at ht
        refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hppk]; sep_perm
    · ipm have ⟨pure bP, pure hbPBnd, hPbuf, hPlen, hPpts, hPback⟩ consuming [hppkVec] by
        unpack_rustVecU8_full m.Block (ab 0 + 592#64) ppk.baseKey hbk0
      ipm have hPbuf consuming [hPbuf] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 8) (c := 600) rfl] : ptsToU64 (ab 0 + 592#64 + 8#64) .full bP = ptsToU64 (ab 0 + 600#64) .full bP)
      ipm have hPlen consuming [hPlen] by
        Entails.of_eq (by rw [ab_add (ab 0) (a := 592) (b := 16) (c := 608) rfl] : ptsToU64 (ab 0 + 592#64 + 16#64) .full _ = ptsToU64 (ab 0 + 608#64) .full _)
      v5_ipm_do prog_steps_block
      have hcmp0 : (BitVec.ofNat 64 ppk.baseKey.length == 0#64) = false :=
        Bool.eq_false_iff.mpr (fun hz => hbk0 ((ofNat64_eq_zero_iff (n := ppk.baseKey.length) (by omega)).mp hz))
      rw [hcmp0]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_load))
      rd_exec 3, 6, 0, 0, hshim0, rustNoAllocShimSpec, [] by ipm exit; exact AtomSep.sepConj_elim_right _ _
      ipm intro _hemp
      v5_ipm_do (repeat prog_pure)
      obtain ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hppk_bnd'
        (by dsimp only [optPendingPreKeyClonePhysCost, vecU8ClonePhysCost] at hpa; simp only [hppk, hbk0, ↓reduceIte] at hpa; omega)
        (by dsimp only [optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost] at hsa; simp only [hppk, hbk0, ↓reduceIte] at hsa; omega)
      rd_exec 4, 7, 2, 1, (hpool.alloc_std_ok pa sa), rdlAllocSpec, [hph] by
        ipm goal split left []; · ipm goal pure; exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩
        ipm frame
      ipm intro oP
      ipm intro [pure hoPP, hoPU, hoPBlk, hph1]
      rcases hoPP with ⟨hoPNe, _, hoPBnd⟩
      rd_step_ops
      rw [beq_eq_false_iff_ne.mpr hoPNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; repeat (first | prog_pure | prog_store))
      have hlenP : (BitVec.ofNat 64 ppk.baseKey.length).toNat = ppk.baseKey.length := ofNat64_toNat (by omega)
      rd_exec 2, 5, 3, 1, (memcpy_in_rd .full ppk.baseKey hpl hctx), memcpyUninitSpec, [hoPU, hPpts] by
        ipm goal split left []; · ipm goal pure; exact ⟨hlenP.symm, hoPBnd.2, by rw [hlenP]; exact hbPBnd⟩
        ipm frame
      ipm intro _mrP
      ipm intro [hoPPts, hPpts', pure _hmrP]
      ipm have ⟨pure kw0, pure hkw0, hkwPts, hkwBack⟩ consuming [hkybS] by
        optKyber_peek m.Block (ab 0 + 640#64) sd.pendingKyberPreKey
      rd_step_ops
      ipm have hkybS consuming [hkwPts, hkwBack] by sepImp_mp_swap (ptsToU64 (ab 0 + 640#64) .full kw0) _
      ipm have hppkVec consuming [hPbuf, hPlen, hPpts', hPback] by
        repack_ab_vec3 (a := 592) (b1 := 8) (c1 := 600) (b2 := 16) (c2 := 608) (ab 0) bP _ ppk.baseKey _
      ipm have hppkS consuming [hppkVec, hppkTag, hppkVal, hppkTs, hppkSpk, hppkEnd] by
        optPpk_some_pack m.Block (ab 0) ppk hppk48 hpadEndLen hpadOptLen
      ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hlenP] at hoPBnd ⊢
      have hp_eq : pa - mallocPhysCost ppk.baseKey.length = pa1 := by simp [pa1, optPendingPreKeyClonePhysCost, hppk, vecU8ClonePhysCost, hbk0]
      have hs_eq : sa - mallocSlotsCost ppk.baseKey.length = sa1 := by simp [sa1, optPendingPreKeyCloneSlotsCost, hppk, vecU8CloneSlotsCost, hbk0]
      rw [hp_eq, hs_eq, ab_add (ab 0) (a := 40) (b := 4) (c := 44) rfl]
      sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oP) hbk0 (by omega) hoPNe hoPBnd.2]
      have hpc : ClonedVecParts m.Block oP ppk.baseKey ⊢
          ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) oP ppk.timestamp
            (ppkIdTag ppk.preKeyId) (((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64).truncate 32) ppk.signedPreKeyId sd.pendingPreKey := by
        rw [hppk, hval_trunc]; dsimp only [ClonedOptPpkParts]
        refine Entails.trans ?_ (sepExists_intro _ padOpt)
        exact pure_sepConj_intro_left ⟨hpadOptLen, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl
      sep_rw [hpc]
      by_cases hkyb0 : sd.pendingKyberPreKey = none
      · have hkw : (kw0 + 1#64 == 0#64) = true := beq_iff_eq.mpr (hkw0.mpr hkyb0)
        rw [hkw]; simp only [↓reduceIte]
        have ht := hstep_kyb (BitVec.ofNat 64 ppk.baseKey.length) oP ppk.timestamp ((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64)
          (ppkIdTag ppk.preKeyId) ppk.signedPreKeyId
        rw [ite_of_true hkyb0] at ht
        refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hppk]; sep_perm
      · have hkw : (kw0 + 1#64 == 0#64) = false := beq_eq_false_iff_ne.mpr (fun hz => hkyb0 (hkw0.mp hz))
        rw [hkw]; simp only [Bool.false_eq_true, ↓reduceIte]
        have ht := hstep_kyb (BitVec.ofNat 64 ppk.baseKey.length) oP ppk.timestamp ((ppkIdVal ppk.preKeyId padOpt).zeroExtend 64)
          (ppkIdTag ppk.preKeyId) ppk.signedPreKeyId
        rw [ite_of_false hkyb0] at ht
        refine Entails.trans ?_ ht; dsimp only [Val.encodeLE, ptsToU64, ptsToU32]; rw [hppk]; sep_perm

public theorem dec_inline_session_clone_v5 {PoolHeap : Nat → Nat → SepProp}
    (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : RdHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (v19 v20 fp v21 v22 : BitVec 64) (msgVer32 : BitVec 32)
    (pa sa : Nat) (sd : ProtoSessionData) (Frame : SepProp)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : amortizedSessionClonePhysCost sd ≤ pa) (hsa : amortizedSessionCloneSlotsCost sd ≤ sa)
    (hk_mismatch :
      (if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion) ≠ msgVer32 →
      (CloneScratchUninit (ab 0) ∗
        SessionStructureOwn m.Block (ab 0 + 344#64) .full sd ∗
        SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd ∗
        ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
        PoolHeap (pa - amortizedSessionClonePhysCost sd) (sa - amortizedSessionCloneSlotsCost sd) ∗ Frame) ⊢
      rdWpBlock pl ctx m pops sops ab retPost tailPost 56
        [.int .w64 fp, .int .w64 (BitVec.ofNat 64 sd.receiverChains.length), .int .w64 (msgVer32.zeroExtend 64)])
    (hk_match :
      (if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion) = msgVer32 →
      ∀ v0 v1 v3 v4 v5 : BitVec 64,
        (CloneScratchUninit (ab 0) ∗
          SessionStructureOwn m.Block (ab 0 + 344#64) .full sd ∗
          SessionStructureOwn m.Block (ab 0 + 3264#64) .full sd ∗
          ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
          PoolHeap (pa - amortizedSessionClonePhysCost sd) (sa - amortizedSessionCloneSlotsCost sd) ∗ Frame) ⊢
        rdWpBlock pl ctx m pops sops ab retPost tailPost 50
          [.int .w64 v0, .int .w64 v1, .int .w64 fp, .int .w64 v3, .int .w64 v4,
           .int .w64 v5, .int .w64 (BitVec.ofNat 64 sd.receiverChains.length)]) :
    (CloneScratchUninit (ab 0) ∗
      SessionStructureOwn m.Block (ab 0 + 344#64) .full sd ∗
      ptsToUninit (ab 0 + 3264#64) 344 ∗
      ptsToU32 (ab 0 + 164#64) .full msgVer32 ∗
      PoolHeap pa sa ∗ Frame) ⊢
    rdWpBlock pl ctx m pops sops ab retPost tailPost 14
      [.int .w64 v19, .int .w64 v20, .int .w64 fp, .int .w64 v21, .int .w64 v22, .int .w64 (ab 0 + 1552#64)] := by
  have hcostP : stage1aPhys sd + stage1bPhys sd + stage2Phys sd = amortizedSessionClonePhysCost sd := by
    dsimp only [stage1aPhys, stage1bPhys, stage2Phys, amortizedSessionClonePhysCost]; omega
  have hcostS : stage1aSlots sd + stage1bSlots sd + stage2Slots sd = amortizedSessionCloneSlotsCost sd := by
    dsimp only [stage1aSlots, stage1bSlots, stage2Slots, amortizedSessionCloneSlotsCost]; omega
  conv_lhs => dsimp only [CloneScratchUninit, SessionStructureOwn]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 344#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun h344_bnd => ?_)
  have hreg680 := ptsToU32_regIds_eq (ab 0 + 680#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg680 ⊢
  sep_rw [Entails.of_eq hreg680]
  refine Entails.trans (by sep_perm)
    (dec_clone_stage1a_v5 hpool hpl hctx hrt hab retPost tailPost v19 v20 fp v21 v22 (ab 0 + 1552#64) pa sa sd _ hcl_bnd (by omega) (by omega)
      (fun w19 o1 o2 o3 => by
        refine Entails.trans (by sep_perm)
          (dec_clone_stage1b_v5 hpool hpl hctx hrt hab retPost tailPost w19 o1 fp o2 (pa - stage1aPhys sd) (sa - stage1aSlots sd) sd _ hcl_bnd (by omega) (by omega)
            (fun p0 p2 scW0 rcOut scTail96 hscLen => by
              refine Entails.trans (by sep_perm)
                (dec_clone_stage2_v5 hpool hpl hctx hrt hab retPost tailPost p0 fp p2 o1 o2 o3 scW0 rcOut scTail96 msgVer32
                  (pa - stage1aPhys sd - stage1bPhys sd) (sa - stage1aSlots sd - stage1bSlots sd) sd _ hscLen hcl_bnd (by omega) (by omega)
                  (fun hne => by
                    have hp_eq : pa - stage1aPhys sd - stage1bPhys sd - stage2Phys sd = pa - amortizedSessionClonePhysCost sd := by omega
                    have hs_eq : sa - stage1aSlots sd - stage1bSlots sd - stage2Slots sd = sa - amortizedSessionCloneSlotsCost sd := by omega
                    rw [hp_eq, hs_eq]
                    refine Entails.trans ?_ (hk_mismatch hne)
                    dsimp only [SessionStructureOwn]; rw [pure_eq_emp h344_bnd, emp_sepConj]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [Entails.of_eq hreg680.symm]; sep_perm)
                  (fun heq v0 v1 v3 v4 v5 => by
                    have hp_eq : pa - stage1aPhys sd - stage1bPhys sd - stage2Phys sd = pa - amortizedSessionClonePhysCost sd := by omega
                    have hs_eq : sa - stage1aSlots sd - stage1bSlots sd - stage2Slots sd = sa - amortizedSessionCloneSlotsCost sd := by omega
                    rw [hp_eq, hs_eq]
                    refine Entails.trans ?_ (hk_match heq v0 v1 v3 v4 v5)
                    dsimp only [SessionStructureOwn]; rw [pure_eq_emp h344_bnd, emp_sepConj]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [Entails.of_eq hreg680.symm]; sep_perm))))))

end CloneV5

end LibsignalBinary.Proofs.Cli.RatchetDecrypt2
