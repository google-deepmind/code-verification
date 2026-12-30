/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops2
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import GeneratedLean.VDec.CliV5TryDecryptHsDecomp

/-!
# MAC-Failure `try_decrypt_with_state<Coins>` V5 Contract (`WeakStateTryDecryptErr`)

Proves `try_decrypt_with_state_mac_fail_ok` using ProofLib V5
(`GeneratedLean.VDec.CliV5TryDecryptHsDecomp`): on the `Historical/WeakState`
first-attempt decryption path (where `verifyMac` returns `false`),
`try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`) returns
`MacFailSpeOwn` (`tag = 24 ≠ 23 DuplicatedMessage`), enabling
`message_decrypt_prekey` to fall back to archived sessions.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 ProofLib.Core.V5
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
  lanon_f338034f43cf1bed19add95adef97012_115Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsFillUninitSpec coins_fill_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom handshakeDropGlueChainAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (dropGlueChainSpec)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_code td_ctx_coins td_ctx_rodata5 td_memcpy_uninit_ok
  leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open GeneratedLean.VDec.CliV5TryDecryptHsDecomp
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
open scoped BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1

/-! ## Section 1: ProofLib V5 Infrastructure -/

private def tdEntrySym : SymId := 99

private def tdSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s = tdEntrySym then pl.atomAddr tryDecryptWithStateAtom.id
  else match cliTryDecryptHs_hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match cliTryDecryptHs_hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match cliTryDecryptHs_hints.dataRefs.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
      | none => 0#64

private def tdStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (s : SymId) : Nat :=
  if s = tdEntrySym then cliTryDecryptHs_hints.frameSize + tdMcs m pops else tdMcs m pops

private def tdAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout cliTryDecryptHs_hints.frameSize cliTryDecryptHs_hints.chunks

private def tdProg : MidProg :=
  MidProg.add MidProg.empty tdEntrySym { fn := cliTryDecryptHs_l2, cc := 0, abPred := tdAbPred }

private def tdEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : arm64V4Arch.EnvCtx where
  symAddr := tdSymAddr pl
  callConvs := cliTryDecryptHs_ccTable
  calls := fun sym ccId spec =>
    sym ≠ tdEntrySym ∧
    ∀ (calleeCc : CallConv Arm64Loc) (sig : CallSig),
      cliTryDecryptHs_ccTable.lookup ccId = some calleeCc →
      callConvToCallSig? calleeCc (tdMcs m pops) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (tdSymAddr pl sym) (V4CallSpec.toCallSpec sig spec)
  callsInd := fun _ _ _ => False

private def tdCallCfg : arm64V4Arch.CallCfg := { tlsBase := 0#64 }

private abbrev tdWpBlock {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased tdProg (tdEnvCtx (onExit := onExit) pl ctx m pops)
      tdCallCfg (fun o _ => onExit o)) .erased
    (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg
    cliTryDecryptHs_l2 ab retPost tailPost (fun o _ => onExit o) blkId args

private abbrev tdWpOps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps (progArch arm64V4Arch .erased tdProg (tdEnvCtx (onExit := onExit) pl ctx m pops)
      tdCallCfg (fun o _ => onExit o)) .erased
    (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg
    ab (fun o _ => onExit o) ops env k

private theorem tdAbPred_mod16 {ab : AllocaId → BitVec 64} (h : tdAbPred ab) :
    (ab 0).toNat % 16 = 0 := by
  obtain ⟨sp, hsp, hab⟩ := h
  subst hab
  change (sp + BitVec.ofInt 64 (-1504)).toNat % 16 = 0
  have h1504 : (BitVec.ofInt 64 (-1504)).toNat % 16 = 0 := by decide
  rw [BitVec.toNat_add]; omega

private theorem td_callees_ok :
    cliTryDecryptHs_hints.callees.all (fun d =>
      (d.sym != tdEntrySym) &&
      (d.flavor == .sysv) &&
      (match cliTryDecryptHs_hints.callees.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d | none => false) &&
      (match d.target with | .sym _ true => false | _ => true)) = true := by
  decide +kernel

private theorem td_syms_ok :
    cliTryDecryptHs_hints.syms.all (fun d =>
      (d.sym != tdEntrySym) &&
      (cliTryDecryptHs_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (match cliTryDecryptHs_hints.syms.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d | none => false)) = true := by
  decide +kernel

private theorem td_dataRefs_ok :
    cliTryDecryptHs_hints.dataRefs.all (fun d =>
      (d.sym != tdEntrySym) &&
      (cliTryDecryptHs_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      (cliTryDecryptHs_hints.syms.find? (fun s => s.sym == d.sym)).isNone &&
      (match cliTryDecryptHs_hints.dataRefs.find? (fun d' => d'.sym == d.sym) with
       | some d' => d' == d | none => false) &&
      (d.symAddend == 0)) = true := by
  decide +kernel

private theorem td_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl) :
    Arm64ProgLinked onExit ctx tdProg (tdEnvCtx (onExit := onExit) pl ctx m pops)
      (tdStackOf m pops) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (tdEnvCtx (onExit := onExit) pl ctx m pops)
      (tdStackOf m pops) .sysv := fun s cId c sig sp ⟨hne, hcall⟩ hlk hsig => by
    have hst : tdStackOf m pops s = tdMcs m pops := by dsimp only [tdStackOf]; simp [hne]
    rw [hst] at hsig
    exact hcall c sig hlk hsig
  refine Arm64ProgLinked.add (cc := cliTryDecryptHs_cc) (arm64ProgLinked_empty hExt)
    (by dsimp only [tdEnvCtx]; decide) ?_
  intro envCtx hSym hInd hCc hCalls
  have hEntry : (tdEnvCtx (onExit := onExit) pl ctx m pops).symAddr tdEntrySym =
      pl.atomAddr tryDecryptWithStateAtom.id := by rfl
  have hSt : tdStackOf m pops tdEntrySym = cliTryDecryptHs_hints.frameSize + tdMcs m pops := by rfl
  rw [hEntry, hSt]
  exact cliTryDecryptHs_lowerSoundWith onExit pl ctx envCtx (tdMcs m pops)
    (fun _ => tdMcs m pops) hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hlk hsig hcall => by
      have hall := List.all_eq_true.mp td_callees_ok desc hmem
      simp only [Bool.and_eq_true, bne_iff_ne] at hall
      obtain ⟨⟨⟨hne, hflav⟩, hfind⟩, hstrong⟩ := hall
      have hflavEq : desc.flavor = .sysv := by
        cases hf : desc.flavor
        · rfl
        · rw [hf] at hflav; exact absurd hflav (by decide)
        · rw [hf] at hflav; exact absurd hflav (by decide)
      have hweak : pl.isUndefWeakTarget desc.target = false := by
        cases ht : desc.target with
        | atom _ _ => rfl
        | sym nm w => cases w <;> simp [ht] at hstrong ⊢; rfl
      have haddr : (tdEnvCtx (onExit := onExit) pl ctx m pops).symAddr desc.sym =
          pl.resolveTarget desc.target desc.addend := by
        dsimp only [tdEnvCtx, tdSymAddr]
        simp only [hne, ↓reduceIte]
        cases hf : cliTryDecryptHs_hints.callees.find? (·.sym == desc.sym) with
        | none => simp [hf] at hfind
        | some d' => simp [hf] at hfind; rw [hfind]
      have hstD : tdStackOf m pops desc.sym = tdMcs m pops := by
        dsimp only [tdStackOf]; simp [hne]
      rw [hflavEq, ← hstD] at hsig
      rw [← haddr]
      exact ⟨hweak, hCalls desc.sym desc.ccId calleeCc sig spec hlk hsig hcall⟩)
    (fun desc hmem => by
      have hall := List.all_eq_true.mp td_syms_ok desc hmem
      simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at hall
      obtain ⟨⟨hne, hnc⟩, hfind⟩ := hall
      rw [hSym]; dsimp only [tdEnvCtx, tdSymAddr]
      simp only [hne, ↓reduceIte, hnc]
      cases hf : cliTryDecryptHs_hints.syms.find? (·.sym == desc.sym) with
      | none => simp [hf] at hfind
      | some d' => simp [hf] at hfind; rw [hfind])
    (fun desc hmem => by
      have hall := List.all_eq_true.mp td_dataRefs_ok desc hmem
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Option.isNone_iff_eq_none] at hall
      obtain ⟨⟨⟨⟨hne, hnc⟩, hns⟩, hfind⟩, hadd0⟩ := hall
      rw [hSym]; dsimp only [tdEnvCtx, tdSymAddr]
      simp only [hne, ↓reduceIte, hnc, hns]
      cases hf : cliTryDecryptHs_hints.dataRefs.find? (·.sym == desc.sym) with
      | none => simp [hf] at hfind
      | some d' => simp [hf] at hfind; rw [hfind, hadd0]; dsimp only; bv_omega)

private def tdRegsOfGprs : List (BitVec 64) → MachineRegs
  | [] => {}
  | [a0] => { x0 := a0 }
  | [a0, a1] => { x0 := a0, x1 := a1 }
  | [a0, a1, a2] => { x0 := a0, x1 := a1, x2 := a2 }
  | [a0, a1, a2, a3] => { x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
  | [a0, a1, a2, a3, a4] => { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 }
  | [a0, a1, a2, a3, a4, a5] => { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 }
  | [a0, a1, a2, a3, a4, a5, a6] =>
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 }
  | _ => {}

private def tdRegsOfSret (sret : BitVec 64) : List (BitVec 64) → MachineRegs
  | [] => { x8 := sret }
  | [a0] => { x0 := a0, x8 := sret }
  | [a0, a1] => { x0 := a0, x1 := a1, x8 := sret }
  | [a0, a1, a2] => { x0 := a0, x1 := a1, x2 := a2, x8 := sret }
  | [a0, a1, a2, a3, a4, a5, a6] =>
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x8 := sret }
  | _ => { x8 := sret }

private theorem td_ext_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps}
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hOk : AbiCallOk onExit (tdSymAddr pl sym) ctx abi)
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hNe : sym ≠ tdEntrySym := by decide)
    (hNone : tdProg.fns sym = none := by decide)
    (hCc : cliTryDecryptHs_ccTable.lookup ccId = some (aapcs64CallConv nA nR 0 0 false) := by decide)
    (hSig : ∀ sn, callConvToCallSig? (aapcs64CallConv nA nR 0 0 false) sn .sysv =
      some (CallSig.c nA nR sn .sysv) := by intro _; rfl)
    (hA : nA ≤ 8 := by decide) (hR : nR ≤ 8 := by decide)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb := by intro _; rfl)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals nA rb))
        (tdRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb' := by intro _ _; rfl) :
    tdProg.fns sym = none ∧
    (tdEnvCtx (onExit := onExit) pl ctx m pops).calls sym ccId
      (mkV4GprSpec ccId nA nR
        (fun xs => abi.pre (tdRegsOfGprs xs))
        (fun xs ys => abi.post (tdRegsOfGprs xs) (tdRegsOfGprs ys))) := by
  refine ⟨hNone, hNe, fun calleeCc sig hlk hsig => ?_⟩
  rw [hCc] at hlk; injection hlk with hccEq; subst hccEq
  rw [hSig (tdMcs m pops)] at hsig; injection hsig with hsigEq; subst hsigEq
  exact FnSpecAt.ofAbiCallOk (ccId := ccId) (nArgs := nA) (nRets := nR) (stackNeed := tdMcs m pops)
    hStack
    (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl)
    hOk hA hR

private theorem td_ext_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hOk : AbiCallOk onExit (tdSymAddr pl sym) ctx abi)
    (hStack : abi.stackNeed ≤ tdMcs m pops)
    (hNe : sym ≠ tdEntrySym := by decide)
    (hNone : tdProg.fns sym = none := by decide)
    (hCc : cliTryDecryptHs_ccTable.lookup ccId = some (aapcs64Sret nA) := by decide)
    (hSig : ∀ sn, callConvToCallSig? (aapcs64Sret nA) sn .sysv =
      some (aapcs64SretCallSig nA sn .sysv) := by intro _; rfl)
    (hA : nA ≤ 8 := by decide)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb := by intro _; rfl)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default =
        abi.post rb rb' := by intro _ _; rfl) :
    tdProg.fns sym = none ∧
    (tdEnvCtx (onExit := onExit) pl ctx m pops).calls sym ccId
      (mkV4SretSpec ccId nA
        (fun sret xs => abi.pre (tdRegsOfSret sret xs))
        (fun sret xs => abi.post (tdRegsOfSret sret xs) default)) := by
  refine ⟨hNone, hNe, fun calleeCc sig hlk hsig => ?_⟩
  rw [hCc] at hlk; injection hlk with hccEq; subst hccEq
  rw [hSig (tdMcs m pops)] at hsig; injection hsig with hsigEq; subst hsigEq
  exact FnSpecAt.ofAbiCallOk_sret (ccId := ccId) (nArgs := nA) (stackNeed := tdMcs m pops)
    hStack
    (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl)
    hOk hA

private theorem tdSymAddr_6 (pl : LinkPlacement) :
    tdSymAddr pl 6 = pl.atomAddr handshakeDropGlueChainAtom.id := by
  change pl.resolveTarget (.atom handshakeDropGlueChainAtom.id 0) 0 = _
  simp [LinkPlacement.resolveTarget]

private theorem tdSymAddr_7 (pl : LinkPlacement) :
    tdSymAddr pl 7 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
  change pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0 = _
  simp [LinkPlacement.resolveTarget]

private theorem tdSymAddr_8 (pl : LinkPlacement) :
    tdSymAddr pl 8 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := by
  change pl.resolveTarget (.atom lanon_f338034f43cf1bed19add95adef97012_115Atom.id 0) 0 = _
  simp [LinkPlacement.resolveTarget]

private theorem tdSymAddr_29 (pl : LinkPlacement) :
    tdSymAddr pl 29 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
  change pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 = _
  simp [LinkPlacement.resolveTarget]

private theorem tdSymAddr_30 (pl : LinkPlacement) :
    tdSymAddr pl 30 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
  change pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0 = _
  simp [LinkPlacement.resolveTarget]

private theorem tdSymAddr_31 (pl : LinkPlacement) :
    tdSymAddr pl 31 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id := by
  change pl.resolveTarget (.atom lanon_f338034f43cf1bed19add95adef97012_5Atom.id 0) 0 = _
  simp [LinkPlacement.resolveTarget]

private theorem tdSymAddr_abi_sym {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {abi : AbiSpec} (s : SymId) {name : String}
    (hp : AbiCallOk onExit (pl.symAddr name) ctx abi)
    (hne : s ≠ tdEntrySym := by decide)
    (h : (cliTryDecryptHs_hints.callees.find? (·.sym == s)).map (fun d => (d.target, d.addend)) =
      some (.sym name false, 0) := by decide) :
    AbiCallOk onExit (tdSymAddr pl s) ctx abi := by
  have heq : tdSymAddr pl s = pl.symAddr name := by
    unfold tdSymAddr; simp only [hne, ↓reduceIte]
    cases hf : cliTryDecryptHs_hints.callees.find? (·.sym == s) with
    | none => simp [hf] at h
    | some d =>
      simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      dsimp only; rw [h.1, h.2]; simp [LinkPlacement.resolveTarget]
  rw [heq]; exact hp

private theorem td_ext_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (E : TdEnv (ctx := ctx) m F K pops abortPre) (ptr : BitVec 64) (req pa sa : Nat) :
    tdProg.fns 7 = none ∧
    (tdEnvCtx (onExit := onExit) pl ctx m pops).calls 7 5
      (mkV4GprSpec 5 3 0
        (fun xs => (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed).pre (tdRegsOfGprs xs))
        (fun xs ys => (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed).post
          (tdRegsOfGprs xs) (tdRegsOfGprs ys))) :=
  td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 7 5 3 0
    (by rw [tdSymAddr_7]; exact td_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm)
    (by dsimp only [freeBlockNoRefundSpec, tdMcs]; omega)

private theorem td_call_gpr0_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc nArgs : Nat} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)}
    (hNone : tdProg.fns sym = none)
    (hExt : (tdEnvCtx (onExit := onExit) pl ctx m pops).calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) :
    ((|==> preFn xs) ∗ (postFn xs [] -∗ wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o) rest env k)) ⊢
    wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0_bupd hNone hExt hArgs hLen
    (bupd_frame_r _ _)
    (by ipm enter as [hp, hw]; ipm goal apply hyp hw; ipm goal exact hp)

private theorem td_call_gpr1_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc nArgs : Nat} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)}
    (hNone : tdProg.fns sym = none)
    (hExt : (tdEnvCtx (onExit := onExit) pl ctx m pops).calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) :
    ((|==> preFn xs) ∗ (∀ₛ r0 : BitVec 64,
      postFn xs [r0] -∗ wpOps (progArch arm64V4Arch .erased tdProg
        (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
        (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
        rest (.int .w64 r0 :: env) k)) ⊢
    wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1_bupd hNone hExt hArgs hLen
    (bupd_frame_r _ _)
    (fun r0 => by
      ipm enter as [hp, hw]
      ipm have hw' from hyp hw with [val r0]
      ipm goal apply hyp hw'; ipm goal exact hp)

private theorem td_call_gpr2_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc nArgs : Nat} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)}
    (hNone : tdProg.fns sym = none)
    (hExt : (tdEnvCtx (onExit := onExit) pl ctx m pops).calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) :
    ((|==> preFn xs) ∗ (∀ₛ r0 r1 : BitVec 64,
      postFn xs [r0, r1] -∗ wpOps (progArch arm64V4Arch .erased tdProg
        (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
        (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
        rest (.int .w64 r1 :: .int .w64 r0 :: env) k)) ⊢
    wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr2_bupd hNone hExt hArgs hLen
    (bupd_frame_r _ _)
    (fun r0 r1 => by
      ipm enter as [hp, hw]
      ipm have hw' from hyp hw with [val r0, val r1]
      ipm goal apply hyp hw'; ipm goal exact hp)

private theorem td_call_sret_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc nArgs : Nat} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (hNone : tdProg.fns sym = none)
    (hExt : (tdEnvCtx (onExit := onExit) pl ctx m pops).calls sym cc (mkV4SretSpec cc nArgs preFn postFn))
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64)) (hLen : xs.length = nArgs) :
    ((|==> preFn sretPtr xs) ∗
      (postFn sretPtr xs -∗ wpOps (progArch arm64V4Arch .erased tdProg
        (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
        (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
        rest env k)) ⊢
    wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_sret_bupd hNone hExt hArgs hLen
    (bupd_frame_r _ _)
    (by ipm enter as [hp, hw]; ipm goal apply hyp hw; ipm goal exact hp)

private theorem td_v5_lift {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (abi : AbiSpec)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl)
    (hStack : cliTryDecryptHs_hints.frameSize + tdMcs m pops ≤ abi.stackNeed)
    (hPreEq : ∀ rb, abi.pre (tdRegsOfGprs (aapcs64GprVals 7 rb)) = abi.pre rb := by intro _; rfl)
    (hPostEq : ∀ rb rb', abi.post (tdRegsOfGprs (aapcs64GprVals 7 rb)) default =
        abi.post rb rb' := by intro _ _; rfl)
    (hBody : ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      TdAbOk ab →
      (ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) ∗
        ptsToUninit (ab 0) 1408) ⊢
      tdWpBlock (onExit := onExit) pl ctx m pops ab
        (fun rets => |==> (allocaRes cliTryDecryptHs_l2.allocas ab ∗
          matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
        (fun rets => |==> (allocaRes cliTryDecryptHs_l2.allocas ab ∗
          matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
        0 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6]) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx abi := by
  have hLinked := td_prog_linked (onExit := onExit) (pl := pl) (ctx := ctx) m pops hcode hven
  have hOk := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := tdEntrySym) (ccId := 0)
    (nArgs := 7) (nRets := 0) (abiSpec := abi) hLinked
    (by dsimp only [tdEnvCtx]; decide) hStack
    (fun xs => abi.pre (tdRegsOfGprs xs))
    (fun xs _ => abi.post (tdRegsOfGprs xs) default)
    (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · refine @wpProgCall_enter SepProp arm64V4Arch .erased tdProg
          (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg
          (fun o _ => onExit o) tdEntrySym 0
          { fn := cliTryDecryptHs_l2, cc := 0, abPred := tdAbPred }
          _ _ _ (by rfl) (by rfl) ?_
        intro ab habPred
        have hmod := tdAbPred_mod16 habPred
        change (ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6])) ∗
            allocaRes cliTryDecryptHs_l2.allocas ab ⊢ _
        refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds cliTryDecryptHs_l2.allocas ab)) ?_
        ipm enter as [[hctx, hpre], [pure hbnd, hall]]
        have habOk : TdAbOk ab := ⟨hmod, hbnd 0 { size := 1408, align := 16 } (by decide)⟩
        ipm have hu consuming hall by (by
          dsimp only [allocaRes, allocaResAux, cliTryDecryptHs_l2]
          ipm enter as [_, [hu, _]]; ipm goal exact hu :
          allocaRes cliTryDecryptHs_l2.allocas ab ⊢ ptsToUninit (ab 0) 1408)
        ipm goal apply by (hBody ab a0 a1 a2 a3 a4 a5 a6 habOk)
        ipm frame
      · simp at hlen)
  exact hOk

private local instance instTdElimBupdStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.store w addrVar valVar :: rest) env k) :=
  instElimBupdWpOpsStore _ _ _ _ _ _ _ _ _ _ _

private local instance instTdElimBupdLoad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.load w addrVar :: rest) env k) :=
  instElimBupdWpOpsLoad _ _ _ _ _ _ _ _ _ _

private local instance instTdElimBupdCall {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k) :=
  instElimBupdWpOpsProgCall arm64V4Arch tdProg (tdEnvCtx (onExit := onExit) pl ctx m pops)
    tdCallCfg ab (fun o _ => onExit o) sym cc argVars rest env k

private local instance instTdElimUninitLoad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (wpOps (progArch arm64V4Arch .erased tdProg
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg (fun o _ => onExit o)) .erased
      (tdEnvCtx (onExit := onExit) pl ctx m pops) tdCallCfg ab (fun o _ => onExit o)
      (.load w addrVar :: rest) env k) :=
  instElimUninitWpOpsLoad _ _ _ _ _ _ _ _ _ _

private theorem td_allocaRes_of_u1408 (ab : AllocaId → BitVec 64) (hab : TdAbOk ab) :
    ptsToUninit (ab 0) 1408 ⊢ allocaRes cliTryDecryptHs_l2.allocas ab := by
  dsimp only [allocaRes, allocaResAux, cliTryDecryptHs_l2]
  ipm enter as hu
  ipm goal split
  · exact hab.2
  · ipm goal split left [hu]
    · ipm goal exact hu
    · dsimp only [allocaResAux]; ipm frame

/-! ## Section 2: Epilogue (`B21`, `B18..19`, `B16..17`, `B15` loop, `B13..14`, `B57..62`) -/

section Epilogue

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (E : TdEnv (ctx := ctx) m F K pops abortPre)
  (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
  [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)]
  (hab : TdAbOk ab)

include E in
private theorem td_blk18_ok (pqrState : List (BitVec 8)) (pa sa : Nat) :
    (ctx ∗ (|==> ptsToUninit (ab 0) 232) ∗ RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
      (|==> ptsToUninit (ab 0 + 256#64) 1152) ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1408) -∗ retPost [])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 18 [] := by
  ipm enter as [pers hctx, hu0, hpqr, hu256, hheap, hcont]
  dsimp only [RustVecU8Own]
  ipm have exists pqrCap, exists pqrPtr, [pure hpqrP, hpqrCap, hpqrPtr, hpqrLen, hpqrBuf] from hyp hpqr
  obtain ⟨_, hpqrLe, hpqr63, hpqrNz, _⟩ := hpqrP
  by_cases hcap0 : pqrCap = 0
  · subst hcap0
    v5_ipm_do prog_enter; prog_steps_block
    v5_ipm_do prog_enter; prog_steps_block
    ipm update hu0 from hyp hu0
    ipm update hu256 from hyp hu256
    ipm update huCap consuming hpqrCap by ptsToU64_to_uninit
    ipm update huPtr consuming hpqrPtr by ptsToU64_to_uninit
    ipm update huLen consuming hpqrLen by ptsToU64_to_uninit
    ipm have hu01 consuming [huCap, huPtr] by u_merge (p := ab 0 + 232#64) (m := 8) (n := 8) (k := 16)
    ipm have hpqrU consuming [hu01, huLen] by u_merge (p := ab 0 + 232#64) (m := 16) (n := 8) (k := 24)
    ipm have h0256 consuming [hu0, hpqrU] by u_merge (p := ab 0) (m := 232) (n := 24) (k := 256)
    ipm have huAll consuming [h0256, hu256] by u_merge (p := ab 0) (m := 256) (n := 1152) (k := 1408)
    ipm goal apply hyp hcont; ipm frame
  · have hpqrBufEq : (if pqrCap = 0 then emp else
        ptsTo pqrPtr .full pqrState ∗
        (if Dfrac.full = Dfrac.full then
          ptsToUninit (pqrPtr + BitVec.ofNat 64 pqrState.length) (pqrCap - pqrState.length) ∗
          m.Block pqrPtr pqrCap else emp)) =
      (ptsTo pqrPtr .full pqrState ∗
        ptsToUninit (pqrPtr + BitVec.ofNat 64 pqrState.length) (pqrCap - pqrState.length) ∗
        m.Block pqrPtr pqrCap) := by simp [hcap0]
    ipm have [hdat, htail, hblk] consuming hpqrBuf by hpqrBufEq
    have hbrF : (BitVec.ofNat 64 pqrCap == 0#64) = false := by
      cases h : (BitVec.ofNat 64 pqrCap == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp h) hcap0
    v5_ipm_do prog_enter; prog_steps_block
    v5_ipm_do simp only [hbrF, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    have hDe := td_ext_dealloc E pqrPtr pqrCap pa sa
    ipm goal apply by (td_call_gpr0_bupd hDe.1 hDe.2 (xs := [pqrPtr, BitVec.ofNat 64 pqrCap, 1#64]) rfl rfl)
    ipm goal split left [hdat, htail, hblk, hheap]
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm update huDat consuming hdat by ptsTo_to_uninit
      ipm have huPqr consuming [huDat, htail] by u_merge (p := pqrPtr) (m := pqrState.length) (n := pqrCap - pqrState.length) (k := pqrCap)
      ipm update intro
      ipm goal split; · exact ⟨rfl, hpqrNz⟩
      ipm frame
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm intro hheap
      v5_ipm_do prog_steps_block
      ipm update hu0 from hyp hu0
      ipm update hu256 from hyp hu256
      ipm update huCap consuming hpqrCap by ptsToU64_to_uninit
      ipm update huPtr consuming hpqrPtr by ptsToU64_to_uninit
      ipm update huLen consuming hpqrLen by ptsToU64_to_uninit
      ipm have hu01 consuming [huCap, huPtr] by u_merge (p := ab 0 + 232#64) (m := 8) (n := 8) (k := 16)
      ipm have hpqrU consuming [hu01, huLen] by u_merge (p := ab 0 + 232#64) (m := 16) (n := 8) (k := 24)
      ipm have h0256 consuming [hu0, hpqrU] by u_merge (p := ab 0) (m := 232) (n := 24) (k := 256)
      ipm have huAll consuming [h0256, hu256] by u_merge (p := ab 0) (m := 256) (n := 1152) (k := 1408)
      ipm goal apply hyp hcont; ipm frame

include E in
private theorem td_blk16_ok (rcPtr : BitVec 64) (rcCap : Nat) (pqrState : List (BitVec 8))
    (pa sa : Nat) (h104 : 104 * rcCap < 2 ^ 63) (hrcNz : rcPtr ≠ 0#64) :
    (ctx ∗ (|==> ptsToUninit (ab 0) 56) ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      (|==> ptsToUninit (ab 0 + 64#64) 168) ∗
      (if rcCap = 0 then emp else ptsToUninit rcPtr (104 * rcCap) ∗ m.Block rcPtr (104 * rcCap)) ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
      (|==> ptsToUninit (ab 0 + 256#64) 1152) ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1408) -∗ retPost [])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 16 [.int .w64 rcPtr] := by
  ipm enter as [pers hctx, hu0, hrcCap, hu64, hrcBuf, hpqr, hu256, hheap, hcont]
  by_cases hcap0 : rcCap = 0
  · subst hcap0
    v5_ipm_do prog_enter; prog_steps_block
    ipm goal apply by (td_blk18_ok E ab retPost tailPost pqrState pa sa)
    ipm frame
    ipm update hu0 from hyp hu0
    ipm update hu64 from hyp hu64
    ipm update hu56 consuming hrcCap by ptsToU64_to_uninit
    ipm have hu064 consuming [hu0, hu56] by u_merge (p := ab 0) (m := 56) (n := 8) (k := 64)
    ipm have hu0232 consuming [hu064, hu64] by u_merge (p := ab 0) (m := 64) (n := 168) (k := 232)
    ipm update intro; ipm goal exact hu0232
  · have hbufEq : (if rcCap = 0 then emp else ptsToUninit rcPtr (104 * rcCap) ∗ m.Block rcPtr (104 * rcCap)) =
        (ptsToUninit rcPtr (104 * rcCap) ∗ m.Block rcPtr (104 * rcCap)) := by simp [hcap0]
    ipm have [hrcU, hrcBlk] consuming hrcBuf by hbufEq
    have hbrF : (BitVec.ofNat 64 rcCap == 0#64) = false := by
      cases h : (BitVec.ofNat 64 rcCap == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp h) hcap0
    v5_ipm_do prog_enter; prog_steps_block
    v5_ipm_do simp only [hbrF, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    have hDe := td_ext_dealloc E rcPtr (104 * rcCap) pa sa
    ipm goal apply by (td_call_gpr0_bupd hDe.1 hDe.2
      (xs := [rcPtr, BitVec.ofNat 64 rcCap * 104#64, 8#64]) rfl rfl)
    ipm goal split left [hrcU, hrcBlk, hheap]
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm update intro; ipm goal split
      · exact ⟨rfl, hrcNz⟩
      ipm frame
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm intro hheap
      v5_ipm_do prog_term
      ipm goal apply by (td_blk18_ok E ab retPost tailPost pqrState pa sa)
      ipm frame
      ipm update hu0 from hyp hu0
      ipm update hu64 from hyp hu64
      ipm update hu56 consuming hrcCap by ptsToU64_to_uninit
      ipm have hu064 consuming [hu0, hu56] by u_merge (p := ab 0) (m := 56) (n := 8) (k := 64)
      ipm have hu0232 consuming [hu064, hu64] by u_merge (p := ab 0) (m := 64) (n := 168) (k := 232)
      ipm update intro; ipm goal exact hu0232

include E in
omit [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] in
private theorem td_blk15_loop_ok (rem : List ProtoChainData) (curPtr rcPtr : BitVec 64)
    (pa sa : Nat) (hrem : rem ≠ []) (hremLen : rem.length < 2 ^ 63) :
    (ctx ∗ ProtoChainSliceOwn m.Block curPtr .full rem ∗ m.Heap pa sa ∗
      ((ptsToUninit curPtr (104 * rem.length) ∗ m.Heap pa sa) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 16 [.int .w64 rcPtr])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 15
      [.int .w64 curPtr, .int .w64 rcPtr, .int .w64 (BitVec.ofNat 64 rem.length)] := by
  induction rem generalizing curPtr with
  | nil => exact absurd rfl hrem
  | cons ch cs ih =>
    ipm enter as [pers hctx, hsl, hheap, hcont]
    dsimp only [ProtoChainSliceOwn]
    ipm have [hch, hcs] from hyp hsl
    v5_ipm_do prog_enter; prog_steps_block
    have hDr := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops)
      6 4 1 0
      (by rw [tdSymAddr_6]; exact E.dropChainOk curPtr ch pa sa)
      (by dsimp only [dropGlueChainSpec, tdMcs]; omega)
    ipm goal apply by (td_call_gpr0_bupd hDr.1 hDr.2 (xs := [curPtr]) rfl rfl)
    ipm goal split left [hch, hheap]
    · dsimp only [tdRegsOfGprs, dropGlueChainSpec]
      ipm update intro; ipm goal split; · exact rfl
      ipm frame
    · dsimp only [tdRegsOfGprs, dropGlueChainSpec]
      ipm intro [hchU, hheap]
      v5_ipm_do prog_steps_block
      cases cs with
      | nil =>
        have hbrF : (BitVec.ofNat 64 ([ch].length) != 1#64) = false := by simp
        v5_ipm_do simp only [hbrF, Bool.false_eq_true, ↓reduceIte]
        ipm goal apply hyp hcont; ipm frame
      | cons ch' cs' =>
        have hbrT : (BitVec.ofNat 64 ((ch :: ch' :: cs').length) != 1#64) = true := by
          have hlt : cs'.length + 2 < 2 ^ 63 := by simpa [List.length_cons] using hremLen
          have hne : BitVec.ofNat 64 ((ch :: ch' :: cs').length) ≠ 1#64 := by
            intro h; have h2 := congrArg BitVec.toNat h
            simp only [List.length_cons, BitVec.toNat_ofNat] at h2; omega
          simp [bne]; exact hne
        have hsub : BitVec.ofNat 64 ((ch :: ch' :: cs').length) - 1#64 =
            BitVec.ofNat 64 (ch' :: cs').length := by
          have hlt : cs'.length + 2 < 2 ^ 63 := by simpa [List.length_cons] using hremLen
          apply BitVec.eq_of_toNat_eq; simp [List.length_cons, BitVec.toNat_sub]; omega
        v5_ipm_do simp only [hbrT, ↓reduceIte]
        have hih := ih (curPtr + 104#64) (by simp) (by simp at hremLen ⊢; omega)
        rw [← hsub] at hih
        ipm goal apply by hih
        ipm frame
        ipm intro [hcsU, hheap]
        ipm have hallU consuming [hchU, hcsU] by
          u_merge (p := curPtr) (m := 104) (n := 104 * (ch' :: cs').length)
            (k := 104 * ((ch' :: cs').length + 1))
        ipm goal apply hyp hcont; ipm frame

include E in
private theorem td_blk13_ok (sretPtr : BitVec 64) (w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrState : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ (|==> ptsToUninit (ab 0) 56) ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      ptsToUninit (ab 0 + 80#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
      ptsToUninit (ab 0 + 256#64) 104 ∗
      ptsTo (ab 0 + 360#64) .full tail40 ∗
      ptsToUninit (ab 0 + 400#64) 1008 ∗ m.Heap pa sa ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40 ∗
        m.Heap pa sa ∗ ptsToUninit (ab 0) 1408) -∗ retPost [])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 13
      [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 w0] := by
  ipm enter as [pers hctx, hsret, hu0, hrcs, hu80, hpqr, hu256, ht, hu400, hheap, hcont]
  dsimp only [VecProtoChainOwn]
  ipm have exists rcCap, exists rcPtr, [pure hrcP, hrcCap, hrcPtr, hrcLen, hrcBuf] from hyp hrcs
  obtain ⟨_, hrcLe, hrc63, h104, hrcNz, _, _⟩ := hrcP
  ipm have [hs0, hs8_48] consuming hsret by u_split (p := sretPtr) (k := 48) (m := 8) (n := 40) (by omega) rfl
  ipm have [hs8, hs24_48] consuming hs8_48 by u_split (p := sretPtr + 8#64) (k := 40) (m := 16) (n := 24) (by omega) rfl
  ipm have [hs24, hs32] consuming hs24_48 by u_split (p := sretPtr + 8#64 + 16#64) (k := 24) (m := 8) (n := 16) (by omega) rfl
  ipm have [hu256_64, hu320_40] consuming hu256 by u_split_ab (p := ab 0) (off := 256) (k := 104) (m := 64) (n := 40) (off2 := 320)
  ipm have [hu320, hu336_24] consuming hu320_40 by u_split_ab (p := ab 0) (off := 320) (k := 40) (m := 16) (n := 24) (off2 := 336)
  ipm have [hu336, hu344] consuming hu336_24 by u_split_ab (p := ab 0) (off := 336) (k := 24) (m := 8) (n := 16) (off2 := 344)
  have htSplit : ptsTo (ab 0 + 360#64) .full tail40 =
      (ptsTo (ab 0 + 360#64) .full (leBytes128 (word128OfBytesLE (tail40.take 16) 0)) ∗
      ptsTo (ab 0 + 376#64) .full (leBytes64 (word64OfBytesLE ((tail40.drop 16).take 8) 0)) ∗
      ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 24) 0))) := by
    rw [leBytes128_word128_exact (by simp [ht40]),
      leBytes64_word64_exact (by simp [ht40]),
      leBytes128_word128_exact (by simp [ht40]),
      AtomSep.ptsTo_split_at (n := 16) (by omega) (by omega),
      ab_add (ab 0) (a := 360) (b := 16) (c := 376),
      AtomSep.ptsTo_split_at (addr := ab 0 + 376#64) (n := 8) (by simp [ht40]) (by simp [ht40]),
      ab_add (ab 0) (a := 376) (b := 8) (c := 384), List.drop_drop]
  ipm have [ht0, ht16, ht24] consuming ht by htSplit
  have hs24Eq : ptsToUninit (sretPtr + 8#64 + 16#64) 8 = ptsToUninit (sretPtr + 24#64) 8 := by
    rw [ab_add sretPtr (a := 8) (b := 16) (c := 24)]
  have hs32Eq : ptsToUninit (sretPtr + 8#64 + 16#64 + 8#64) 16 = ptsToUninit (sretPtr + 32#64) 16 := by
    rw [ab_add sretPtr (a := 8) (b := 16) (c := 24), ab_add sretPtr (a := 24) (b := 8) (c := 32)]
  ipm have hs24' consuming hs24 by hs24Eq
  ipm have hs32' consuming hs32 by hs32Eq
  ipm have hrcPtr' consuming hrcPtr by ptsToU64_ab_add (ab 0) (a := 56) (b := 8) (c := 64)
  have hrcLenEq : ptsToU64 (ab 0 + 56#64 + 16#64) .full (BitVec.ofNat 64 chs.length) =
      ptsToU64 (ab 0 + 64#64 + 8#64) .full (BitVec.ofNat 64 chs.length) := by
    rw [ab_add (ab 0) (a := 56) (b := 16) (c := 72), ← ab_add (ab 0) (a := 64) (b := 8) (c := 72)]
  ipm have hrcLen' consuming hrcLen by hrcLenEq
  have hrcBufClean : (if rcCap = 0 then emp else
      ProtoChainSliceOwn m.Block rcPtr .full chs ∗
      (if Dfrac.full = Dfrac.full then
        ptsToUninit (rcPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
        m.Block rcPtr (104 * rcCap) else emp)) =
    (if rcCap = 0 then emp else
      ProtoChainSliceOwn m.Block rcPtr .full chs ∗
      ptsToUninit (rcPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
      m.Block rcPtr (104 * rcCap)) := by simp
  ipm have hrcBuf0 consuming hrcBuf by hrcBufClean
  v5_ipm_do prog_enter; prog_steps_block
  have hs0Eq : ptsTo sretPtr .full (leBytes64 w0) = ptsToU64 sretPtr .full w0 := rfl
  have hsTail : (ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (tail40.take 16) 0))) ∗
      ptsTo (sretPtr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((tail40.drop 16).take 8) 0))) ∗
      ptsTo (sretPtr + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (tail40.drop 24) 0)))) =
      ptsTo (sretPtr + 8#64) .full tail40 := by
    change (ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE (tail40.take 16) 0)) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE ((tail40.drop 16).take 8) 0)) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 24) 0))) = _
    rw [leBytes128_word128_exact (by simp [ht40]),
      leBytes64_word64_exact (by simp [ht40]),
      leBytes128_word128_exact (by simp [ht40])]
    symm
    rw [AtomSep.ptsTo_split_at (n := 16) (by omega) (by omega),
      ab_add sretPtr (a := 8) (b := 16) (c := 24),
      AtomSep.ptsTo_split_at (addr := sretPtr + 24#64) (n := 8) (by simp [ht40]) (by simp [ht40]),
      ab_add sretPtr (a := 24) (b := 8) (c := 32), List.drop_drop]
  ipm have hs0' consuming H11111 by hs0Eq
  ipm have hsT consuming [H1, H, H11] by hsTail
  have hreclaim256 : (ptsToUninit (ab 0 + 256#64) 64 ∗
      ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE (tail40.take 16) 0)) ∗
      ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((tail40.drop 16).take 8) 0))) ∗
      ptsToUninit (ab 0 + 344#64) 16 ∗
      ptsTo (ab 0 + 360#64) .full (leBytes128 (word128OfBytesLE (tail40.take 16) 0)) ∗
      ptsTo (ab 0 + 376#64) .full (leBytes64 (word64OfBytesLE ((tail40.drop 16).take 8) 0)) ∗
      ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 24) 0)) ∗
      ptsToUninit (ab 0 + 400#64) 1008) ⊢ |==> ptsToUninit (ab 0 + 256#64) 1152 := by
    ipm enter as [a0, a1, a2, a3, a4, a5, a6, a7]
    ipm update u1 consuming a1 by u_reclaim16
    ipm update u2 consuming a2 by (u_reclaim8 (ab 0 + 336#64) _)
    ipm update u4 consuming a4 by u_reclaim16
    ipm update u5 consuming a5 by u_reclaim8
    ipm update u6 consuming a6 by u_reclaim16
    ipm have b1 consuming [a0, u1] by u_merge_ab (p := ab 0) (off := 256) (m := 64) (n := 16) (k := 80) (off2 := 320)
    ipm have b2 consuming [b1, u2] by u_merge_ab (p := ab 0) (off := 256) (m := 80) (n := 8) (k := 88) (off2 := 336)
    ipm have b3 consuming [b2, a3] by u_merge_ab (p := ab 0) (off := 256) (m := 88) (n := 16) (k := 104) (off2 := 344)
    ipm have b4 consuming [b3, u4] by u_merge_ab (p := ab 0) (off := 256) (m := 104) (n := 16) (k := 120) (off2 := 360)
    ipm have b5 consuming [b4, u5] by u_merge_ab (p := ab 0) (off := 256) (m := 120) (n := 8) (k := 128) (off2 := 376)
    ipm have b6 consuming [b5, u6] by u_merge_ab (p := ab 0) (off := 256) (m := 128) (n := 16) (k := 144) (off2 := 384)
    ipm have b7 consuming [b6, a7] by u_merge_ab (p := ab 0) (off := 256) (m := 144) (n := 1008) (k := 1152) (off2 := 400)
    ipm update intro; ipm goal exact b7
  have hreclaim64 : (ptsToU64 (ab 0 + 64#64) .full rcPtr ∗
      ptsToU64 (ab 0 + 64#64 + 8#64) .full (BitVec.ofNat 64 chs.length) ∗
      ptsToUninit (ab 0 + 80#64) 152) ⊢ |==> ptsToUninit (ab 0 + 64#64) 168 := by
    ipm enter as [hp, hl, hu]
    ipm update up consuming hp by ptsToU64_to_uninit
    ipm update ul consuming hl by ptsToU64_to_uninit
    ipm have u16 consuming [up, ul] by u_merge (p := ab 0 + 64#64) (m := 8) (n := 8) (k := 16)
    ipm have u168 consuming [u16, hu] by u_merge_ab (p := ab 0) (off := 64) (m := 16) (n := 152) (k := 168) (off2 := 80)
    ipm update intro; ipm goal exact u168
  ipm have hu256_bupd consuming [hu256_64, H1111, H111, hu344, ht0, ht16, ht24, hu400] by hreclaim256
  ipm have hu64_bupd consuming [hrcPtr', hrcLen', hu80] by hreclaim64
  by_cases hchs0 : chs = []
  · subst hchs0
    have hbufU : (if rcCap = 0 then emp else
        ProtoChainSliceOwn m.Block rcPtr .full [] ∗
        ptsToUninit (rcPtr + BitVec.ofNat 64 (104 * 0)) (104 * (rcCap - 0)) ∗
        m.Block rcPtr (104 * rcCap)) ⊢
      (if rcCap = 0 then emp else ptsToUninit rcPtr (104 * rcCap) ∗ m.Block rcPtr (104 * rcCap)) := by
      split_ifs <;> [exact Entails.rfl; (dsimp only [ProtoChainSliceOwn]; simp; exact Entails.rfl)]
    ipm have hrcBuf' consuming hrcBuf0 by hbufU
    v5_ipm_do simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
    ipm goal apply by (td_blk16_ok E ab retPost tailPost rcPtr rcCap pqrState pa sa h104 hrcNz)
    ipm frame
    ipm intro [hheap, huAll]
    ipm goal apply hyp hcont; ipm frame
  · have hlenPos : 0 < chs.length := List.length_pos_iff.mpr hchs0
    have hcapNe : rcCap ≠ 0 := by omega
    have hbrF : (BitVec.ofNat 64 chs.length == 0#64) = false := by
      cases h : (BitVec.ofNat 64 chs.length == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp h) (by omega)
    have hbufEq : (if rcCap = 0 then emp else
        ProtoChainSliceOwn m.Block rcPtr .full chs ∗
        ptsToUninit (rcPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
        m.Block rcPtr (104 * rcCap)) =
      (ProtoChainSliceOwn m.Block rcPtr .full chs ∗
        ptsToUninit (rcPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
        m.Block rcPtr (104 * rcCap)) := by simp [hcapNe]
    ipm have [hrcSl, hrcTail, hrcBlk] consuming hrcBuf0 by hbufEq
    v5_ipm_do simp only [hbrF, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    ipm goal apply by (td_blk15_loop_ok E ab retPost tailPost chs rcPtr rcPtr pa sa
      hchs0 (by omega))
    ipm frame
    ipm intro [hrcSlU, hheap]
    ipm have hrcFullU consuming [hrcSlU, hrcTail] by
      u_merge (p := rcPtr) (m := 104 * chs.length) (n := 104 * (rcCap - chs.length)) (k := 104 * rcCap)
    have hrcPack : (ptsToUninit rcPtr (104 * rcCap) ∗ m.Block rcPtr (104 * rcCap)) =
        (if rcCap = 0 then emp else ptsToUninit rcPtr (104 * rcCap) ∗ m.Block rcPtr (104 * rcCap)) := by
      simp [hcapNe]
    ipm have hrcBuf' consuming [hrcFullU, hrcBlk] by hrcPack
    ipm goal apply by (td_blk16_ok E ab retPost tailPost rcPtr rcCap pqrState pa sa h104 hrcNz)
    ipm frame
    ipm intro [hheap, huAll]
    ipm goal apply hyp hcont; ipm frame

include E hab in
private theorem td_blk55_ok (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (chs : List ProtoChainData) (pqrState spqrState : List (BitVec 8)) (spqrCap pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspqrLe : spqrState.length ≤ spqrCap) (hspqr63 : spqrCap < 2 ^ 63) (hspqrNz : spqrPtr ≠ 0#64)
    (hpa : mallocPhysCost 23 ≤ pa) (hsa : mallocSlotsCost 23 ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToUninit (ab 0 + 16#64) 12 ∗ ptsToU32 (ab 0 + 28#64) .full msgType32 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗
      ptsToUninit (ab 0 + 48#64) 8 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full chs ∗
      ptsToUninit (ab 0 + 80#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
      ptsToUninit (ab 0 + 256#64) 1152 ∗
      (if spqrCap = 0 then emp else
        ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗
        m.Heap (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23) ∗
        ptsToUninit (ab 0) 1408) -∗ retPost [])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 55
      [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64)] := by
  ipm enter as [pers hctx, hsret, hu0, hspCap, hu16, hmt, hu32, hspPtr, hu48, hrcs, hu80, hpqr, hu256, hspBuf, hheap, hcont]
  v5_ipm_do prog_enter
  have hShim := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops)
    29 15 0 0
    (by rw [tdSymAddr_29]; exact rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hrt)
    (by dsimp only [rustNoAllocShimSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr0_bupd hShim.1 hShim.2 (xs := []) rfl rfl)
  ipm goal split left []
  · dsimp only [tdRegsOfGprs, rustNoAllocShimSpec]; ipm update intro; ipm goal pure
  dsimp only [tdRegsOfGprs, rustNoAllocShimSpec]
  ipm intro _
  v5_ipm_do prog_steps_block
  have hAlloc := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops)
    30 6 2 1
    (by rw [tdSymAddr_30]; exact td_alloc_ok m 23 1 pa sa E.hpl E.hrt E.hm)
    (by dsimp only [tdAllocSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr1_bupd hAlloc.1 hAlloc.2 (xs := [23#64, 1#64]) rfl rfl)
  ipm goal split left [hheap]
  · dsimp only [tdRegsOfGprs, tdAllocSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa, hsa⟩
    ipm frame
  dsimp only [tdRegsOfGprs, tdAllocSpec]
  ipm intro pure msgBuf, [pure hmsgP, hmsgU, hmsgBlk, hheap]
  obtain ⟨hmsgNz, _, hmsgBnd⟩ := hmsgP
  have hmsgNe0 : (msgBuf == 0#64) = false := by
    cases h : (msgBuf == 0#64)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hmsgNz
  v5_ipm_do prog_steps_block
  v5_ipm_do simp only [hmsgNe0, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_pure_n 2
  -- Prepare rodata5 (23 bytes: 0..16 and 15..23), msgBuf (16 + 7), and ab0+360..400
  have hro5_len : lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.length = 23 := by decide
  have hro5_p : (ctx ⊢ ptsTo (tdSymAddr pl 31) .discarded
      (leBytes128 (word128OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 16) 0)) ∗
      ptsTo (tdSymAddr pl 31 + 15#64) .discarded
      (leBytes64 (word64OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.drop 15) 0))) := by
    rw [tdSymAddr_31, leBytes128_word128_exact (by simp [hro5_len]),
      leBytes64_word64_exact (by simp [hro5_len])]
    have hro := E.rodata5
    have h1 : ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id) .discarded
        (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 16) := by
      refine Entails.trans hro ?_
      rw [AtomSep.ptsTo_split_at (n := 16) (by omega) (by omega)]
      ipm enter as [h, _]; ipm goal exact h
    have h2 : ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id + 15#64) .discarded
        (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.drop 15) := by
      refine Entails.trans hro ?_
      rw [AtomSep.ptsTo_split_at (n := 15) (by omega) (by omega)]
      ipm enter as [_, h]; ipm goal exact h
    ipm enter as pers hc
    ipm have x1 borrowing hc by h1
    ipm have x2 borrowing hc by h2
    ipm goal split left [x1]; · ipm goal exact x1
    ipm goal exact x2
  ipm have [hro0, hro15] borrowing hctx by hro5_p
  ipm have [hu256_104, hu360_1048] consuming hu256 by u_split_ab (p := ab 0) (off := 256) (k := 1152) (m := 104) (n := 1048) (off2 := 360)
  ipm have [hu360_8, hu368_1040] consuming hu360_1048 by u_split_ab (p := ab 0) (off := 360) (k := 1048) (m := 8) (n := 1040) (off2 := 368)
  ipm have [hu368_8, hu376_1032] consuming hu368_1040 by u_split_ab (p := ab 0) (off := 368) (k := 1040) (m := 8) (n := 1032) (off2 := 376)
  ipm have [hu376_8, hu384_1024] consuming hu376_1032 by u_split_ab (p := ab 0) (off := 376) (k := 1032) (m := 8) (n := 1024) (off2 := 384)
  ipm have [hu384_1, hu385_1023] consuming hu384_1024 by u_split_ab (p := ab 0) (off := 384) (k := 1024) (m := 1) (n := 1023) (off2 := 385)
  ipm have [hu385_15, hu400_1008] consuming hu385_1023 by u_split_ab (p := ab 0) (off := 385) (k := 1023) (m := 15) (n := 1008) (off2 := 400)
  ipm have [hmsg0_16, hmsg16_7] consuming hmsgU by u_split (p := msgBuf) (k := 23) (m := 16) (n := 7) (by omega) rfl
  ipm update exists pad15, [pure hpad15, hpad15Pts] from hyp hu385_15
  -- Step ops 2..16 of B56 (loads rodata5, stores ab0+360, ab0+368, msgBuf[0..16])
  v5_ipm_do prog_steps_block
  ipm ctx rename H1 to h368
  ipm ctx rename H11 to h360
  -- Split byte 15 out of msgBuf[0..16], reclaim it and merge with msgBuf[16..23] to form 8 bytes at msgBuf+15
  have hmsgSplit15 : ptsTo msgBuf .full
      (leBytes128 (word128OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 16) 0)) ⊢
      ptsTo msgBuf .full (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 15) ∗
      ptsTo (msgBuf + 15#64) .full ((lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 16).drop 15) := by
    rw [leBytes128_word128_exact (by simp [hro5_len]),
      AtomSep.ptsTo_split_at (n := 15) (by simp [hro5_len]) (by simp [hro5_len]),
      List.take_take, Nat.min_eq_left (by omega)]
    exact Entails.rfl
  ipm have [hmsg0_15, hmsg15_1] consuming H by hmsgSplit15
  ipm update hu15_1 consuming hmsg15_1 by ptsTo_to_uninit
  have h15_1_len : ((lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 16).drop 15).length = 1 := by simp [hro5_len]
  have hmsg15_8_eq : (ptsToUninit (msgBuf + 15#64) ((lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 16).drop 15).length ∗
      ptsToUninit (msgBuf + 16#64) 7) ⊢ ptsToUninit (msgBuf + 15#64) 8 := by
    rw [h15_1_len]; exact u_merge_ab (p := msgBuf) (off := 15) (m := 1) (n := 7) (k := 8) (off2 := 16)
  ipm have hmsg15_8 consuming [hu15_1, hmsg16_7] by hmsg15_8_eq
  -- Step remaining ops 17..28 of B56 (stores msgBuf+15, ab0+376, ab0+384, loads ab0+8)
  v5_ipm_do prog_steps_block
  ipm have [pers hctx', _] from hyp H111
  ipm have [pers hctx'', _] from hyp hctx'
  ipm have [pers hctx0, _] from hyp hctx''
  ipm ctx clear [H111, hctx', hctx'']
  -- Reassemble msgBuf (23 bytes) and ab0+360..400 → MacFailSpeOwn wand
  have hmsgJoin : (ptsTo msgBuf .full (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.take 15) ∗
      ptsTo (msgBuf + 15#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.drop 15) 0)))) =
      ptsTo msgBuf .full lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes := by
    change (ptsTo msgBuf .full _ ∗ ptsTo (msgBuf + 15#64) .full (leBytes64 _)) = _
    rw [leBytes64_word64_exact (by simp [hro5_len])]
    symm; exact AtomSep.ptsTo_split_at (n := 15) (by omega) (by omega)
  ipm have hmsgFull consuming [hmsg0_15, H11] by hmsgJoin
  have htail16 : (ptsTo (ab 0 + 384#64) .full (Val.encodeLE .w8 (.int .w8 (msgType32.truncate 8))) ∗
      ptsTo (ab 0 + 385#64) .full pad15) =
      ptsTo (ab 0 + 360#64 + 24#64) .full (msgType32.truncate 8 :: pad15) := by
    rw [ab_add (ab 0) (a := 360) (b := 24) (c := 384)]
    change (ptsTo (ab 0 + 384#64) .full [msgType32.truncate 8] ∗ ptsTo (ab 0 + 385#64) .full pad15) =
      ptsTo (ab 0 + 384#64) .full ([msgType32.truncate 8] ++ pad15)
    rw [AtomSep.ptsTo_append (by simp [hpad15]), List.length_singleton,
      ab_add (ab 0) (a := 384) (b := 1) (c := 385)]
  ipm have ht16 consuming [H, hpad15Pts] by htail16
  have hmsgVec : (ptsTo (ab 0 + 360#64) .full (Val.encodeLE .w64 (.int .w64 23#64)) ∗
      ptsTo (ab 0 + 368#64) .full (Val.encodeLE .w64 (.int .w64 msgBuf)) ∗
      ptsTo (ab 0 + 376#64) .full (Val.encodeLE .w64 (.int .w64 23#64)) ∗
      ptsTo msgBuf .full lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes ∗
      m.Block msgBuf 23) ⊢
      RustVecU8Own m.Block (ab 0 + 360#64) .full lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes := by
    have hlen23 : BitVec.ofNat 64 lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.length = 23#64 := by
      rw [hro5_len]
    ipm enter as [hc, hp, hl, hmb, hblk]
    ipm have hp' consuming hp by (by rw [ab_add (ab 0) (a := 360) (b := 8) (c := 368)]; exact Entails.rfl :
      ptsTo (ab 0 + 368#64) .full (Val.encodeLE .w64 (.int .w64 msgBuf)) ⊢
      ptsTo (ab 0 + 360#64 + 8#64) .full (leBytes64 msgBuf))
    ipm have hl' consuming hl by (by rw [ab_add (ab 0) (a := 360) (b := 16) (c := 376), hlen23]; exact Entails.rfl :
      ptsTo (ab 0 + 376#64) .full (Val.encodeLE .w64 (.int .w64 23#64)) ⊢
      ptsTo (ab 0 + 360#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.length)))
    have hbuf : (ptsTo msgBuf .full lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes ∗ m.Block msgBuf 23) ⊢
        (if (23 : Nat) = 0 then emp else
          ptsTo msgBuf .full lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes ∗
          ptsToUninit (msgBuf + BitVec.ofNat 64 lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.length)
            (23 - lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes.length) ∗
          m.Block msgBuf 23) := by
      rw [hro5_len]; simp only [Nat.sub_self, ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]
      exact Entails.rfl
    ipm have hbuf' consuming [hmb, hblk] by hbuf
    ipm goal apply by (pack_rustVecU8_at m.Block (ab 0 + 360#64) msgBuf 23
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes
      (ab0_off_bound (off := 360) (len := 24) hab (by omega)) (by omega) (by omega) hmsgNz (fun _ => hmsgBnd))
    ipm frame
  ipm have hstrVec consuming [h360, h368, H1, hmsgFull, hmsgBlk] by hmsgVec
  ipm have exists tail40, [pure ht40, ht40Pts, hspeWand] consuming [hstrVec, ht16] by
    (spe_macFail_wand m.Block (ab 0 + 360#64) sretPtr
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes (msgType32.truncate 8 :: pad15)
      hsret48 (by simp [hpad15]))
  have hw0Eq : (9223372036854775832#64 : BitVec 64) = speTagBaseWord + 24#64 := by decide
  have hreclaim0_56 : (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToUninit (ab 0 + 16#64) 12 ∗ ptsToU32 (ab 0 + 28#64) .full msgType32 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr ∗
      ptsToUninit (ab 0 + 48#64) 8) ⊢ |==> ptsToUninit (ab 0) 56 := by
    ipm enter as [u0, c8, u16, m28, u32, p40, u48]
    ipm update u8 consuming c8 by ptsToU64_to_uninit
    ipm update u28 consuming m28 by ptsToU32_to_uninit
    ipm update u40 consuming p40 by ptsToU64_to_uninit
    ipm have a1 consuming [u0, u8] by u_merge (p := ab 0) (m := 8) (n := 8) (k := 16)
    ipm have a2 consuming [a1, u16] by u_merge (p := ab 0) (m := 16) (n := 12) (k := 28)
    ipm have a3 consuming [a2, u28] by u_merge (p := ab 0) (m := 28) (n := 4) (k := 32)
    ipm have a4 consuming [a3, u32] by u_merge (p := ab 0) (m := 32) (n := 8) (k := 40)
    ipm have a5 consuming [a4, u40] by u_merge (p := ab 0) (m := 40) (n := 8) (k := 48)
    ipm have a6 consuming [a5, u48] by u_merge (p := ab 0) (m := 48) (n := 8) (k := 56)
    ipm update intro; ipm goal exact a6
  by_cases hsp0 : spqrCap = 0
  · subst hsp0
    v5_ipm_do simp only [beq_self_eq_true, ↓reduceIte]
    ipm have hu0_56 consuming [hu0, hspCap, hu16, hmt, hu32, hspPtr, hu48] by hreclaim0_56
    have h13 := td_blk13_ok E ab retPost tailPost sretPtr (speTagBaseWord + 24#64) tail40
      chs pqrState (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23) ht40
    rw [← hw0Eq] at h13
    ipm goal apply by h13
    ipm frame
    ipm intro [hs0, hsT, hheap, huAll]
    ipm have hs0' consuming hs0 by (by rw [hw0Eq]; exact Entails.rfl :
      ptsToU64 sretPtr .full 9223372036854775832#64 ⊢ ptsToU64 sretPtr .full (speTagBaseWord + 24#64))
    ipm goal apply hyp hcont
    ipm goal split left [hspeWand, hs0', hsT]
    · ipm goal apply hyp hspeWand; ipm frame
    ipm frame
  · have hspBufEq : (if spqrCap = 0 then emp else
        ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) =
      (ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) := by simp [hsp0]
    ipm have [hspDat, hspTail, hspBlk] consuming hspBuf by hspBufEq
    have hbrF : (BitVec.ofNat 64 spqrCap == 0#64) = false := by
      cases h : (BitVec.ofNat 64 spqrCap == 0#64)
      · rfl
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp h) hsp0
    v5_ipm_do simp only [hbrF, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    have hDe := td_ext_dealloc E spqrPtr spqrCap (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23)
    ipm goal apply by (td_call_gpr0_bupd hDe.1 hDe.2
      (xs := [spqrPtr, BitVec.ofNat 64 spqrCap, 1#64]) rfl rfl)
    ipm goal split left [hspDat, hspTail, hspBlk, hheap]
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm update huDat consuming hspDat by ptsTo_to_uninit
      ipm have huSp consuming [huDat, hspTail] by
        u_merge (p := spqrPtr) (m := spqrState.length) (n := spqrCap - spqrState.length) (k := spqrCap)
      ipm update intro; ipm goal split; · exact ⟨rfl, hspqrNz⟩
      ipm frame
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm intro hheap
      v5_ipm_do prog_term
      ipm have hu0_56 consuming [hu0, hspCap, hu16, hmt, hu32, hspPtr, hu48] by hreclaim0_56
      have h13 := td_blk13_ok E ab retPost tailPost sretPtr (speTagBaseWord + 24#64) tail40
        chs pqrState (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23) ht40
      rw [← hw0Eq] at h13
      ipm goal apply by h13
      ipm frame
      ipm intro [hs0, hsT, hheap, huAll]
      ipm have hs0' consuming hs0 by (by rw [hw0Eq]; exact Entails.rfl :
        ptsToU64 sretPtr .full 9223372036854775832#64 ⊢ ptsToU64 sretPtr .full (speTagBaseWord + 24#64))
      ipm goal apply hyp hcont
      ipm goal split left [hspeWand, hs0', hsT]
      · ipm goal apply hyp hspeWand; ipm frame
      ipm frame

/-! ## Section 3: Stage 1 (`B0 → B1 → B6 → B7 → B8`) -/

omit [SepPersistent ctx] E hab in
private theorem shiftOr_8_bytes {r3 : List (BitVec 8)} {b : BitVec 8} (hr3 : r3.length = 8) :
    ((word64OfBytesLE r3 0 >>> 8) ||| (BitVec.zeroExtend 64 b <<< 56)) =
      word64OfBytesLE (r3.drop 1 ++ [b]) 0 := by
  rcases r3 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp only [List.length_cons, List.length_nil] at hr3; omega) | (
    simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
      word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    bv_solve)

omit [SepPersistent ctx] E hab in
private theorem td_blk6_split_rik (b : BitVec 64) (rb : List (BitVec 8)) (hrb32 : rb.length = 32) :
    ptsTo (b + 400#64 + 2#64) .full rb ⊢
      (ptsTo (b + 402#64) .full (rb.take 4) ∗ ptsTo (b + 406#64) .full ((rb.drop 4).take 2) ∗
        ptsTo (b + 408#64) .full ((rb.drop 6).take 8) ∗ ptsTo (b + 416#64) .full ((rb.drop 14).take 8) ∗
        ptsTo (b + 424#64) .full [rb.getD 22 0#8] ∗ ptsTo (b + 425#64) .full ((rb.drop 23).take 8) ∗
        ptsTo (b + 433#64) .full [rb.getD 31 0#8]) := Entails.of_eq (by
  rw [ab_add b (a := 400) (b := 2) (c := 402),
      ptsTo_split2 (bs := rb) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := rb.drop 4) (n := 2) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := (rb.drop 4).drop 2) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := ((rb.drop 4).drop 2).drop 8) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := (((rb.drop 4).drop 2).drop 8).drop 8) (n := 1) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := ((((rb.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8) (by simp [hrb32]) (by simp [hrb32])]
  have hb22 : (rb.drop 22).take 1 = [rb.getD 22 0#8] := list_take1_drop rb 22 0#8 (by omega)
  have hb31 : rb.drop 31 = [rb.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
    exact list_take1_drop rb 31 0#8 (by omega)
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31])

omit [SepPersistent ctx] E hab in
private theorem td_blk6_resplit_400 (b : BitVec 64) (r2 r3 : List (BitVec 8))
    (hr2 : r2.length = 8) (hr3 : r3.length = 8) :
    (ptsTo (b + 400#64) .full (leBytes64 (word64OfBytesLE r2 0)) ∗
      ptsTo (b + 408#64) .full [(word64OfBytesLE r3 0).truncate 8]) =
    (ptsTo (b + 400#64) .full [r2.getD 0 0#8] ∗
      ptsTo (b + 401#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0))) := by
  rw [leBytes64_word64_exact hr2, word64_trunc8 hr3, leBytes64_word64_exact (by simp [hr2])]
  have hr2_eq : r2 = [r2.getD 0 0#8] ++ r2.drop 1 := by
    conv_lhs => rw [← List.take_append_drop 1 r2]
    congr 1; simpa using list_take1_drop r2 0 0#8 (by omega)
  rw [ptsTo_join_step (by rw [hr2]; bv_omega) (by simp [hr2]),
      show r2 ++ [r3.getD 0 0#8] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) by
        rw [← List.append_assoc, ← hr2_eq], ptsTo_append (by simp [hr2])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

omit [SepPersistent ctx] E hab in
private theorem td_blk6_pack_rik (b : BitVec 64) (remoteIk : IdentityKey)
    (hb : (b + 56#64).toNat + 32 ≤ 2 ^ 64) :
    let rb := remoteIk.publicKey.bytes.toList
    let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
    let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
    let r6 := rb.getD 31 0#8
    (ptsTo (b + 56#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
      ptsTo (b + 60#64) .full (leBytes16 (word16OfBytesLE r1 0)) ∗
      ptsTo (b + 62#64) .full [(word64OfBytesLE r2 0).truncate 8] ∗
      ptsTo (b + 63#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) ∗
      ptsTo (b + 71#64) .full (leBytes64 ((word64OfBytesLE r3 0 >>> 8) ||| (BitVec.zeroExtend 64 r4 <<< 56))) ∗
      ptsTo (b + 79#64) .full (leBytes64 (word64OfBytesLE r5 0)) ∗
      ptsTo (b + 87#64) .full [r6]) ⊢ IdentityKeyAt (b + 56#64) .full remoteIk := by
  intro rb r0 r1 r2 r3 r4 r5 r6
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  dsimp only [IdentityKeyAt, PublicKeyAt]
  rw [word64_trunc8 hr2, shiftOr_8_bytes hr3, leBytes32_word32_exact hr0,
      leBytes16_word16_exact hr1, leBytes64_word64_exact (by simp [hr2]),
      leBytes64_word64_exact (by simp [hr3]), leBytes64_word64_exact hr5]
  refine pure_sepConj_intro_left hb ?_
  have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
    have hr2c : [r2.getD 0 0#8] ++ r2.drop 1 = r2 := by
      conv_rhs => rw [← List.take_append_drop 1 r2]
      congr 1; simpa using (list_take1_drop r2 0 0#8 (by omega)).symm
    have hr3c : [r3.getD 0 0#8] ++ r3.drop 1 = r3 := by
      conv_rhs => rw [← List.take_append_drop 1 r3]
      congr 1; simpa using (list_take1_drop r3 0 0#8 (by omega)).symm
    have hb22 : [r4] = (rb.drop 22).take 1 := (list_take1_drop rb 22 0#8 (by omega)).symm
    have hb31 : [r6] = rb.drop 31 := by
      rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
      exact (list_take1_drop rb 31 0#8 (by omega)).symm
    simp only [List.append_assoc]
    rw [← List.append_assoc [r2.getD 0 0#8], hr2c, ← List.append_assoc [r3.getD 0 0#8], hr3c, hb22, hb31]
    dsimp only [r0, r1, r2, r3, r5]
    rw [show rb.drop 31 = (rb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 23 = (rb.drop 22).drop 1 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 22 = (rb.drop 14).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 14 = (rb.drop 6).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 6 = (rb.drop 4).drop 2 by simp [List.drop_drop], List.take_append_drop,
        List.take_append_drop]
  simp only [← sepConj_assoc]
  rw [ptsTo_join_step (by rw [hr0]; bv_omega) (by simp [hr0, hr1]),
      ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1]),
      ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
      ptsTo_join_step (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
      ptsTo_join_step (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
      ptsTo_join_step (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5]), hcat]
  exact Entails.rfl

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk0_to_8_ok (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63) (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hloc_ok : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem_ok : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk) :
    (ctx ∗ ptsToUninit (ab 0) 1408 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName⌝ -∗
        (ptsToUninit (ab 0) 48 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          |==> ptsToUninit (ab 0 + 56#64) 1352 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 8
          [.int .w64 selfW, .int .w64 sretPtr, .int .w64 (ab 0 + 320#64),
           .int .w64 statePtr, .int .w64 smPtr, .int .w64 (ab 0 + 1280#64),
           .int .w64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32)),
           .int .w64 (BitVec.zeroExtend 64 (sessType.truncate 32)),
           .int .w64 receiverPtr, .int .w64 (ab 0 + 1408#64)])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 0
      [.int .w64 sretPtr, .int .w64 statePtr, .int .w64 senderPtr, .int .w64 receiverPtr,
       .int .w64 smPtr, .int .w64 msgTypeV, .int .w64 sessType] := by
  ipm enter as [pers hctx, huAll, hstate, hsAddr, hrAddr, hk8]
  ipm have [hu0_8, hu8_1400] consuming huAll by u_split_ab0 (p := ab 0) (k := 1408) (m := 8) (n := 1400)
  ipm have [hu8_40, hu48_1360] consuming hu8_1400 by u_split_ab (p := ab 0) (off := 8) (k := 1400) (m := 40) (n := 1360) (off2 := 48)
  ipm have [hu48_8, hu56_1352] consuming hu48_1360 by u_split_ab (p := ab 0) (off := 48) (k := 1360) (m := 8) (n := 1352) (off2 := 56)
  ipm have [hu56_344, hu400_1008] consuming hu56_1352 by u_split_ab (p := ab 0) (off := 56) (k := 1352) (m := 344) (n := 1008) (off2 := 400)
  ipm have [hu400_56, hu456_952] consuming hu400_1008 by u_split_ab (p := ab 0) (off := 400) (k := 1008) (m := 56) (n := 952) (off2 := 456)
  v5_ipm_do prog_enter; prog_steps_block
  ipm ctx rename H to hsender
  ipm ctx rename H1 to h0_8
  have hLoc := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 0 1 1
    (tdSymAddr_abi_sym 0 (E.pext.session_state_local_ik_ok (ab 0 + 400#64) statePtr .full sd))
    (by dsimp only [sessionStateLocalIkSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hLoc.1 hLoc.2 (sretPtr := ab 0 + 400#64) (xs := [statePtr]) rfl rfl)
  ipm goal split left [hu400_56, hstate]
  · dsimp only [tdRegsOfSret, sessionStateLocalIkSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 56) (by omega), hlik_len⟩
    ipm frame
  dsimp only [tdRegsOfSret, sessionStateLocalIkSpec]
  ipm intro [hlikRes, hstate]
  rw [hloc_ok]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
  ipm have exists pad23, [pure hp23, htag, [pure _hlikB, hlikP], hpad23] from hyp hlikRes
  v5_ipm_do prog_pure
  ipm update hu0_8' consuming h0_8 by ptsTo_to_uninit
  ipm have hu0_48 consuming [hu0_8', hu8_40] by u_merge (p := ab 0) (m := 8) (n := 40) (k := 48)
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_false; prog_enter
  -- Step B1: copy localIk to ab0+1280..1312 and call remote_identity_key
  let lb := localIk.publicKey.bytes.toList
  have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
  let l0 := lb.take 4; let l1 := (lb.drop 4).take 3; let l2 := (lb.drop 7).take 8
  let l3 := (lb.drop 15).take 8; let l4 := (lb.drop 23).take 8; let l5 := lb.getD 31 0#8
  have hl0 : l0.length = 4 := by simp [l0, hlb32]
  have hl1 : l1.length = 3 := by simp [l1, hlb32]
  have hl2 : l2.length = 8 := by simp [l2, hlb32]
  have hl3 : l3.length = 8 := by simp [l3, hlb32]
  have hl4 : l4.length = 8 := by simp [l4, hlb32]
  have hsp_l : ptsTo (ab 0 + 400#64 + 1#64) .full localIk.publicKey.bytes.toList ⊢
      (ptsTo (ab 0 + 401#64) .full (leBytes32 (word32OfBytesLE l0 0)) ∗
        ptsTo (ab 0 + 405#64) .full l1 ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE l2 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes64 (word64OfBytesLE l3 0)) ∗
        ptsTo (ab 0 + 424#64) .full (leBytes64 (word64OfBytesLE l4 0)) ∗
        ptsTo (ab 0 + 432#64) .full [l5]) := Entails.of_eq (by
    rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401),
        leBytes32_word32_exact hl0, leBytes64_word64_exact hl2,
        leBytes64_word64_exact hl3, leBytes64_word64_exact hl4,
        show localIk.publicKey.bytes.toList = lb from rfl,
        ptsTo_split2 (bs := lb) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := lb.drop 4) (n := 3) (by simp [hlb32]) (by simp [hlb32]),
        ptsTo_split2 (bs := (lb.drop 4).drop 3) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
        ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
        ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32])]
    have hb31 : lb.drop 31 = [l5] := by
      rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
      exact list_take1_drop lb 31 0#8 (by omega)
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]; rfl)
  ipm have [hl0p, hl1p, hl2p, hl3p, hl4p, hl5p] consuming hlikP by hsp_l
  ipm have [hu456_648, hu1104_304] consuming hu456_952 by u_split_ab (p := ab 0) (off := 456) (k := 952) (m := 648) (n := 304) (off2 := 1104)
  ipm have [hu1104_8, hu1112_296] consuming hu1104_304 by u_split_ab (p := ab 0) (off := 1104) (k := 304) (m := 8) (n := 296) (off2 := 1112)
  ipm have [hu1112_1, hu1113_295] consuming hu1112_296 by u_split_ab (p := ab 0) (off := 1112) (k := 296) (m := 1) (n := 295) (off2 := 1113)
  ipm have [hu1113_167, hu1280_128] consuming hu1113_295 by u_split_ab (p := ab 0) (off := 1113) (k := 295) (m := 167) (n := 128) (off2 := 1280)
  ipm have [hu1280_4, hu1284_124] consuming hu1280_128 by u_split_ab (p := ab 0) (off := 1280) (k := 128) (m := 4) (n := 124) (off2 := 1284)
  ipm have [hu1284_3, hu1287_121] consuming hu1284_124 by u_split_ab (p := ab 0) (off := 1284) (k := 124) (m := 3) (n := 121) (off2 := 1287)
  ipm have [hu1287_8, hu1295_113] consuming hu1287_121 by u_split_ab (p := ab 0) (off := 1287) (k := 121) (m := 8) (n := 113) (off2 := 1295)
  ipm have [hu1295_8, hu1303_105] consuming hu1295_113 by u_split_ab (p := ab 0) (off := 1295) (k := 113) (m := 8) (n := 105) (off2 := 1303)
  ipm have [hu1303_8, hu1311_97] consuming hu1303_105 by u_split_ab (p := ab 0) (off := 1303) (k := 105) (m := 8) (n := 97) (off2 := 1311)
  ipm have [hu1311_1, hu1312_96] consuming hu1311_97 by u_split_ab (p := ab 0) (off := 1311) (k := 97) (m := 1) (n := 96) (off2 := 1312)
  -- Step B1 ops 0..3 (loads ab0+401), then resplit ab0+401..408 as 3 + 4
  v5_ipm_do prog_steps_block
  have h401_re : (ptsTo (ab 0 + 401#64) .full (leBytes32 (word32OfBytesLE l0 0)) ∗
      ptsTo (ab 0 + 405#64) .full l1) =
      (ptsTo (ab 0 + 401#64) .full (lb.take 3) ∗
        ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE ((lb.drop 3).take 4) 0))) := by
    rw [leBytes32_word32_exact hl0, leBytes32_word32_exact (by simp [hlb32]),
        ptsTo_join_step (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
        show l0 ++ l1 = lb.take 3 ++ (lb.drop 3).take 4 by
          dsimp only [l0, l1]
          have h7 : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
            rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          have h7' : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
            rw [← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          rw [← h7, h7'], ptsTo_append (by simp [hlb32])]
    simp [hlb32]
  ipm have [h401_3, h404_4] consuming [hl0p, hl1p] by h401_re
  -- Step B1 ops 4..23 (stores ab0+1280 as 4B, stops before overlapping store at ab0+1283)
  v5_ipm_do prog_steps_block
  have h1280_sp : ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE l0 0))) =
      (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 1283#64) .full (l0.drop 3)) := by
    change ptsTo (ab 0 + 1280#64) .full (leBytes32 (word32OfBytesLE l0 0)) = _
    rw [leBytes32_word32_exact hl0, ptsTo_split2 (bs := l0) (n := 3) (by omega) (by omega),
        show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [h1280_3, h1283_1] consuming H by h1280_sp
  ipm update hu1283_1 consuming h1283_1 by ptsTo_to_uninit
  have hu1283_4_eq : (ptsToUninit (ab 0 + 1283#64) (l0.drop 3).length ∗ ptsToUninit (ab 0 + 1284#64) 3) ⊢
      ptsToUninit (ab 0 + 1283#64) 4 := by
    rw [show (l0.drop 3).length = 1 by simp [hl0]]
    exact u_merge_ab (p := ab 0) (off := 1283) (m := 1) (n := 3) (k := 4) (off2 := 1284)
  ipm have hu1283_4 consuming [hu1283_1, hu1284_3] by hu1283_4_eq
  -- Step B1 ops 24..45 up to call 1 1 (remote_identity_key)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h1303
  ipm ctx rename H1 to h1295
  ipm ctx rename H11 to h1287
  ipm ctx rename H111 to h1104
  ipm ctx rename H1111 to h1311
  ipm ctx rename H11111 to h1112
  ipm ctx rename H111111 to h1283
  have hpack_lik :
      (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗
        ptsTo (ab 0 + 1283#64) .full (leBytes32 (word32OfBytesLE ((lb.drop 3).take 4) 0)) ∗
        ptsTo (ab 0 + 1287#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE l2 0))) ∗
        ptsTo (ab 0 + 1295#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE l3 0))) ∗
        ptsTo (ab 0 + 1303#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE l4 0))) ∗
        ptsTo (ab 0 + 1311#64) .full (Val.encodeLE .w8 (.int .w8 l5))) ⊢
      IdentityKeyAt (ab 0 + 1280#64) .full localIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    change (ptsTo (ab 0 + 1280#64) .full (lb.take 3) ∗
        ptsTo (ab 0 + 1283#64) .full (leBytes32 (word32OfBytesLE ((lb.drop 3).take 4) 0)) ∗
        ptsTo (ab 0 + 1287#64) .full (leBytes64 (word64OfBytesLE l2 0)) ∗
        ptsTo (ab 0 + 1295#64) .full (leBytes64 (word64OfBytesLE l3 0)) ∗
        ptsTo (ab 0 + 1303#64) .full (leBytes64 (word64OfBytesLE l4 0)) ∗
        ptsTo (ab 0 + 1311#64) .full [l5]) ⊢ _
    rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
        leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1280) (len := 32) (by omega)) ?_
    have hb31 : [l5] = lb.drop 31 := by
      rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
      exact (list_take1_drop lb 31 0#8 (by omega)).symm
    have hcat : lb.take 3 ++ (lb.drop 3).take 4 ++ l2 ++ l3 ++ l4 ++ [l5] = lb := by
      rw [hb31]; dsimp only [l2, l3, l4]; simp only [List.append_assoc]
      rw [show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
          show lb.drop 23 = (lb.drop 15).drop 8 by simp [List.drop_drop], List.take_append_drop,
          show lb.drop 15 = (lb.drop 7).drop 8 by simp [List.drop_drop], List.take_append_drop,
          show lb.drop 7 = (lb.drop 3).drop 4 by simp [List.drop_drop], List.take_append_drop,
          List.take_append_drop]
    simp only [← sepConj_assoc]
    rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
        ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
        ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
        ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
        ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4]), hcat]
    exact Entails.rfl
  ipm have hlikAt1280 consuming [h1280_3, h1283, h1287, h1295, h1303, h1311] by hpack_lik
  have hRem := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 1 1 1
    (tdSymAddr_abi_sym 1 (E.pext.session_state_remote_ik_ok (ab 0 + 400#64) statePtr .full sd))
    (by dsimp only [sessionStateRemoteIkSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hRem.1 hRem.2 (sretPtr := ab 0 + 400#64) (xs := [statePtr]) rfl rfl)
  ipm goal split left [htag, h401_3, h404_4, hl2p, hl3p, hl4p, hl5p, hpad23, hstate]
  · dsimp only [tdRegsOfSret, sessionStateRemoteIkSpec]
    ipm update r400 consuming htag by ptsTo_to_uninit
    ipm update r401 consuming h401_3 by ptsTo_to_uninit
    ipm update r404 consuming h404_4 by ptsTo_to_uninit
    ipm update r408 consuming hl2p by ptsTo_to_uninit
    ipm update r416 consuming hl3p by ptsTo_to_uninit
    ipm update r424 consuming hl4p by ptsTo_to_uninit
    ipm update r432 consuming hl5p by ptsTo_to_uninit
    ipm update r433 consuming hpad23 by ptsTo_to_uninit
    have hre400 : (ptsToUninit (ab 0 + 400#64) 1 ∗ ptsToUninit (ab 0 + 401#64) (lb.take 3).length ∗
        ptsToUninit (ab 0 + 404#64) (leBytes32 (word32OfBytesLE ((lb.drop 3).take 4) 0)).length ∗
        ptsToUninit (ab 0 + 408#64) (leBytes64 (word64OfBytesLE l2 0)).length ∗
        ptsToUninit (ab 0 + 416#64) (leBytes64 (word64OfBytesLE l3 0)).length ∗
        ptsToUninit (ab 0 + 424#64) (leBytes64 (word64OfBytesLE l4 0)).length ∗
        ptsToUninit (ab 0 + 432#64) 1 ∗ ptsToUninit (ab 0 + 400#64 + 33#64) pad23.length) ⊢
        ptsToUninit (ab 0 + 400#64) 56 := by
      rw [show (lb.take 3).length = 3 by simp [hlb32],
          leBytes32_word32_exact (by simp [hlb32]), show ((lb.drop 3).take 4).length = 4 by simp [hlb32],
          leBytes64_word64_exact hl2, hl2, leBytes64_word64_exact hl3, hl3,
          leBytes64_word64_exact hl4, hl4, hp23.2, ab_add (ab 0) (a := 400) (b := 33) (c := 433)]
      ipm enter as [a0, a1, a2, a3, a4, a5, a6, a7]
      ipm have b1 consuming [a0, a1] by u_merge_ab (p := ab 0) (off := 400) (m := 1) (n := 3) (k := 4) (off2 := 401)
      ipm have b2 consuming [b1, a2] by u_merge_ab (p := ab 0) (off := 400) (m := 4) (n := 4) (k := 8) (off2 := 404)
      ipm have b3 consuming [b2, a3] by u_merge_ab (p := ab 0) (off := 400) (m := 8) (n := 8) (k := 16) (off2 := 408)
      ipm have b4 consuming [b3, a4] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 8) (k := 24) (off2 := 416)
      ipm have b5 consuming [b4, a5] by u_merge_ab (p := ab 0) (off := 400) (m := 24) (n := 8) (k := 32) (off2 := 424)
      ipm have b6 consuming [b5, a6] by u_merge_ab (p := ab 0) (off := 400) (m := 32) (n := 1) (k := 33) (off2 := 432)
      ipm have b7 consuming [b6, a7] by u_merge_ab (p := ab 0) (off := 400) (m := 33) (n := 23) (k := 56) (off2 := 433)
      ipm goal exact b7
    ipm have hu400_56 consuming [r400, r401, r404, r408, r416, r424, r432, r433] by hre400
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 56) (by omega), hrik_len⟩
    ipm frame
  dsimp only [tdRegsOfSret, sessionStateRemoteIkSpec]
  ipm intro [hremRes, hstate]
  simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_ok, Except.map]
  dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
  ipm have exists pad22, [pure hp22, ht0, ht1, [pure _hrikB, hrikP], hpad22] from hyp hremRes
  -- Reclaim dead spills h1104 and h1112 at B1's Op.load, then branch to B6
  v5_ipm_do prog_pure
  ipm update hu1104' consuming h1104 by ptsTo_to_uninit
  ipm update hu1112' consuming h1112 by ptsTo_to_uninit
  ipm have hu456_656 consuming [hu456_648, hu1104'] by u_merge_ab (p := ab 0) (off := 456) (m := 648) (n := 8) (k := 656) (off2 := 1104)
  ipm have hu456_657 consuming [hu456_656, hu1112'] by u_merge_ab (p := ab 0) (off := 456) (m := 656) (n := 1) (k := 657) (off2 := 1112)
  ipm have hu456_824 consuming [hu456_657, hu1113_167] by u_merge_ab (p := ab 0) (off := 456) (m := 657) (n := 167) (k := 824) (off2 := 1113)
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_true; prog_enter
  -- Step B6: split remoteIk bytes, copy pieces, branch to B7
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
  let r6 := rb.getD 31 0#8
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  have hrikFmt : ptsTo (ab 0 + 400#64 + 2#64) .full rb ⊢
      (ptsTo (ab 0 + 402#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
        ptsTo (ab 0 + 406#64) .full (leBytes16 (word16OfBytesLE r1 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE r2 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes64 (word64OfBytesLE r3 0)) ∗
        ptsTo (ab 0 + 424#64) .full [r4] ∗
        ptsTo (ab 0 + 425#64) .full (leBytes64 (word64OfBytesLE r5 0)) ∗
        ptsTo (ab 0 + 433#64) .full [r6]) := by
    rw [leBytes32_word32_exact hr0, leBytes16_word16_exact hr1,
        leBytes64_word64_exact hr2, leBytes64_word64_exact hr3, leBytes64_word64_exact hr5]
    exact td_blk6_split_rik (ab 0) rb hrb32
  ipm have [hr0p, hr1p, hr2p, hr3p, hr4p, hr5p, hr6p] consuming hrikP by hrikFmt
  ipm have ht1' consuming ht1 by (by rw [ab_add (ab 0) (a := 400) (b := 1) (c := 401)]; exact Entails.rfl :
    ptsTo (ab 0 + 400#64 + 1#64) .full [1#8] ⊢ ptsTo (ab 0 + 401#64) .full [1#8])
  ipm have hpad22' consuming hpad22 by (by rw [ab_add (ab 0) (a := 400) (b := 34) (c := 434)]; exact Entails.rfl :
    ptsTo (ab 0 + 400#64 + 34#64) .full pad22 ⊢ ptsTo (ab 0 + 434#64) .full pad22)
  ipm have [hu56_296, hu352_48] consuming hu56_344 by u_split_ab (p := ab 0) (off := 56) (k := 344) (m := 296) (n := 48) (off2 := 352)
  ipm have [hu352_8, hu360_40] consuming hu352_48 by u_split_ab (p := ab 0) (off := 352) (k := 48) (m := 8) (n := 40) (off2 := 360)
  ipm have [hu360_1, hu361_39] consuming hu360_40 by u_split_ab (p := ab 0) (off := 360) (k := 40) (m := 1) (n := 39) (off2 := 361)
  ipm have [hu456_520, hu976_304] consuming hu456_824 by u_split_ab (p := ab 0) (off := 456) (k := 824) (m := 520) (n := 304) (off2 := 976)
  ipm have [hu976_4, hu980_300] consuming hu976_304 by u_split_ab (p := ab 0) (off := 976) (k := 304) (m := 4) (n := 300) (off2 := 980)
  ipm have [hu980_2, hu982_298] consuming hu980_300 by u_split_ab (p := ab 0) (off := 980) (k := 300) (m := 2) (n := 298) (off2 := 982)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h360_1
  ipm ctx rename H1 to h352_8
  ipm ctx rename H11 to h980_2
  ipm ctx rename H111 to h976_4
  v5_ipm_do prog_branch_false; prog_enter; prog_pure
  -- Reclaim ab0+400..456 and split into 8 + 1 + 47, split ab0+56..88 for B7
  ipm update u400 consuming ht0 by ptsTo_to_uninit
  ipm update u401 consuming ht1' by ptsTo_to_uninit
  ipm update u402 consuming hr0p by ptsTo_to_uninit
  ipm update u406 consuming hr1p by ptsTo_to_uninit
  ipm update u408 consuming hr2p by ptsTo_to_uninit
  ipm update u416 consuming hr3p by ptsTo_to_uninit
  ipm update u424 consuming hr4p by ptsTo_to_uninit
  ipm update u425 consuming hr5p by ptsTo_to_uninit
  ipm update u433 consuming hr6p by ptsTo_to_uninit
  ipm update u434 consuming hpad22' by ptsTo_to_uninit
  have hre400_56 : (ptsToUninit (ab 0 + 400#64) 1 ∗ ptsToUninit (ab 0 + 401#64) 1 ∗
      ptsToUninit (ab 0 + 402#64) (leBytes32 (word32OfBytesLE r0 0)).length ∗
      ptsToUninit (ab 0 + 406#64) (leBytes16 (word16OfBytesLE r1 0)).length ∗
      ptsToUninit (ab 0 + 408#64) (leBytes64 (word64OfBytesLE r2 0)).length ∗
      ptsToUninit (ab 0 + 416#64) (leBytes64 (word64OfBytesLE r3 0)).length ∗
      ptsToUninit (ab 0 + 424#64) 1 ∗
      ptsToUninit (ab 0 + 425#64) (leBytes64 (word64OfBytesLE r5 0)).length ∗
      ptsToUninit (ab 0 + 433#64) 1 ∗ ptsToUninit (ab 0 + 434#64) pad22.length) ⊢
      ptsToUninit (ab 0 + 400#64) 56 := by
    rw [leBytes32_word32_exact hr0, hr0, leBytes16_word16_exact hr1, hr1,
        leBytes64_word64_exact hr2, hr2, leBytes64_word64_exact hr3, hr3,
        leBytes64_word64_exact hr5, hr5, hp22.2]
    ipm enter as [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
    ipm have b1 consuming [a0, a1] by u_merge_ab (p := ab 0) (off := 400) (m := 1) (n := 1) (k := 2) (off2 := 401)
    ipm have b2 consuming [b1, a2] by u_merge_ab (p := ab 0) (off := 400) (m := 2) (n := 4) (k := 6) (off2 := 402)
    ipm have b3 consuming [b2, a3] by u_merge_ab (p := ab 0) (off := 400) (m := 6) (n := 2) (k := 8) (off2 := 406)
    ipm have b4 consuming [b3, a4] by u_merge_ab (p := ab 0) (off := 400) (m := 8) (n := 8) (k := 16) (off2 := 408)
    ipm have b5 consuming [b4, a5] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 8) (k := 24) (off2 := 416)
    ipm have b6 consuming [b5, a6] by u_merge_ab (p := ab 0) (off := 400) (m := 24) (n := 1) (k := 25) (off2 := 424)
    ipm have b7 consuming [b6, a7] by u_merge_ab (p := ab 0) (off := 400) (m := 25) (n := 8) (k := 33) (off2 := 425)
    ipm have b8 consuming [b7, a8] by u_merge_ab (p := ab 0) (off := 400) (m := 33) (n := 1) (k := 34) (off2 := 433)
    ipm have b9 consuming [b8, a9] by u_merge_ab (p := ab 0) (off := 400) (m := 34) (n := 22) (k := 56) (off2 := 434)
    ipm goal exact b9
  ipm have hu400_56 consuming [u400, u401, u402, u406, u408, u416, u424, u425, u433, u434] by hre400_56
  ipm have [hu400_8, hu408_48] consuming hu400_56 by u_split_ab (p := ab 0) (off := 400) (k := 56) (m := 8) (n := 48) (off2 := 408)
  ipm have [hu408_1, hu409_47] consuming hu408_48 by u_split_ab (p := ab 0) (off := 408) (k := 48) (m := 1) (n := 47) (off2 := 409)
  ipm have [hu56_4, hu60_292] consuming hu56_296 by u_split_ab (p := ab 0) (off := 56) (k := 296) (m := 4) (n := 292) (off2 := 60)
  ipm have [hu60_2, hu62_290] consuming hu60_292 by u_split_ab (p := ab 0) (off := 60) (k := 292) (m := 2) (n := 290) (off2 := 62)
  ipm have [hu62_1, hu63_289] consuming hu62_290 by u_split_ab (p := ab 0) (off := 62) (k := 290) (m := 1) (n := 289) (off2 := 63)
  ipm have [hu63_8, hu71_281] consuming hu63_289 by u_split_ab (p := ab 0) (off := 63) (k := 289) (m := 8) (n := 281) (off2 := 71)
  ipm have [hu71_8, hu79_273] consuming hu71_281 by u_split_ab (p := ab 0) (off := 71) (k := 281) (m := 8) (n := 273) (off2 := 79)
  ipm have [hu79_8, hu87_265] consuming hu79_273 by u_split_ab (p := ab 0) (off := 79) (k := 273) (m := 8) (n := 265) (off2 := 87)
  ipm have [hu87_1, hu88_264] consuming hu87_265 by u_split_ab (p := ab 0) (off := 87) (k := 265) (m := 1) (n := 264) (off2 := 88)
  -- Step B7 ops 1..25 (stores ab0+408, ab0+400, ab0+56, stops before load at ab0+401)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h56_4
  ipm ctx rename H1 to h400_8
  ipm ctx rename H11 to h408_1
  ipm have [h400_1, h401_8] consuming [h400_8, h408_1] by (td_blk6_resplit_400 (ab 0) r2 r3 hr2 hr3)
  -- Step B7 ops 26..48 up to call 3 2 (is_same_account)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h87_1
  ipm ctx rename H1 to h79_8
  ipm ctx rename H11 to h63_8
  ipm ctx rename H111 to h60_2
  ipm ctx rename H1111 to h71_8
  ipm ctx rename H11111 to h62_1
  ipm have hrikAt56 consuming [H11111113, h60_2, h62_1, h63_8, h71_8, h79_8, h87_1] by
    (td_blk6_pack_rik (ab 0) remoteIk (ab0_off_bound hab (off := 56) (len := 32) (by omega)))
  have hSame := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 3 2 4 1
    (tdSymAddr_abi_sym 3 (E.pext.identity_key_same_account_ok (ab 0 + 1280#64) receiverPtr (ab 0 + 56#64) senderPtr
      .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32))
    (by dsimp only [identityKeyIsSameAccountSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr1_bupd hSame.1 hSame.2
    (xs := [ab 0 + 1280#64, receiverPtr, ab 0 + 56#64, senderPtr]) rfl rfl)
  ipm goal split left [H161, hrAddr, hrikAt56, hsAddr]
  · dsimp only [tdRegsOfGprs, identityKeyIsSameAccountSpec, IdentityKeyAt, PublicKeyAt]
    ipm update intro; ipm goal split; · exact ⟨rfl, rfl, rfl, rfl⟩
    ipm goal split left [H161]
    · ipm goal split; · exact ab0_off_bound hab (off := 1280) (len := 32) (by omega)
      ipm goal exact H161
    ipm frame
  dsimp only [tdRegsOfGprs, identityKeyIsSameAccountSpec]
  ipm intro pure resW, [pure hresW, hlikAt1280, hrAddr, hrikAt56, hsAddr]
  v5_ipm_do prog_steps_block
  have heval_eq : evalIsSelfSend sd recipientName senderName =
      isSameAccountBool localIk recipientName remoteIk senderName := by
    unfold evalIsSelfSend; rw [hloc_ok]; dsimp only
    simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_ok]
  have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
      evalIsSelfSend sd recipientName senderName := by
    rw [heval_eq, zext64_trunc32, hresW]
    cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
  have hreAll : (IdentityKeyAt (ab 0 + 56#64) .full remoteIk ∗ ptsToUninit (ab 0 + 88#64) 264 ∗
      ptsTo (ab 0 + 352#64) .full (leBytes64 (word64OfBytesLE r5 0)) ∗
      ptsTo (ab 0 + 360#64) .full [r6] ∗
      ptsToUninit (ab 0 + 361#64) 39 ∗ ptsTo (ab 0 + 400#64) .full [r2.getD 0 0#8] ∗
      ptsTo (ab 0 + 401#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) ∗
      ptsToUninit (ab 0 + 409#64) 47 ∗ ptsToUninit (ab 0 + 456#64) 520 ∗
      ptsTo (ab 0 + 976#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
      ptsTo (ab 0 + 980#64) .full (leBytes16 (word16OfBytesLE r1 0)) ∗
      ptsToUninit (ab 0 + 982#64) 298 ∗ IdentityKeyAt (ab 0 + 1280#64) .full localIk ∗
      ptsToUninit (ab 0 + 1312#64) 96) ⊢ |==> ptsToUninit (ab 0 + 56#64) 1352 := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    ipm enter as [[pure _, p56], u88, p352, p360, u361, p400, p401, u409, u456, p976, p980, u982, [pure _, p1280], u1312]
    ipm update u56 consuming p56 by ptsTo_to_uninit
    ipm update u352 consuming p352 by ptsTo_to_uninit
    ipm update u360 consuming p360 by ptsTo_to_uninit
    ipm update u400 consuming p400 by ptsTo_to_uninit
    ipm update u401 consuming p401 by ptsTo_to_uninit
    ipm update u976 consuming p976 by ptsTo_to_uninit
    ipm update u980 consuming p980 by ptsTo_to_uninit
    ipm update u1280 consuming p1280 by ptsTo_to_uninit
    have h352l : (leBytes64 (word64OfBytesLE r5 0)).length = 8 := by rw [leBytes64_word64_exact hr5, hr5]
    have h401l : (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)).length = 8 := by
      rw [leBytes64_word64_exact (by simp [hr2])]; simp [hr2]
    have h976l : (leBytes32 (word32OfBytesLE r0 0)).length = 4 := by rw [leBytes32_word32_exact hr0, hr0]
    have h980l : (leBytes16 (word16OfBytesLE r1 0)).length = 2 := by rw [leBytes16_word16_exact hr1, hr1]
    rw [remoteIk.publicKey.bytes.toList_length, localIk.publicKey.bytes.toList_length, h352l, h401l, h976l, h980l]
    ipm have a1 consuming [u56, u88] by u_merge_ab (p := ab 0) (off := 56) (m := 32) (n := 264) (k := 296) (off2 := 88)
    ipm have a2 consuming [a1, u352] by u_merge_ab (p := ab 0) (off := 56) (m := 296) (n := 8) (k := 304) (off2 := 352)
    ipm have a3 consuming [a2, u360] by u_merge_ab (p := ab 0) (off := 56) (m := 304) (n := 1) (k := 305) (off2 := 360)
    ipm have a4 consuming [a3, u361] by u_merge_ab (p := ab 0) (off := 56) (m := 305) (n := 39) (k := 344) (off2 := 361)
    ipm have a5 consuming [a4, u400] by u_merge_ab (p := ab 0) (off := 56) (m := 344) (n := 1) (k := 345) (off2 := 400)
    ipm have a6 consuming [a5, u401] by u_merge_ab (p := ab 0) (off := 56) (m := 345) (n := 8) (k := 353) (off2 := 401)
    ipm have a7 consuming [a6, u409] by u_merge_ab (p := ab 0) (off := 56) (m := 353) (n := 47) (k := 400) (off2 := 409)
    ipm have a8 consuming [a7, u456] by u_merge_ab (p := ab 0) (off := 56) (m := 400) (n := 520) (k := 920) (off2 := 456)
    ipm have a9 consuming [a8, u976] by u_merge_ab (p := ab 0) (off := 56) (m := 920) (n := 4) (k := 924) (off2 := 976)
    ipm have a10 consuming [a9, u980] by u_merge_ab (p := ab 0) (off := 56) (m := 924) (n := 2) (k := 926) (off2 := 980)
    ipm have a11 consuming [a10, u982] by u_merge_ab (p := ab 0) (off := 56) (m := 926) (n := 298) (k := 1224) (off2 := 982)
    ipm have a12 consuming [a11, u1280] by u_merge_ab (p := ab 0) (off := 56) (m := 1224) (n := 32) (k := 1256) (off2 := 1280)
    ipm have a13 consuming [a12, u1312] by u_merge_ab (p := ab 0) (off := 56) (m := 1256) (n := 96) (k := 1352) (off2 := 1312)
    ipm update intro; ipm goal exact a13
  ipm have hu56_1352 consuming [hrikAt56, hu88_264, H111111, H111112, hu361_39, h400_1, h401_8,
    hu409_47, hu456_520, h976_4, h980_2, hu982_298, hlikAt1280, hu1312_96] by hreAll
  ipm have hk8' from hyp hk8 with [val (BitVec.zeroExtend 64 (resW.truncate 32)), proof hres_bool]
  ipm goal apply hyp hk8'; ipm frame

/-! ## Section 4: Stage 2a (`B8 → B9 → B22 → B30 → B31 → B45`) -/

omit [SepPersistent ctx] E hab [∀ rv, ElimBupd (retPost rv)] in
private theorem td_split_208_16_w128 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo (b + 456#64) .full (bs.drop 48) =
      (ptsTo (b + 456#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (b + 472#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (b + 488#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (b + 504#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (b + 520#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (b + 536#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (b + 552#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (b + 568#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (b + 584#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (b + 600#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (b + 616#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 208).take 16) 0)) ∗
        ptsTo (b + 632#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 224).take 16) 0)) ∗
        ptsTo (b + 648#64) .full (leBytes128 (word128OfBytesLE (bs.drop 240) 0))) := by
  have hcl : ∀ k, k + 16 ≤ 256 → ((bs.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
  rw [leBytes128_word128_exact (hcl 48 (by decide)), leBytes128_word128_exact (hcl 64 (by decide)),
      leBytes128_word128_exact (hcl 80 (by decide)), leBytes128_word128_exact (hcl 96 (by decide)),
      leBytes128_word128_exact (hcl 112 (by decide)), leBytes128_word128_exact (hcl 128 (by decide)),
      leBytes128_word128_exact (hcl 144 (by decide)), leBytes128_word128_exact (hcl 160 (by decide)),
      leBytes128_word128_exact (hcl 176 (by decide)), leBytes128_word128_exact (hcl 192 (by decide)),
      leBytes128_word128_exact (hcl 208 (by decide)), leBytes128_word128_exact (hcl 224 (by decide)),
      leBytes128_word128_exact (by simp [h256] : (bs.drop 240).length = 16)]
  exact ptsTo_split_208_16_ab0 b bs h256

omit [SepPersistent ctx] E hab [∀ rv, ElimBupd (retPost rv)] in
private theorem td_join_256_16R (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (ptsTo (b + 64#64) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (b + 80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (b + 96#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (b + 112#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (b + 128#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (b + 144#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (b + 160#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (b + 176#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (b + 192#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (b + 208#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (b + 224#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (b + 240#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (b + 256#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (b + 272#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 208).take 16) 0)) ∗
      ptsTo (b + 288#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 224).take 16) 0)) ∗
      ptsTo (b + 304#64) .full (leBytes128 (word128OfBytesLE (bs.drop 240) 0))) ⊢
      ptsTo (b + 64#64) .full bs := by
  simp only [← sepConj_assoc]
  exact ptsTo_join_256_16L_w128_ab0 b bs h256

omit [SepPersistent ctx] E hab [∀ rv, ElimBupd (retPost rv)] in
private theorem td_cut_tr (b w0 : BitVec 64) (tr256 : List (BitVec 8)) (htr256 : tr256.length = 256)
    (tr : TripleRatchet (List (BitVec 8))) (block : BitVec 64 → Nat → SepProp) (G : SepProp) :
    (ptsTo (b + 56#64) .full (leBytes64 w0) ∗
      ptsTo (b + 64#64) .full (leBytes128 (word128OfBytesLE (tr256.take 16) 0)) ∗
      ptsTo (b + 80#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 16).take 16) 0)) ∗
      ptsTo (b + 96#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 32).take 16) 0)) ∗
      ptsTo (b + 112#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 48).take 16) 0)) ∗
      ptsTo (b + 128#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 64).take 16) 0)) ∗
      ptsTo (b + 144#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 80).take 16) 0)) ∗
      ptsTo (b + 160#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 96).take 16) 0)) ∗
      ptsTo (b + 176#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 112).take 16) 0)) ∗
      ptsTo (b + 192#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 128).take 16) 0)) ∗
      ptsTo (b + 208#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 144).take 16) 0)) ∗
      ptsTo (b + 224#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 160).take 16) 0)) ∗
      ptsTo (b + 240#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 176).take 16) 0)) ∗
      ptsTo (b + 256#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 192).take 16) 0)) ∗
      ptsTo (b + 272#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 208).take 16) 0)) ∗
      ptsTo (b + 288#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 224).take 16) 0)) ∗
      ptsTo (b + 304#64) .full (leBytes128 (word128OfBytesLE (tr256.drop 240) 0)) ∗
      ((ptsToU64 (b + 56#64) .full w0 ∗ ptsTo (b + 56#64 + 8#64) .full tr256) -∗
        TripleRatchetOwn block (b + 56#64) .full tr) ∗
      (TripleRatchetOwn block (b + 56#64) .full tr -∗ G)) ⊢ G := by
  ipm enter as [hw0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hwand, hk]
  ipm have h256 consuming [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] by
    (td_join_256_16R b tr256 htr256)
  ipm have h256' consuming h256 by (by rw [ab_add b (a := 56) (b := 8) (c := 64)]; exact Entails.rfl :
    ptsTo (b + 64#64) .full tr256 ⊢ ptsTo (b + 56#64 + 8#64) .full tr256)
  ipm goal apply hyp hk
  ipm goal apply hyp hwand
  dsimp only [ptsToU64]; ipm frame

omit [SepPersistent ctx] E hab [∀ rv, ElimBupd (retPost rv)] in
private theorem td_cut_ent {P Q G : SepProp} (h : P ⊢ Q) : (P ∗ (Q -∗ G)) ⊢ G := by
  ipm enter as [hp, hk]
  ipm have hq consuming hp by h
  ipm goal apply hyp hk; ipm goal exact hq

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk8_to_45_ok (selfW sretPtr statePtr smPtr msgType32 sessType32 receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind_none : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk)) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
      |==> ptsToUninit (ab 0 + 56#64) 1352 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ m.Heap pa sa ∗
      (∀ₛ (pa2 sa2 : Nat),
        ⌜pa - 2 * pops.callPhys ≤ pa2 ∧ sa - 2 * pops.callSlots ≤ sa2⌝ -∗
        (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 40#64) .full sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗ ptsToUninit (ab 0 + 472#64) 936 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ m.Heap pa2 sa2) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 45
          [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr,
           .int .w64 smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 msgType32,
           .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 8
      [.int .w64 selfW, .int .w64 sretPtr, .int .w64 (ab 0 + 320#64),
       .int .w64 statePtr, .int .w64 smPtr, .int .w64 (ab 0 + 1280#64),
       .int .w64 msgType32, .int .w64 sessType32,
       .int .w64 receiverPtr, .int .w64 (ab 0 + 1408#64)] := by
  ipm enter as [pers hctx, hu0_48, hsender, hu56b, hstate, hsmPk, hsmCnt, hheap, hk45]
  v5_ipm_do prog_enter; prog_steps_block
  ipm update hu56_1352 from hyp hu56b
  ipm have [hu56_344, hu400_1008] consuming hu56_1352 by u_split_ab (p := ab 0) (off := 56) (k := 1352) (m := 344) (n := 1008) (off2 := 400)
  ipm have [hu400_264, hu664_744] consuming hu400_1008 by u_split_ab (p := ab 0) (off := 400) (k := 1008) (m := 264) (n := 744) (off2 := 664)
  ipm have [hu664_616, hu1280_128] consuming hu664_744 by u_split_ab (p := ab 0) (off := 664) (k := 744) (m := 616) (n := 128) (off2 := 1280)
  ipm have [hu1280_16, hu1296_112] consuming hu1280_128 by u_split_ab (p := ab 0) (off := 1280) (k := 128) (m := 16) (n := 112) (off2 := 1296)
  ipm have [hu1296_16, hu1312_96] consuming hu1296_112 by u_split_ab (p := ab 0) (off := 1296) (k := 112) (m := 16) (n := 96) (off2 := 1312)
  ipm have [hu1312_16, hu1328_80] consuming hu1312_96 by u_split_ab (p := ab 0) (off := 1312) (k := 96) (m := 16) (n := 80) (off2 := 1328)
  -- Call 4 3: from_session_state (sret = ab0+400, args = [statePtr, selfW])
  have hFrom := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 4 3 2
    (tdSymAddr_abi_sym 4 (E.pext.tr_from_session_ok (ab 0 + 400#64) statePtr sd selfS pa sa hrc_ex))
    (by dsimp only [trFromSessionStateSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hFrom.1 hFrom.2 (sretPtr := ab 0 + 400#64) (xs := [statePtr, selfW]) rfl rfl)
  ipm goal split left [hu400_264, hstate, hheap]
  · dsimp only [tdRegsOfSret, trFromSessionStateSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 264) (by omega), by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfSret, trFromSessionStateSpec]
  ipm intro ⟨pa1, sa1, [pure hpa1s, htrRes, hstate, hheap]⟩
  rw [htr]; dsimp only [TripleRatchetResultOwn]
  ipm have ⟨w0, tr256, [pure htrP, hw0, htr256p, hwandTr]⟩ consuming htrRes by
    (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 400#64) (ab 0 + 56#64)
      (ab0_off_bound hab (off := 56) (len := 264) (by omega)))
  rcases htrP with ⟨hw0_ne, htr256⟩
  have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
  have hc1l : ((tr256.drop 16).take 16).length = 16 := by simp [htr256]
  have hc2l : ((tr256.drop 32).take 16).length = 16 := by simp [htr256]
  have hsp48 : ptsTo (ab 0 + 400#64 + 8#64) .full tr256 =
      (ptsTo (ab 0 + 408#64) .full (leBytes128 (word128OfBytesLE (tr256.take 16) 0)) ∗
        ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 440#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 32).take 16) 0)) ∗
        ptsTo (ab 0 + 456#64) .full (tr256.drop 48)) := by
    rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408),
        leBytes128_word128_exact hc0l, leBytes128_word128_exact hc1l, leBytes128_word128_exact hc2l,
        ptsTo_split2 (bs := tr256) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := tr256.drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
        ptsTo_split2 (bs := (tr256.drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  ipm have [hc0p, hc1p, hc2p, h456] consuming htr256p by hsp48
  v5_ipm_do prog_steps_block
  ipm ctx rename H to hd1312
  ipm ctx rename H1 to hd1296
  ipm ctx rename H11 to hd1280
  have hw0_br : (w0 + 1#64 == 0#64) = false := by
    cases h : (w0 + 1#64 == 0#64)
    · rfl
    · exfalso; apply hw0_ne; have h' := beq_iff_eq.mp h; dsimp only [vecNoneNicheWord]; bv_omega
  v5_ipm_do simp only [hw0_br, Bool.false_eq_true, ↓reduceIte]; prog_enter
  -- Step B9: split ab0+456..664, ab0+0..48, ab0+56..400, ab0+664..1280 and step all 117 ops
  ipm have [hc3p, hc4p, hc5p, hc6p, hc7p, hc8p, hc9p, hc10p, hc11p, hc12p, hc13p, hc14p, hc15p] consuming h456 by
    (td_split_208_16_w128 (ab 0) tr256 htr256)
  ipm have [hu0_32, hu32_16] consuming hu0_48 by u_split_ab0 (p := ab 0) (k := 48) (m := 32) (n := 16)
  ipm have [hu32_8, hu40_8] consuming hu32_16 by u_split_ab (p := ab 0) (off := 32) (k := 16) (m := 8) (n := 8) (off2 := 40)
  ipm have [hu40_4, hu44_4] consuming hu40_8 by u_split_ab (p := ab 0) (off := 40) (k := 8) (m := 4) (n := 4) (off2 := 44)
  ipm have [hd56, hr64] consuming hu56_344 by u_split_ab (p := ab 0) (off := 56) (k := 344) (m := 8) (n := 336) (off2 := 64)
  ipm have [hd64, hr80] consuming hr64 by u_split_ab (p := ab 0) (off := 64) (k := 336) (m := 16) (n := 320) (off2 := 80)
  ipm have [hd80, hr96] consuming hr80 by u_split_ab (p := ab 0) (off := 80) (k := 320) (m := 16) (n := 304) (off2 := 96)
  ipm have [hd96, hr112] consuming hr96 by u_split_ab (p := ab 0) (off := 96) (k := 304) (m := 16) (n := 288) (off2 := 112)
  ipm have [hd112, hr128] consuming hr112 by u_split_ab (p := ab 0) (off := 112) (k := 288) (m := 16) (n := 272) (off2 := 128)
  ipm have [hd128, hr144] consuming hr128 by u_split_ab (p := ab 0) (off := 128) (k := 272) (m := 16) (n := 256) (off2 := 144)
  ipm have [hd144, hr160] consuming hr144 by u_split_ab (p := ab 0) (off := 144) (k := 256) (m := 16) (n := 240) (off2 := 160)
  ipm have [hd160, hr176] consuming hr160 by u_split_ab (p := ab 0) (off := 160) (k := 240) (m := 16) (n := 224) (off2 := 176)
  ipm have [hd176, hr192] consuming hr176 by u_split_ab (p := ab 0) (off := 176) (k := 224) (m := 16) (n := 208) (off2 := 192)
  ipm have [hd192, hr208] consuming hr192 by u_split_ab (p := ab 0) (off := 192) (k := 208) (m := 16) (n := 192) (off2 := 208)
  ipm have [hd208, hr224] consuming hr208 by u_split_ab (p := ab 0) (off := 208) (k := 192) (m := 16) (n := 176) (off2 := 224)
  ipm have [hd224, hr240] consuming hr224 by u_split_ab (p := ab 0) (off := 224) (k := 176) (m := 16) (n := 160) (off2 := 240)
  ipm have [hd240, hr256] consuming hr240 by u_split_ab (p := ab 0) (off := 240) (k := 160) (m := 16) (n := 144) (off2 := 256)
  ipm have [hd256, hr272] consuming hr256 by u_split_ab (p := ab 0) (off := 256) (k := 144) (m := 16) (n := 128) (off2 := 272)
  ipm have [hd272, hr288] consuming hr272 by u_split_ab (p := ab 0) (off := 272) (k := 128) (m := 16) (n := 112) (off2 := 288)
  ipm have [hd288, hr304] consuming hr288 by u_split_ab (p := ab 0) (off := 288) (k := 112) (m := 16) (n := 96) (off2 := 304)
  ipm have [hd304, hu320_80] consuming hr304 by u_split_ab (p := ab 0) (off := 304) (k := 96) (m := 16) (n := 80) (off2 := 320)
  ipm have [hu664_8, hu672_608] consuming hu664_616 by u_split_ab (p := ab 0) (off := 664) (k := 616) (m := 8) (n := 608) (off2 := 672)
  ipm have [hu672_8, hu680_600] consuming hu672_608 by u_split_ab (p := ab 0) (off := 672) (k := 608) (m := 8) (n := 600) (off2 := 680)
  ipm have [hu680_4, hu684_596] consuming hu680_600 by u_split_ab (p := ab 0) (off := 680) (k := 600) (m := 4) (n := 596) (off2 := 684)
  ipm have [hu684_1, hu685_595] consuming hu684_596 by u_split_ab (p := ab 0) (off := 684) (k := 596) (m := 1) (n := 595) (off2 := 685)
  v5_ipm_do prog_steps_block
  -- Reassemble TripleRatchetOwn at ab0+56 via td_cut_tr + ipm frame (zero H111... renaming!)
  ipm goal apply by (td_cut_tr (ab 0) w0 tr256 htr256 tr m.Block _)
  ipm frame
  ipm goal split left [H1]; · ipm goal exact H1
  ipm goal split left [H]; · ipm goal exact H
  ipm intro htr
  -- Reclaim ab0+400..456 and ab0+456..664, ab0+672, ab0+684, ab0+1280..1328 right here (Op.call has ElimBupd!)
  have hre400_56 : (ptsToU64 (ab 0 + 400#64) .full w0 ∗
      ptsTo (ab 0 + 408#64) .full (leBytes128 (word128OfBytesLE (tr256.take 16) 0)) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 16).take 16) 0)) ∗
      ptsTo (ab 0 + 440#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 32).take 16) 0))) ⊢
      |==> (ptsToUninit (ab 0 + 400#64) 40 ∗ ptsToUninit (ab 0 + 440#64) 16) := by
    rw [leBytes128_word128_exact hc0l, leBytes128_word128_exact hc1l, leBytes128_word128_exact hc2l]
    ipm enter as [a0, a1, a2, a3]
    ipm update u0 consuming a0 by ptsToU64_to_uninit
    ipm update u1 consuming a1 by ptsTo_to_uninit
    ipm update u2 consuming a2 by ptsTo_to_uninit
    ipm update u3 consuming a3 by ptsTo_to_uninit
    rw [hc0l, hc1l, hc2l]
    ipm have b1 consuming [u0, u1] by u_merge_ab (p := ab 0) (off := 400) (m := 8) (n := 16) (k := 24) (off2 := 408)
    ipm have b2 consuming [b1, u2] by u_merge_ab (p := ab 0) (off := 400) (m := 24) (n := 16) (k := 40) (off2 := 424)
    ipm update intro; ipm frame
  have hre456_208 : (ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 48).take 16) 0)) ∗
      ptsTo (ab 0 + 472#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 64).take 16) 0)) ∗
      ptsTo (ab 0 + 488#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 80).take 16) 0)) ∗
      ptsTo (ab 0 + 504#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 96).take 16) 0)) ∗
      ptsTo (ab 0 + 520#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 112).take 16) 0)) ∗
      ptsTo (ab 0 + 536#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 128).take 16) 0)) ∗
      ptsTo (ab 0 + 552#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 144).take 16) 0)) ∗
      ptsTo (ab 0 + 568#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 160).take 16) 0)) ∗
      ptsTo (ab 0 + 584#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 176).take 16) 0)) ∗
      ptsTo (ab 0 + 600#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 192).take 16) 0)) ∗
      ptsTo (ab 0 + 616#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 208).take 16) 0)) ∗
      ptsTo (ab 0 + 632#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 224).take 16) 0)) ∗
      ptsTo (ab 0 + 648#64) .full (leBytes128 (word128OfBytesLE (tr256.drop 240) 0))) ⊢
      |==> ptsToUninit (ab 0 + 456#64) 208 := by
    rw [← td_split_208_16_w128 (ab 0) tr256 htr256]
    ipm enter as h; ipm update hu consuming h by ptsTo_to_uninit
    rw [show (tr256.drop 48).length = 208 by simp [htr256]]
    ipm update intro; ipm goal exact hu
  have hre664_744 : (ptsToUninit (ab 0 + 664#64) 8 ∗ ptsTo (ab 0 + 672#64) .full (leBytes64 senderPtr) ∗
      ptsToUninit (ab 0 + 680#64) 4 ∗ ptsTo (ab 0 + 684#64) .full [sessType32.truncate 8] ∗
      ptsToUninit (ab 0 + 685#64) 595 ∗
      ptsTo (ab 0 + 1280#64) .full (leBytes128 (word128OfBytesLE (tr256.take 16) 0)) ∗
      ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 16).take 16) 0)) ∗
      ptsTo (ab 0 + 1312#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 32).take 16) 0)) ∗
      ptsToUninit (ab 0 + 1328#64) 80) ⊢ |==> ptsToUninit (ab 0 + 664#64) 744 := by
    rw [leBytes128_word128_exact hc0l, leBytes128_word128_exact hc1l, leBytes128_word128_exact hc2l]
    ipm enter as [u664, p672, u680, p684, u685, p1280, p1296, p1312, u1328]
    ipm update u672 consuming p672 by ptsTo_to_uninit
    ipm update u684 consuming p684 by ptsTo_to_uninit
    ipm update u1280 consuming p1280 by ptsTo_to_uninit
    ipm update u1296 consuming p1296 by ptsTo_to_uninit
    ipm update u1312 consuming p1312 by ptsTo_to_uninit
    rw [hc0l, hc1l, hc2l]
    ipm have a1 consuming [u664, u672] by u_merge_ab (p := ab 0) (off := 664) (m := 8) (n := 8) (k := 16) (off2 := 672)
    ipm have a2 consuming [a1, u680] by u_merge_ab (p := ab 0) (off := 664) (m := 16) (n := 4) (k := 20) (off2 := 680)
    ipm have a3 consuming [a2, u684] by u_merge_ab (p := ab 0) (off := 664) (m := 20) (n := 1) (k := 21) (off2 := 684)
    ipm have a4 consuming [a3, u685] by u_merge_ab (p := ab 0) (off := 664) (m := 21) (n := 595) (k := 616) (off2 := 685)
    ipm have a5 consuming [a4, u1280] by u_merge_ab (p := ab 0) (off := 664) (m := 616) (n := 16) (k := 632) (off2 := 1280)
    ipm have a6 consuming [a5, u1296] by u_merge_ab (p := ab 0) (off := 664) (m := 632) (n := 16) (k := 648) (off2 := 1296)
    ipm have a7 consuming [a6, u1312] by u_merge_ab (p := ab 0) (off := 664) (m := 648) (n := 16) (k := 664) (off2 := 1312)
    ipm have a8 consuming [a7, u1328] by u_merge_ab (p := ab 0) (off := 664) (m := 664) (n := 80) (k := 744) (off2 := 1328)
    ipm update intro; ipm goal exact a8
  ipm goal apply by (td_cut_ent hre400_56); ipm frame; ipm intro hb400; ipm update [hu400_40, hu440_16] from hyp hb400
  ipm goal apply by (td_cut_ent hre456_208); ipm frame; ipm intro hb456; ipm update hu456_208 from hyp hb456
  ipm goal apply by (td_cut_ent hre664_744); ipm frame; ipm intro hb664; ipm update hu664_744 from hyp hb664
  ipm have hu440_224 consuming [hu440_16, hu456_208] by u_merge_ab (p := ab 0) (off := 440) (m := 16) (n := 208) (k := 224) (off2 := 456)
  ipm have hu440_968 consuming [hu440_224, hu664_744] by u_merge_ab (p := ab 0) (off := 440) (m := 224) (n := 744) (k := 968) (off2 := 664)
  -- Call 5 3: find_receiver_chain_key (sret = ab0+400, args = [ab0+56, smPtr+0x38])
  dsimp only [TripleRatchetOwn]
  ipm have [pure hb264, hrs, hpqr, hlik, hrik] from hyp htr
  have hFind := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 5 3 2
    (tdSymAddr_abi_sym 5 (E.pext.ratchet_find_recv_ck_ok (ab 0 + 400#64) (ab 0 + 56#64) (smPtr + 0x38#64)
      .full dqSm tr.ratchet sm.senderRatchetKey))
    (by dsimp only [ratchetFindRecvChainKeySpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hFind.1 hFind.2 (sretPtr := ab 0 + 400#64) (xs := [ab 0 + 56#64, smPtr + 0x38#64]) rfl rfl)
  ipm goal split left [hu400_40, hrs, hsmPk]
  · dsimp only [tdRegsOfSret, ratchetFindRecvChainKeySpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 40) (by omega)⟩
    ipm frame
  dsimp only [tdRegsOfSret, ratchetFindRecvChainKeySpec]
  ipm intro [hfindRes, hrs, hsmPk]
  have hrepack_tr : (RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
      RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 56#64 + 200#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 56#64 + 232#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr := by
    dsimp only [TripleRatchetOwn]; exact pure_sepConj_intro_left hb264 Entails.rfl
  ipm have htr consuming [hrs, hpqr, hlik, hrik] by hrepack_tr
  rw [hfind_none]; dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
  ipm have exists tail36, [pure ht36P, htag, htail36] from hyp hfindRes
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_true; prog_enter
  -- Step B22: split tail36 (4+8+4+4+16) and hu440_968 (456+16+496), step to B30
  let t0 := tail36.take 4; let t1 := (tail36.drop 4).take 8
  let t2 := (tail36.drop 12).take 4; let t3 := (tail36.drop 16).take 4; let t4 := tail36.drop 20
  have ht36 : tail36.length = 36 := ht36P.2
  have ht0 : t0.length = 4 := by simp [t0, ht36]
  have ht1 : t1.length = 8 := by simp [t1, ht36]
  have ht2 : t2.length = 4 := by simp [t2, ht36]
  have ht3 : t3.length = 4 := by simp [t3, ht36]
  have ht4 : t4.length = 16 := by simp [t4, ht36]
  have hsp36 : ptsTo (ab 0 + 400#64 + 4#64) .full tail36 =
      (ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE t0 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE t1 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes32 (word32OfBytesLE t2 0)) ∗
        ptsTo (ab 0 + 420#64) .full (leBytes32 (word32OfBytesLE t3 0)) ∗
        ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE t4 0))) := by
    rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404),
        leBytes32_word32_exact ht0, leBytes64_word64_exact ht1,
        leBytes32_word32_exact ht2, leBytes32_word32_exact ht3, leBytes128_word128_exact ht4,
        ptsTo_split2 (bs := tail36) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail36.drop 4) (n := 8) (by simp [ht36]) (by simp [ht36]),
        ptsTo_split2 (bs := (tail36.drop 4).drop 8) (n := 4) (by simp [ht36]) (by simp [ht36]),
        ptsTo_split2 (bs := ((tail36.drop 4).drop 8).drop 4) (n := 4) (by simp [ht36]) (by simp [ht36])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; rfl
  ipm have [ht0p, ht1p, ht2p, ht3p, ht4p] consuming htail36 by hsp36
  ipm have [hu440_456, hu896_512] consuming hu440_968 by u_split_ab (p := ab 0) (off := 440) (k := 968) (m := 456) (n := 512) (off2 := 896)
  ipm have [hu896_16, hu912_496] consuming hu896_512 by u_split_ab (p := ab 0) (off := 896) (k := 512) (m := 16) (n := 496) (off2 := 912)
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_true; prog_enter
  -- Step B30 + B31: unpack TR senderChain, copy sk/rk to ab0+912/944, call create_chain #1
  ipm have exists pad, [pure hpad, hrcs, hscTag, hpk, hsk0, hsk1, hck, hrk0, hrk1, hmfj, hpc, hpadPts, hpqr, hlik, hrik]
    consuming htr by (unfold_tr_someSc_ab0 m.Block (ab 0) tr oldSc hsc)
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_false; prog_enter; prog_pure
  -- Reclaim dead B22 buffers into ab0+400..472 (72B sret) and split ab0+912..976 (16+16+16+16)
  have hre400_72 : (ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE t0 0)) ∗
      ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE t1 0)) ∗
      ptsTo (ab 0 + 416#64) .full (leBytes32 (word32OfBytesLE t2 0)) ∗
      ptsTo (ab 0 + 420#64) .full (leBytes32 (word32OfBytesLE t3 0)) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE t4 0)) ∗
      ptsToUninit (ab 0 + 440#64) 456 ∗
      ptsTo (ab 0 + 896#64) .full (leBytes128 (word128OfBytesLE t4 0)) ∗
      ptsToUninit (ab 0 + 912#64) 496) ⊢
      |==> (ptsToUninit (ab 0 + 400#64) 72 ∗ ptsToUninit (ab 0 + 472#64) 440 ∗
        ptsToUninit (ab 0 + 912#64) 16 ∗ ptsToUninit (ab 0 + 928#64) 16 ∗
        ptsToUninit (ab 0 + 944#64) 16 ∗ ptsToUninit (ab 0 + 960#64) 16 ∗
        ptsToUninit (ab 0 + 976#64) 432) := by
    rw [leBytes32_word32_exact ht0, leBytes64_word64_exact ht1,
        leBytes32_word32_exact ht2, leBytes32_word32_exact ht3, leBytes128_word128_exact ht4]
    ipm enter as [p0, p1, p2, p3, p4, p5, u440, p896, u912]
    ipm update u0 consuming p0 by ptsTo_to_uninit
    ipm update u1 consuming p1 by ptsTo_to_uninit
    ipm update u2 consuming p2 by ptsTo_to_uninit
    ipm update u3 consuming p3 by ptsTo_to_uninit
    ipm update u4 consuming p4 by ptsTo_to_uninit
    ipm update u5 consuming p5 by ptsTo_to_uninit
    ipm update u896 consuming p896 by ptsTo_to_uninit
    rw [ht0, ht1, ht2, ht3, ht4]
    ipm have a1 consuming [u0, u1] by u_merge_ab (p := ab 0) (off := 400) (m := 4) (n := 4) (k := 8) (off2 := 404)
    ipm have a2 consuming [a1, u2] by u_merge_ab (p := ab 0) (off := 400) (m := 8) (n := 8) (k := 16) (off2 := 408)
    ipm have a3 consuming [a2, u3] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 4) (k := 20) (off2 := 416)
    ipm have a4 consuming [a3, u4] by u_merge_ab (p := ab 0) (off := 400) (m := 20) (n := 4) (k := 24) (off2 := 420)
    ipm have a5 consuming [a4, u5] by u_merge_ab (p := ab 0) (off := 400) (m := 24) (n := 16) (k := 40) (off2 := 424)
    ipm have a6 consuming [a5, u440] by u_merge_ab (p := ab 0) (off := 400) (m := 40) (n := 456) (k := 496) (off2 := 440)
    ipm have a7 consuming [a6, u896] by u_merge_ab (p := ab 0) (off := 400) (m := 496) (n := 16) (k := 512) (off2 := 896)
    ipm have [s400, s472] consuming a7 by u_split_ab (p := ab 0) (off := 400) (k := 512) (m := 72) (n := 440) (off2 := 472)
    ipm have [s912, r928] consuming u912 by u_split_ab (p := ab 0) (off := 912) (k := 496) (m := 16) (n := 480) (off2 := 928)
    ipm have [s928, r944] consuming r928 by u_split_ab (p := ab 0) (off := 928) (k := 480) (m := 16) (n := 464) (off2 := 944)
    ipm have [s944, r960] consuming r944 by u_split_ab (p := ab 0) (off := 944) (k := 464) (m := 16) (n := 448) (off2 := 960)
    ipm have [s960, s976] consuming r960 by u_split_ab (p := ab 0) (off := 960) (k := 448) (m := 16) (n := 432) (off2 := 976)
    ipm update intro; ipm frame
  ipm goal apply by (td_cut_ent hre400_72); ipm frame; ipm intro hb400_72
  ipm update [hu400_72, hu472_440, hu912, hu928, hu944, hu960, hu976_432] from hyp hb400_72
  -- Format sk0, sk1, rk0, rk1 as leBytes128 for B31's w128 loads
  let skBs := oldSc.ratchetKey.privateKey.bytes.toList
  let rkBs := keyToBytes32 tr.ratchet.rootKey
  have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
  have hsk_t : (skBs.take 16).length = 16 := by simp [hsk32]
  have hsk_d : (skBs.drop 16).length = 16 := by simp [hsk32]
  have hrk_t : (rkBs.take 16).length = 16 := by simp [hrk32]
  have hrk_d : (rkBs.drop 16).length = 16 := by simp [hrk32]
  ipm have hsk0' consuming hsk0 by (by rw [leBytes128_word128_exact hsk_t]; exact Entails.rfl :
    ptsTo (ab 0 + 116#64) .full (skBs.take 16) ⊢ ptsTo (ab 0 + 116#64) .full (leBytes128 (word128OfBytesLE (skBs.take 16) 0)))
  ipm have hsk1' consuming hsk1 by (by rw [leBytes128_word128_exact hsk_d]; exact Entails.rfl :
    ptsTo (ab 0 + 132#64) .full (skBs.drop 16) ⊢ ptsTo (ab 0 + 132#64) .full (leBytes128 (word128OfBytesLE (skBs.drop 16) 0)))
  ipm have hrk0' consuming hrk0 by (by rw [leBytes128_word128_exact hrk_t]; exact Entails.rfl :
    ptsTo (ab 0 + 184#64) .full (rkBs.take 16) ⊢ ptsTo (ab 0 + 184#64) .full (leBytes128 (word128OfBytesLE (rkBs.take 16) 0)))
  ipm have hrk1' consuming hrk1 by (by rw [leBytes128_word128_exact hrk_d]; exact Entails.rfl :
    ptsTo (ab 0 + 200#64) .full (rkBs.drop 16) ⊢ ptsTo (ab 0 + 200#64) .full (leBytes128 (word128OfBytesLE (rkBs.drop 16) 0)))
  -- Step B31 ops 1..31 up to call 14 11 (create_chain #1)
  v5_ipm_do prog_steps_block
  -- Pack ab0+912..944 (PrivateKeyAt) and ab0+944..976 (rkBs) via td_cut_ent
  have hpack_912 : (ptsTo (ab 0 + 912#64) .full (leBytes128 (word128OfBytesLE (skBs.take 16) 0)) ∗
      ptsTo (ab 0 + 928#64) .full (leBytes128 (word128OfBytesLE (skBs.drop 16) 0))) ⊢
      PrivateKeyAt (ab 0 + 912#64) .full oldSc.ratchetKey.privateKey := by
    rw [leBytes128_word128_exact hsk_t, leBytes128_word128_exact hsk_d,
        ptsTo_join_step (by rw [hsk_t]; bv_omega) (by rw [hsk_t, hsk_d]; omega), List.take_append_drop]
    exact pure_sepConj_intro_left (ab0_off_bound hab (off := 912) (len := 32) (by omega)) Entails.rfl
  have hpack_944 : (ptsTo (ab 0 + 944#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (rkBs.take 16) 0))) ∗
      ptsTo (ab 0 + 960#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (rkBs.drop 16) 0)))) ⊢
      ptsTo (ab 0 + 944#64) .full rkBs := by
    change (ptsTo (ab 0 + 944#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 960#64) .full (leBytes128 _)) ⊢ _
    rw [leBytes128_word128_exact hrk_t, leBytes128_word128_exact hrk_d,
        ptsTo_join_step (by rw [hrk_t]; bv_omega) (by rw [hrk_t, hrk_d]; omega), List.take_append_drop]
    exact Entails.rfl
  ipm goal apply by (td_cut_ent hpack_912); ipm frame; ipm intro h912_priv
  ipm goal apply by (td_cut_ent hpack_944); ipm frame; ipm intro h944_32
  -- Call 14 11: create_chain #1 (sret = ab0+400, args = [ab0+944, smPtr+0x38, ab0+912])
  have hCc1 := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 14 11 3
    (tdSymAddr_abi_sym 14 (E.pext.root_key_create_chain_ok (ab 0 + 400#64) (ab 0 + 944#64) (smPtr + 0x38#64)
      (ab 0 + 912#64) .full dqSm .full rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey pa1 sa1))
    (by dsimp only [rootKeyCreateChainSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hCc1.1 hCc1.2 (sretPtr := ab 0 + 400#64)
    (xs := [ab 0 + 944#64, smPtr + 0x38#64, ab 0 + 912#64]) rfl rfl)
  ipm goal split left [hu400_72, h944_32, hsmPk, h912_priv, hheap]
  · dsimp only [tdRegsOfSret, rootKeyCreateChainSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 944) (by omega) (by omega), hrk32,
        ab0_off_bound hab (off := 944) (len := 32) (by omega),
        by have h8 := ab0_align8 hab (off := 400) (by decide) (by omega); omega,
        ab0_off_bound hab (off := 400) (len := 72) (by omega), by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfSret, rootKeyCreateChainSpec]
  ipm intro ⟨pa2, sa2, [pure hpa2s, hccRes, h944_32, hsmPk, h912_priv, hheap]⟩
  -- Reclaim h912_priv, h944_32, hpadPts at B31's Op.load (op 34)
  v5_ipm_do prog_pure
  dsimp only [PrivateKeyAt]
  ipm have [pure _, h912_32] from hyp h912_priv
  ipm update hu912_32 consuming h912_32 by ptsTo_to_uninit
  ipm update hu944_32 consuming h944_32 by ptsTo_to_uninit
  ipm update hpadu consuming hpadPts by ptsTo_to_uninit
  rw [hsk32, hrk32, hpad]
  ipm have hu472_472 consuming [hu472_440, hu912_32] by u_merge_ab (p := ab 0) (off := 472) (m := 440) (n := 32) (k := 472) (off2 := 912)
  ipm have hu472_504 consuming [hu472_472, hu944_32] by u_merge_ab (p := ab 0) (off := 472) (m := 472) (n := 32) (k := 504) (off2 := 944)
  ipm have hu472_936 consuming [hu472_504, hu976_432] by u_merge_ab (p := ab 0) (off := 472) (m := 504) (n := 432) (k := 936) (off2 := 976)
  -- Unpack CreateChainResultOwn, step B31 ops 34..39, branch to B45
  rw [hcc1]; dsimp only [CreateChainResultOwn, ptsToU32]
  ipm have [pure hccP, hcct, hcrk, hcck] from hyp hccRes
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_true
  -- Pack TdTrMid and apply hk45!
  have hpack_mid : (VecProtoChainOwn m.Block (ab 0 + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes32 1#32) ∗ PublicKeyAt (ab 0 + 84#64) .full oldSc.ratchetKey.publicKey ∗
      ptsTo (ab 0 + 116#64) .full (leBytes128 (word128OfBytesLE (skBs.take 16) 0)) ∗
      ptsTo (ab 0 + 132#64) .full (leBytes128 (word128OfBytesLE (skBs.drop 16) 0)) ∗
      ChainKeyAt (ab 0 + 148#64) .full oldSc.chainKey ∗
      ptsTo (ab 0 + 184#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 200#64) .full (leBytes128 0#128) ∗
      ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsTo (ab 0 + 224#64) .full (leBytes32 tr.ratchet.previousCounter) ∗ ptsToUninit (ab 0 + 228#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 400#64 + 4#64) .full rk1 ∗
      ChainKeyAt (ab 0 + 400#64 + 36#64) .full recvCk) ⊢
      TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk := by
    rw [leBytes128_word128_exact hsk_t, leBytes128_word128_exact hsk_d]
    ipm enter as [a1, a2, a3, s0, s1, a4, z0, z1, a5, a6, a7, a8, a9, a10, a11, c0, c1, c2]
    ipm have hsk32p consuming [s0, s1] by (by
      rw [ptsTo_join_step (by rw [hsk_t]; bv_omega) (by rw [hsk_t, hsk_d]; omega), List.take_append_drop]
      exact Entails.rfl :
      (ptsTo (ab 0 + 116#64) .full (skBs.take 16) ∗ ptsTo (ab 0 + 132#64) .full (skBs.drop 16)) ⊢
        ptsTo (ab 0 + 116#64) .full skBs)
    ipm have hz32p consuming [z0, z1] by (by
      rw [ptsTo_join_step (by simp [leBytes128, leBytes64]) (by decide)]; exact Entails.rfl :
      (ptsTo (ab 0 + 184#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 200#64) .full (leBytes128 0#128)) ⊢
        ptsTo (ab 0 + 184#64) .full (List.replicate 32 0#8))
    dsimp only [TdTrMid, OptSenderChainAt, KeyPairAt, PrivateKeyAt, CreateChainResultOwn, ptsToU32]
    rw [ab_add (ab 0) (a := 80) (b := 4) (c := 84), ab_add (ab 0) (a := 84) (b := 32) (c := 116),
        ab_add (ab 0) (a := 80) (b := 68) (c := 148)]
    ipm frame
  ipm goal apply by (td_cut_ent hpack_mid); ipm frame; ipm intro hmid
  ipm have hk45' from hyp hk45 with [val pa2, val sa2, proof (show pa - 2 * pops.callPhys ≤ pa2 ∧ sa - 2 * pops.callSlots ≤ sa2 by omega)]
  ipm goal apply hyp hk45'; dsimp only [ptsToU64, ptsToU32]; ipm frame

/-! ## Section 5: Stage 2b (`B45 → B52 → B63..65 → B70..74 → B78 → B24`) -/

private structure Td2bCtx where
  msgType32 : BitVec 32
  smPtr : BitVec 64
  sretPtr : BitVec 64
  statePtr : BitVec 64
  tr : TripleRatchet (List (BitVec 8))
  sm : SignalMessage
  newPub : PublicKey
  newPriv : PrivateKey
  rk2 : List (BitVec 8)
  sendCk : ChainKey
  recvCk : ChainKey
  prevCtr : BitVec 32
  hrcs_lt5 : tr.ratchet.receiverChains.length < 5

private abbrev Td2bCtx.oldChs (C : Td2bCtx) : List ProtoChainData :=
  C.tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain

private abbrev Td2bCtx.newRc (C : Td2bCtx) : ReceiverChain :=
  ⟨C.sm.senderRatchetKey, some C.recvCk, []⟩

private abbrev Td2bCtx.appendedRcs (C : Td2bCtx) : List ReceiverChain :=
  C.tr.ratchet.receiverChains ++ [C.newRc]

private abbrev Td2bCtx.newRcs (C : Td2bCtx) : List ReceiverChain :=
  C.appendedRcs.drop (C.appendedRcs.length - 5)

private abbrev Td2bCtx.rs' (C : Td2bCtx) : RatchetState :=
  { C.tr.ratchet with
    rootKey := bytesToKey32 C.rk2
    senderChain := some ⟨⟨C.newPub, C.newPriv⟩, C.sendCk⟩
    receiverChains := C.newRcs
    previousCounter := C.prevCtr }

private abbrev Td2bCtx.rckD20 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.recvCk.key).drop 20 ++ leBytes32 C.recvCk.index

private abbrev Td2bCtx.rckT16 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.recvCk.key).take 16

private abbrev Td2bCtx.rckMid4 (C : Td2bCtx) : BitVec 32 :=
  word32OfBytesLE (((keyToBytes32 C.recvCk.key).drop 16).take 4) 0

private abbrev Td2bCtx.sckD20 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.sendCk.key).drop 20 ++ leBytes32 C.sendCk.index

private abbrev Td2bCtx.sckT16 (C : Td2bCtx) : List (BitVec 8) :=
  (keyToBytes32 C.sendCk.key).take 16

private abbrev Td2bCtx.sckMid4 (C : Td2bCtx) : BitVec 32 :=
  word32OfBytesLE (((keyToBytes32 C.sendCk.key).drop 16).take 4) 0

private abbrev td2bTrMid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (C : Td2bCtx) : SepProp :=
  ptsToU32 (ab 0 + 28#64) .full C.msgType32 ∗ ptsToUninit (ab 0 + 80#64) 104 ∗
  ptsTo (ab 0 + 184#64) .full C.rk2 ∗
  ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 C.tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (ab 0 + 224#64) .full C.prevCtr ∗ ptsToUninit (ab 0 + 228#64) 4 ∗
  RustVecU8Own m.Block (ab 0 + 232#64) .full C.tr.pqrState ∗
  IdentityKeyAt (ab 0 + 256#64) .full C.tr.localIdentityKey ∗
  IdentityKeyAt (ab 0 + 288#64) .full C.tr.remoteIdentityKey

private abbrev td2bKeySlots (ab : AllocaId → BitVec 64) (C : Td2bCtx) : SepProp :=
  ptsTo (ab 0 + 1024#64) .full C.newPub.bytes.toList ∗
  ptsTo (ab 0 + 1056#64) .full C.newPriv.bytes.toList ∗
  ptsToUninit (ab 0 + 1088#64) 128 ∗
  ptsTo (ab 0 + 1216#64) .full C.rckD20 ∗ ptsTo (ab 0 + 1232#64) .full C.rckT16 ∗
  ptsTo (ab 0 + 1248#64) .full C.sckD20 ∗ ptsTo (ab 0 + 1264#64) .full C.sckT16 ∗
  ptsToUninit (ab 0 + 1280#64) 128

private abbrev td2bOut24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (C : Td2bCtx) : SepProp :=
  |==> ptsToUninit (ab 0) 32 ∗
  TripleRatchetOwn m.Block (ab 0 + 56#64) .full { C.tr with ratchet := C.rs' } ∗
  ptsToUninit (ab 0 + 320#64) 368 ∗
  ptsTo (ab 0 + 688#64) .full C.rckD20 ∗ ptsTo (ab 0 + 704#64) .full C.rckT16 ∗
  |==> ptsToUninit (ab 0 + 720#64) 688

omit [SepPersistent ctx] E hab [∀ rv, ElimBupd (retPost rv)] in
private theorem bvInsertBits_0_6_clamp (b : BitVec 8) :
    (bvInsertBits 0 6 (0x40#32) (BitVec.zeroExtend 32 b)).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  unfold bvInsertBits; bv_solve

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk45_to_52_ok (msgType32 smPtr sretPtr statePtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (rk2 : List (BitVec 8)) (sendCk : ChainKey)
    (sm : SignalMessage) (tape : List (BitVec 8)) (pa sa : Nat)
    (h32 : (tape.take 32).length = 32)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hcc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk)) :
    let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
    let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
    let rckb := keyToBytes32 recvCk.key
    let rckT16 := rckb.take 16
    let rckMid4 := word32OfBytesLE ((rckb.drop 16).take 4) 0
    let rckD20 := rckb.drop 20 ++ leBytes32 recvCk.index
    (ctx ∗ ptsToUninit (ab 0) 32 ∗ TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗
      ptsToUninit (ab 0 + 472#64) 936 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      (∀ₛ (pa1 sa1 : Nat),
        ⌜pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1 ∧ rk2.length = 32⌝ -∗
        (ptsToUninit (ab 0) 28 ∗ ptsToU32 (ab 0 + 28#64) .full (msgType32.truncate 32) ∗
          TdTrMid m.Block (ab 0) tr oldSc rk2 sendCk ∗
          ptsToUninit (ab 0 + 472#64) 504 ∗
          ptsTo (ab 0 + 976#64) .full rckT16 ∗ ptsToU32 (ab 0 + 992#64) .full rckMid4 ∗
          ptsTo (ab 0 + 996#64) .full rckD20 ∗ ptsToUninit (ab 0 + 1012#64) 12 ∗
          ptsTo (ab 0 + 1024#64) .full newPub.bytes.toList ∗
          ptsTo (ab 0 + 1056#64) .full newPriv.bytes.toList ∗
          ptsTo (ab 0 + 1088#64) .full rckD20 ∗ ptsToUninit (ab 0 + 1104#64) 112 ∗
          ptsTo (ab 0 + 1216#64) .full rckD20 ∗ ptsTo (ab 0 + 1232#64) .full rckT16 ∗
          ptsToUninit (ab 0 + 1248#64) 160 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ m.Heap pa1 sa1) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 52
          [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr,
           .int .w64 smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 976#64),
           .int .w64 (BitVec.zeroExtend 64 rckMid4), .int .w64 (ab 0 + 1408#64),
           .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 45
      [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr,
       .int .w64 smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 msgType32,
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  intro newPriv newPub rckb rckT16 rckMid4 rckD20
  dsimp only [TdTrMid]
  ipm enter as [pers hctx, hu0_32, [hrcs, hosc, hz32, hmfj, hpc, hu228, hpqr, hlik, hrik, hu320, hcc1], hu472, hsmPk, hcoins, hheap, hk52]
  have htape32 : 32 ≤ tape.length := by rw [List.length_take] at h32; omega
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hrckTl : rckT16.length = 16 := by simp [rckT16, hrck32]
  have hrckDl : rckD20.length = 16 := by simp [rckD20, hrck32, leBytes32]
  -- Unpack CreateChainResultOwn at ab0+400 and split scratch ab0+0..32 and ab0+472..1408
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  ipm have [pure hcc1P, hcct, hrk1p, [pure _hckB, hrckK, hrckI]] from hyp hcc1
  rcases hcc1P with ⟨_, hrk1⟩
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrk1Split : ptsTo (ab 0 + 400#64 + 4#64) .full rk1 ⊢
      (ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE ((rk1.drop 12).take 16) 0)) ∗
        ptsTo (ab 0 + 432#64) .full (leBytes32 (word32OfBytesLE (rk1.drop 28) 0))) := by
    rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404), leBytes128_word128_exact hrk1cl]
    refine Entails.trans (split_rk32_at (ab 0 + 404#64) rk1 hrk1) ?_
    rw [ab_add (ab 0) (a := 404) (b := 4) (c := 408), ab_add (ab 0) (a := 404) (b := 12) (c := 416),
        ab_add (ab 0) (a := 404) (b := 28) (c := 432)]
    exact Entails.rfl
  ipm have [hrk1a, hrk1b, hrk1c, hrk1d] consuming hrk1p by hrk1Split
  have hrckSplit : (ptsTo (ab 0 + 400#64 + 36#64) .full rckb ∗
      ptsTo (ab 0 + 400#64 + 36#64 + 32#64) .full (leBytes32 recvCk.index)) ⊢
      (ptsTo (ab 0 + 436#64) .full (leBytes128 (word128OfBytesLE rckT16 0)) ∗
        ptsTo (ab 0 + 452#64) .full (leBytes32 rckMid4) ∗
        ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE rckD20 0))) := by
    rw [ab_add (ab 0) (a := 400) (b := 36) (c := 436), leBytes128_word128_exact hrckTl,
        leBytes128_word128_exact hrckDl]
    refine Entails.trans (split_ck36_at (ab 0 + 436#64) recvCk) ?_
    rw [ab_add (ab 0) (a := 436) (b := 16) (c := 452), ab_add (ab 0) (a := 436) (b := 20) (c := 456)]
    exact Entails.rfl
  ipm have [hrckT, hrckM, hrckD] consuming [hrckK, hrckI] by hrckSplit
  ipm have [hu0_28, hu28_4] consuming hu0_32 by u_split_ab0 (p := ab 0) (k := 32) (m := 28) (n := 4)
  ipm have [hu472_504, r976] consuming hu472 by u_split_ab (p := ab 0) (off := 472) (k := 936) (m := 504) (n := 432) (off2 := 976)
  ipm have [hu976_16, r992] consuming r976 by u_split_ab (p := ab 0) (off := 976) (k := 432) (m := 16) (n := 416) (off2 := 992)
  ipm have [hu992_4, r996] consuming r992 by u_split_ab (p := ab 0) (off := 992) (k := 416) (m := 4) (n := 412) (off2 := 996)
  ipm have [hu996_16, r1012] consuming r996 by u_split_ab (p := ab 0) (off := 996) (k := 412) (m := 16) (n := 396) (off2 := 1012)
  ipm have [hu1012_12, r1024] consuming r1012 by u_split_ab (p := ab 0) (off := 1012) (k := 396) (m := 12) (n := 384) (off2 := 1024)
  ipm have [hu1024_16, r1040] consuming r1024 by u_split_ab (p := ab 0) (off := 1024) (k := 384) (m := 16) (n := 368) (off2 := 1040)
  ipm have [hu1040_16, r1056] consuming r1040 by u_split_ab (p := ab 0) (off := 1040) (k := 368) (m := 16) (n := 352) (off2 := 1056)
  ipm have [hu1056_16, r1072] consuming r1056 by u_split_ab (p := ab 0) (off := 1056) (k := 352) (m := 16) (n := 336) (off2 := 1072)
  ipm have [hu1072_16, r1088] consuming r1072 by u_split_ab (p := ab 0) (off := 1072) (k := 336) (m := 16) (n := 320) (off2 := 1088)
  ipm have [hu1088_16, r1104] consuming r1088 by u_split_ab (p := ab 0) (off := 1088) (k := 320) (m := 16) (n := 304) (off2 := 1104)
  ipm have [hu1104_80, r1184] consuming r1104 by u_split_ab (p := ab 0) (off := 1104) (k := 304) (m := 80) (n := 224) (off2 := 1184)
  ipm have [hu1184_4, r1188] consuming r1184 by u_split_ab (p := ab 0) (off := 1184) (k := 224) (m := 4) (n := 220) (off2 := 1188)
  ipm have [hu1188_8, r1196] consuming r1188 by u_split_ab (p := ab 0) (off := 1188) (k := 220) (m := 8) (n := 212) (off2 := 1196)
  ipm have [hu1196_16, r1212] consuming r1196 by u_split_ab (p := ab 0) (off := 1196) (k := 212) (m := 16) (n := 196) (off2 := 1212)
  ipm have [hu1212_4, r1216] consuming r1212 by u_split_ab (p := ab 0) (off := 1212) (k := 196) (m := 4) (n := 192) (off2 := 1216)
  ipm have [hu1216_16, r1232] consuming r1216 by u_split_ab (p := ab 0) (off := 1216) (k := 192) (m := 16) (n := 176) (off2 := 1232)
  ipm have [hu1232_16, r1248] consuming r1232 by u_split_ab (p := ab 0) (off := 1232) (k := 176) (m := 16) (n := 160) (off2 := 1248)
  ipm have [hu1248_32, r1280] consuming r1248 by u_split_ab (p := ab 0) (off := 1248) (k := 160) (m := 32) (n := 128) (off2 := 1280)
  ipm have [hu1280_16, r1296] consuming r1280 by u_split_ab (p := ab 0) (off := 1280) (k := 128) (m := 16) (n := 112) (off2 := 1296)
  ipm have [hu1296_16, hu1312_96] consuming r1296 by u_split_ab (p := ab 0) (off := 1296) (k := 112) (m := 16) (n := 96) (off2 := 1312)
  -- Step ops 0..70 of B45 (stops at op 71 storing 0#128 to ab0+400)
  v5_ipm_do prog_enter; prog_steps_block
  -- Reclaim ab0+400..472 into 16 + 16 + 40 so ops 71..74 can store 0#128 to ab0+400, ab0+416
  have hre400_72 : (ptsTo (ab 0 + 400#64) .full (leBytes32 0#32) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ∗
      ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0)) ∗
      ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE ((rk1.drop 12).take 16) 0)) ∗
      ptsTo (ab 0 + 432#64) .full (leBytes32 (word32OfBytesLE (rk1.drop 28) 0)) ∗
      ptsTo (ab 0 + 436#64) .full (leBytes128 (word128OfBytesLE rckT16 0)) ∗
      ptsTo (ab 0 + 452#64) .full (leBytes32 rckMid4) ∗
      ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE rckD20 0))) ⊢
      |==> (ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 416#64) 16 ∗ ptsToUninit (ab 0 + 432#64) 40) := by
    rw [leBytes128_word128_exact hrk1cl, leBytes128_word128_exact hrckTl, leBytes128_word128_exact hrckDl]
    ipm enter as [p0, p1, p2, p3, p4, p5, p6, p7]
    ipm update u0 consuming p0 by ptsTo_to_uninit
    ipm update u1 consuming p1 by ptsTo_to_uninit
    ipm update u2 consuming p2 by ptsTo_to_uninit
    ipm update u3 consuming p3 by ptsTo_to_uninit
    ipm update u4 consuming p4 by ptsTo_to_uninit
    ipm update u5 consuming p5 by ptsTo_to_uninit
    ipm update u6 consuming p6 by ptsTo_to_uninit
    ipm update u7 consuming p7 by ptsTo_to_uninit
    rw [hrk1cl, hrckTl, hrckDl]
    ipm have a1 consuming [u0, u1] by u_merge_ab (p := ab 0) (off := 400) (m := 4) (n := 4) (k := 8) (off2 := 404)
    ipm have a2 consuming [a1, u2] by u_merge_ab (p := ab 0) (off := 400) (m := 8) (n := 8) (k := 16) (off2 := 408)
    ipm have b1 consuming [u4, u5] by u_merge_ab (p := ab 0) (off := 432) (m := 4) (n := 16) (k := 20) (off2 := 436)
    ipm have b2 consuming [b1, u6] by u_merge_ab (p := ab 0) (off := 432) (m := 20) (n := 4) (k := 24) (off2 := 452)
    ipm have b3 consuming [b2, u7] by u_merge_ab (p := ab 0) (off := 432) (m := 24) (n := 16) (k := 40) (off2 := 456)
    ipm update intro; ipm frame
  ipm goal apply by (td_cut_ent hre400_72); ipm frame; ipm intro hb400
  ipm update [hu400_16, hu416_16, hu432_40] from hyp hb400
  -- Step ops 71..74 up to call 21 6 (coins_fill)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h416_0
  ipm ctx rename H1 to h400_0
  -- Call 21 6: coins_fill (args = [ab0+400, 32#64])
  have hCoins := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 21 6 2 1
    (tdSymAddr_abi_sym 21 (AbiCallOk.mono_ctx (td_ctx_coins E.hctx)
      (coins_fill_uninit_sym_ok (onExit := onExit) dqTape (ab 0 + 400#64) nextPtr 32 tape E.hpl.coins Entails.rfl)))
    (by dsimp only [coinsFillUninitSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr1_bupd hCoins.1 hCoins.2 (xs := [ab 0 + 400#64, 32#64]) rfl rfl)
  ipm goal split left [h400_0, h416_0, hcoins]
  · dsimp only [tdRegsOfGprs, coinsFillUninitSpec]
    ipm update u400 consuming h400_0 by ptsTo_to_uninit
    ipm update u416 consuming h416_0 by ptsTo_to_uninit
    ipm have u400_32 consuming [u400, u416] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 16) (k := 32) (off2 := 416)
    ipm update intro; ipm goal split; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 400) (len := 32) (by omega)⟩
    ipm frame
  dsimp only [tdRegsOfGprs, coinsFillUninitSpec]
  ipm intro pure _cf, [hraw, htapeCons, hcoinsNext]
  ipm ctx clear [htapeCons]
  rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
  let raw32 := tape.take 32
  let cl := newPriv.bytes.toList
  have hcl32 : cl.length = 32 := newPriv.bytes.toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  ipm have hraw' consuming hraw by (by rw [hdraw]; exact Entails.rfl :
    ptsTo (ab 0 + 400#64) .full (LibsignalBinary.Proofs.Cli.Coins.coinsDraw tape 32).1 ⊢
      ptsTo (ab 0 + 400#64) .full raw32)
  ipm have hcoinsNext' consuming hcoinsNext by (by rw [hmin]; exact Entails.rfl :
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) ⊢
      CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))
  -- Split raw32 into 1 + 30 + 1 for clamping ops 76..101
  ipm have [hb0, hb1_30, hb31] consuming hraw' by (by
    rw [ptsTo_split_1_30_1 (ab 0 + 400#64) raw32 h32,
        ab_add (ab 0) (a := 400) (b := 1) (c := 401), ab_add (ab 0) (a := 400) (b := 31) (c := 431)]
    exact Entails.rfl :
    ptsTo (ab 0 + 400#64) .full raw32 ⊢
      ptsTo (ab 0 + 400#64) .full [raw32.getD 0 0#8] ∗
      ptsTo (ab 0 + 401#64) .full ((raw32.drop 1).take 30) ∗
      ptsTo (ab 0 + 431#64) .full [raw32.getD 31 0#8])
  -- Step ops 76..101 (clamping; stops at op 102 loading w128 at ab0+400)
  v5_ipm_do prog_steps_block
  -- Merge clamped 1 + 30 + 1 into cl and resplit into two w128s at ab0+400, ab0+416
  have hclSplit : (ptsTo (ab 0 + 400#64) .full (Val.encodeLE .w8 (.int .w8 ((BitVec.zeroExtend 32 (raw32.getD 0 0#8) &&& 0xf8#32).truncate 8))) ∗
      ptsTo (ab 0 + 401#64) .full ((raw32.drop 1).take 30) ∗
      ptsTo (ab 0 + 431#64) .full (Val.encodeLE .w8 (.int .w8 ((bvInsertBits 0 6 (0x40#32) (BitVec.zeroExtend 32 (raw32.getD 31 0#8))).truncate 8)))) ⊢
      (ptsTo (ab 0 + 400#64) .full (leBytes128 (word128OfBytesLE (cl.take 16) 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE (cl.drop 16) 0))) := by
    simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
    rw [and32_0xf8_clamp, bvInsertBits_0_6_clamp, leBytes128_word128_exact hcl_t, leBytes128_word128_exact hcl_d,
        ← sepConj_assoc, ← ab_add (ab 0) (a := 400) (b := 1) (c := 401),
        ← ab_add (ab 0) (a := 400) (b := 31) (c := 431), clampScalar_merge_1_30_1 (ab 0 + 400#64) raw32 h32,
        ptsTo_split2 (p := ab 0 + 400#64) (bs := cl) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 400) (b := 16) (c := 416)]
    exact Entails.rfl
  ipm goal apply by (td_cut_ent hclSplit); ipm frame; ipm intro [hcl400, hcl416]
  -- Reclaim dead spill at ab0+1280 (from op 30) so ops 106..109 can store cl into ab0+1280, ab0+1296
  have hre1280 : ptsTo (ab 0 + 1280#64) .full (leBytes128 (word128OfBytesLE ((rk1.drop 12).take 16) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1280#64) 16 := by
    rw [leBytes128_word128_exact hrk1cl]
    ipm enter as h; ipm update u consuming h by ptsTo_to_uninit
    rw [hrk1cl]; ipm update intro; ipm goal exact u
  ipm goal apply by (td_cut_ent hre1280); ipm frame; ipm intro hb1280; ipm update hu1280_16' from hyp hb1280
  -- Step ops 102..109 up to call 22 1 (derive_public_key_bytes)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h1296_cl
  ipm ctx rename H1 to h1280_cl
  -- Call 22 1: derive_public_key_bytes (sret = ab0+1024, arg = ab0+1280)
  have hDer := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 22 1 1
    (tdSymAddr_abi_sym 22 (E.pext.private_key_derive_pub_ok (ab 0 + 1024#64) (ab 0 + 1280#64) .full cl))
    (by dsimp only [privateKeyDerivePubBytesSpec, tdMcs]; omega)
  have hre1024 : (ptsTo (ab 0 + 1024#64) .full (leBytes128 (word128OfBytesLE rckT16 0)) ∗
      ptsToUninit (ab 0 + 1040#64) 16) ⊢ |==> ptsToUninit (ab 0 + 1024#64) 32 := by
    rw [leBytes128_word128_exact hrckTl]
    ipm enter as [p, u]; ipm update u0 consuming p by ptsTo_to_uninit
    rw [hrckTl]; ipm have u32 consuming [u0, u] by u_merge_ab (p := ab 0) (off := 1024) (m := 16) (n := 16) (k := 32) (off2 := 1040)
    ipm update intro; ipm goal exact u32
  ipm goal apply by (td_cut_ent hre1024); ipm frame; ipm intro hb1024; ipm update hu1024_32 from hyp hb1024
  have hjoin1280 : (ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (cl.take 16) 0))) ∗
      ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (cl.drop 16) 0)))) ⊢
      ptsTo (ab 0 + 1280#64) .full cl := by
    change (ptsTo (ab 0 + 1280#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 1296#64) .full (leBytes128 _)) ⊢ _
    rw [leBytes128_word128_exact hcl_t, leBytes128_word128_exact hcl_d,
        ptsTo_join_step (by rw [hcl_t]; bv_omega) (by rw [hcl_t, hcl_d]; omega), List.take_append_drop]
    exact Entails.rfl
  ipm have hcl1280 consuming [h1280_cl, h1296_cl] by hjoin1280
  ipm goal apply by (td_call_sret_bupd hDer.1 hDer.2 (sretPtr := ab 0 + 1024#64) (xs := [ab 0 + 1280#64]) rfl rfl)
  ipm goal split left [hu1024_32, hcl1280]
  · dsimp only [tdRegsOfSret, privateKeyDerivePubBytesSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 1024) (len := 32) (by omega),
        ab0_off_bound hab (off := 1280) (len := 32) (by omega)⟩
    ipm frame
  dsimp only [tdRegsOfSret, privateKeyDerivePubBytesSpec]
  ipm intro [hpub1024, hcl1280]
  -- Split hcl1280 into two w128s for ops 111..122, step up to call 23 4 (StaticSecret::drop)
  ipm have [hcl1280a, hcl1296a] consuming hcl1280 by (by
    rw [ptsTo_split2 (p := ab 0 + 1280#64) (bs := cl) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1280) (b := 16) (c := 1296),
        leBytes128_word128_exact hcl_t, leBytes128_word128_exact hcl_d]
    exact Entails.rfl :
    ptsTo (ab 0 + 1280#64) .full cl ⊢
      ptsTo (ab 0 + 1280#64) .full (leBytes128 (word128OfBytesLE (cl.take 16) 0)) ∗
      ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE (cl.drop 16) 0)))
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h1072_cl
  ipm ctx rename H1 to h1056_cl
  -- Call 23 4: StaticSecret::drop (arg = ab0+1280)
  have hDrop := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 23 4 1 0
    (tdSymAddr_abi_sym 23 (E.pext.x25519_static_drop_ok (ab 0 + 1280#64) cl))
    (by dsimp only [x25519Drop32CallSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr0_bupd hDrop.1 hDrop.2 (xs := [ab 0 + 1280#64]) rfl rfl)
  ipm goal split left [hcl1280a, hcl1296a]
  · dsimp only [tdRegsOfGprs, x25519Drop32CallSpec]
    ipm have hclAll consuming [hcl1280a, hcl1296a] by (by
      rw [leBytes128_word128_exact hcl_t, leBytes128_word128_exact hcl_d,
          ptsTo_join_step (by rw [hcl_t]; bv_omega) (by rw [hcl_t, hcl_d]; omega), List.take_append_drop]
      exact Entails.rfl :
      (ptsTo (ab 0 + 1280#64) .full (leBytes128 (word128OfBytesLE (cl.take 16) 0)) ∗
        ptsTo (ab 0 + 1296#64) .full (leBytes128 (word128OfBytesLE (cl.drop 16) 0))) ⊢
        ptsTo (ab 0 + 1280#64) .full cl)
    ipm update intro; ipm goal split; · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1280) (len := 32) (by omega)⟩
    ipm goal exact hclAll
  dsimp only [tdRegsOfGprs, x25519Drop32CallSpec]
  ipm intro hu1280_32
  -- Step ops 124..130 up to call 14 11 (create_chain #2)
  v5_ipm_do prog_steps_block
  -- Join ab0+1184..1216 into rk1, join ab0+1056..1088 into PrivateKeyAt newPriv, reclaim ab0+400..472
  have hjoin1184 : (ptsTo (ab 0 + 1184#64) .full (leBytes32 (word32OfBytesLE (rk1.take 4) 0)) ∗
      ptsTo (ab 0 + 1188#64) .full (leBytes64 (word64OfBytesLE ((rk1.drop 4).take 8) 0)) ∗
      ptsTo (ab 0 + 1196#64) .full (leBytes128 (word128OfBytesLE ((rk1.drop 12).take 16) 0)) ∗
      ptsTo (ab 0 + 1212#64) .full (leBytes32 (word32OfBytesLE (rk1.drop 28) 0))) ⊢
      ptsTo (ab 0 + 1184#64) .full rk1 := by
    rw [leBytes128_word128_exact hrk1cl, ← sepConj_assoc, ← sepConj_assoc]
    rw [← ab_add (ab 0) (a := 1184) (b := 4) (c := 1188),
        ← ab_add (ab 0) (a := 1184) (b := 12) (c := 1196),
        ← ab_add (ab 0) (a := 1184) (b := 28) (c := 1212)]
    exact join_rk32_at (ab 0 + 1184#64) rk1 hrk1
  ipm goal apply by (td_cut_ent hjoin1184); ipm frame; ipm intro hrk1_1184
  have hpriv1056 : (ptsTo (ab 0 + 1056#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (cl.take 16) 0))) ∗
      ptsTo (ab 0 + 1072#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (cl.drop 16) 0)))) ⊢
      PrivateKeyAt (ab 0 + 1056#64) .full newPriv := by
    change (ptsTo (ab 0 + 1056#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 1072#64) .full (leBytes128 _)) ⊢ _
    rw [leBytes128_word128_exact hcl_t, leBytes128_word128_exact hcl_d,
        ptsTo_join_step (by rw [hcl_t]; bv_omega) (by rw [hcl_t, hcl_d]; omega), List.take_append_drop]
    exact pure_sepConj_intro_left (ab0_off_bound hab (off := 1056) (len := 32) (by omega)) Entails.rfl
  ipm have hpriv_1056 consuming [h1056_cl, h1072_cl] by hpriv1056
  -- Call 14 11: create_chain #2 (sret = ab0+400, args = [ab0+1184, smPtr+0x38, ab0+1056])
  have hCc2 := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 14 11 3
    (tdSymAddr_abi_sym 14 (E.pext.root_key_create_chain_ok (ab 0 + 400#64) (ab 0 + 1184#64) (smPtr + 0x38#64)
      (ab 0 + 1056#64) .full dqSm .full rk1 sm.senderRatchetKey newPriv pa sa))
    (by dsimp only [rootKeyCreateChainSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hCc2.1 hCc2.2 (sretPtr := ab 0 + 400#64)
    (xs := [ab 0 + 1184#64, smPtr + 0x38#64, ab 0 + 1056#64]) rfl rfl)
  ipm goal split left [hcl400, hcl416, hu432_40, hrk1_1184, hsmPk, hpriv_1056, hheap]
  · dsimp only [tdRegsOfSret, rootKeyCreateChainSpec]
    ipm update u400 consuming hcl400 by ptsTo_to_uninit
    ipm update u416 consuming hcl416 by ptsTo_to_uninit
    rw [leBytes128_word128_exact hcl_t, hcl_t, leBytes128_word128_exact hcl_d, hcl_d]
    ipm have u400_32 consuming [u400, u416] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 16) (k := 32) (off2 := 416)
    ipm have u400_72 consuming [u400_32, hu432_40] by u_merge_ab (p := ab 0) (off := 400) (m := 32) (n := 40) (k := 72) (off2 := 432)
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1184) (by omega) (by omega), hrk1,
        ab0_off_bound hab (off := 1184) (len := 32) (by omega),
        by have h8 := ab0_align8 hab (off := 400) (by decide) (by omega); omega,
        ab0_off_bound hab (off := 400) (len := 72) (by omega), hpa, hsa⟩
    ipm frame
  dsimp only [tdRegsOfSret, rootKeyCreateChainSpec]
  ipm intro ⟨pa1, sa1, [pure hpa1s, hcc2Res, hrk1_1184, hsmPk, hpriv_1056, hheap]⟩
  -- Reclaim hrk1_1184 at op 133 (Op.load), merge ab0+1248..1408, branch to B52
  v5_ipm_do prog_pure
  dsimp only [PrivateKeyAt]
  ipm have [pure _, h1056_32] from hyp hpriv_1056
  ipm update hu1184_32 consuming hrk1_1184 by ptsTo_to_uninit
  rw [hrk1]
  ipm have hu1104_112 consuming [hu1104_80, hu1184_32] by u_merge_ab (p := ab 0) (off := 1104) (m := 80) (n := 32) (k := 112) (off2 := 1184)
  ipm have hu1248_64 consuming [hu1248_32, hu1280_32] by u_merge_ab (p := ab 0) (off := 1248) (m := 32) (n := 32) (k := 64) (off2 := 1280)
  ipm have hu1248_160 consuming [hu1248_64, hu1312_96] by u_merge_ab (p := ab 0) (off := 1248) (m := 64) (n := 96) (k := 160) (off2 := 1312)
  rw [hcc2]; dsimp only [CreateChainResultOwn, ptsToU32]
  ipm have [pure hcc2P, hcct2, hrk2p, hsendCk] from hyp hcc2Res
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch_true
  -- Rewrap CreateChainResultOwn, normalize w128 stores at ab0+976/996/1088/1216/1232, apply hk52!
  have hnorm_slots : (ptsTo (ab 0 + 976#64) .full (leBytes128 (word128OfBytesLE rckT16 0)) ∗
      ptsTo (ab 0 + 996#64) .full (leBytes128 (word128OfBytesLE rckD20 0)) ∗
      ptsTo (ab 0 + 1088#64) .full (leBytes128 (word128OfBytesLE rckD20 0)) ∗
      ptsTo (ab 0 + 1216#64) .full (leBytes128 (word128OfBytesLE rckD20 0)) ∗
      ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE rckT16 0))) ⊢
      (ptsTo (ab 0 + 976#64) .full rckT16 ∗ ptsTo (ab 0 + 996#64) .full rckD20 ∗
        ptsTo (ab 0 + 1088#64) .full rckD20 ∗ ptsTo (ab 0 + 1216#64) .full rckD20 ∗
        ptsTo (ab 0 + 1232#64) .full rckT16) := by
    rw [leBytes128_word128_exact hrckTl, leBytes128_word128_exact hrckDl]; exact Entails.rfl
  ipm goal apply by (td_cut_ent hnorm_slots); ipm frame; ipm intro [h976, h996, h1088, h1216, h1232]
  ipm have hk52' from hyp hk52 with [val pa1, val sa1, proof (show pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1 ∧ rk2.length = 32 from ⟨hpa1s.1, hpa1s.2, hcc2P.2⟩)]
  ipm goal apply hyp hk52'
  ipm frame
  ipm goal split; · exact hcc2P
  ipm goal split left [hsendCk]; · dsimp only [ChainKeyAt, ptsToU32]; ipm goal exact hsendCk
  ipm goal exact hpub1024

omit [SepPersistent ctx] E hab [∀ rv, ElimBupd (retPost rv)] in
private theorem prevCtr_v5_eq (idx : BitVec 32) :
    idx - (if (idx == 0#32) = true then 0#32 else 1#32) =
      if idx == 0#32 then 0#32 else idx - 1#32 := by
  cases h : (idx == 0#32)
  · simp
  · simp [beq_iff_eq.mp h]

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk52_to_70_ok (C : Td2bCtx) (hrk2_len : C.rk2.length = 32) (dqSm : Dfrac)
    (oldSc : SenderChain) (pa1 sa1 : Nat)
    (hprev : C.prevCtr = if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32)
    (hpa1 : 2 * mallocPhysCost 33 ≤ pa1) (hsa1 : 2 * mallocSlotsCost 33 ≤ sa1) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU32 (ab 0 + 28#64) .full C.msgType32 ∗
      TdTrMid m.Block (ab 0) C.tr oldSc C.rk2 C.sendCk ∗
      ptsToUninit (ab 0 + 472#64) 504 ∗
      ptsTo (ab 0 + 976#64) .full C.rckT16 ∗ ptsToU32 (ab 0 + 992#64) .full C.rckMid4 ∗
      ptsTo (ab 0 + 996#64) .full C.rckD20 ∗ ptsToUninit (ab 0 + 1012#64) 12 ∗
      ptsTo (ab 0 + 1024#64) .full C.newPub.bytes.toList ∗ ptsTo (ab 0 + 1056#64) .full C.newPriv.bytes.toList ∗
      ptsTo (ab 0 + 1088#64) .full C.rckD20 ∗ ptsToUninit (ab 0 + 1104#64) 112 ∗
      ptsTo (ab 0 + 1216#64) .full C.rckD20 ∗ ptsTo (ab 0 + 1232#64) .full C.rckT16 ∗
      ptsToUninit (ab 0 + 1248#64) 160 ∗ PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗
      m.Heap pa1 sa1 ∗
      (∀ₛ (newBuf serPtr : BitVec 64),
        ⌜serPtr ≠ 0#64 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + 33 ≤ 2 ^ 64⌝ -∗
        (ptsToU64 (ab 0) .full serPtr ∗ ptsToU64 (ab 0 + 8#64) .full newBuf ∗
          ptsToU32 (ab 0 + 16#64) .full C.sckMid4 ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
          VecProtoChainOwn m.Block (ab 0 + 56#64) .full C.oldChs ∗
          td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 320#64) 80 ∗
          ptsToUninit (ab 0 + 400#64) 32 ∗ ptsToUninit (ab 0 + 432#64) 40 ∗
          ptsToUninit (ab 0 + 472#64) 504 ∗ ChainKeyAt (ab 0 + 976#64) .full C.recvCk ∗
          ptsToUninit (ab 0 + 1012#64) 12 ∗ td2bKeySlots ab C ∗
          ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
          ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
          PublicKeyAt (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey ∗
          m.Heap (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 70
          [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
           .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 33#64,
           .int .w64 (BitVec.zeroExtend 64 C.rckMid4), .int .w64 (ab 0 + 1408#64),
           .int .w64 (ab 0 + 400#64), .int .w64 serPtr])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 52
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 976#64),
       .int .w64 (BitVec.zeroExtend 64 C.rckMid4), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  dsimp only [TdTrMid]
  ipm enter as [pers hctx, hu0_28, hmt, [hrcs, hosc, hz32, hmfj, hpc, hu228, hpqr, hlik, hrik, hu320, hcc2],
    hu472, h976, h992, h996, hu1012, hnp, hns, h1088, hu1104, h1216, h1232, hu1248, hsmPk, hheap, hk70]
  have hser33 : C.sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [C.sm.senderRatchetKey.bytes.toList_length]
  have hrk2cl : ((C.rk2.drop 12).take 16).length = 16 := by simp [hrk2_len]
  have hsckTl : C.sckT16.length = 16 := by simp [Td2bCtx.sckT16, keyToBytes32]
  have hsckDl : C.sckD20.length = 16 := by simp [Td2bCtx.sckD20, keyToBytes32, leBytes32]
  have hrckDl : C.rckD20.length = 16 := by simp [Td2bCtx.rckD20, keyToBytes32, leBytes32]
  -- Unpack hcc2 (ab0+400..472) and hosc (ab0+80..184), enter B52 and reclaim hz32 (ab0+184..216)
  dsimp only [CreateChainResultOwn, ChainKeyAt, OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
  ipm have [pure _hcc2P, hcct, hrk2p, [pure _hckB, hsckK, hsckI]] from hyp hcc2
  ipm have [pure _h1, ho80, [[pure _h2, ho84pk, [pure _h4, ho116]], [pure _h5, ho148, ho180]]] from hyp hosc
  ipm have [pure _h3, ho84] consuming ho84pk by (by dsimp only [PublicKeyAt]; exact Entails.rfl :
    PublicKeyAt (ab 0 + 80#64 + 4#64) .full oldSc.ratchetKey.publicKey ⊢
      ⌜(ab 0 + 80#64 + 4#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 80#64 + 4#64) .full oldSc.ratchetKey.publicKey.bytes.toList)
  have hrk2Split : ptsTo (ab 0 + 400#64 + 4#64) .full C.rk2 ⊢
      (ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE (C.rk2.take 4) 0)) ∗
        ptsTo (ab 0 + 408#64) .full (leBytes64 (word64OfBytesLE ((C.rk2.drop 4).take 8) 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE ((C.rk2.drop 12).take 16) 0)) ∗
        ptsTo (ab 0 + 432#64) .full (leBytes32 (word32OfBytesLE (C.rk2.drop 28) 0))) := by
    rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404), leBytes128_word128_exact hrk2cl]
    refine Entails.trans (split_rk32_at (ab 0 + 404#64) C.rk2 hrk2_len) ?_
    rw [ab_add (ab 0) (a := 404) (b := 4) (c := 408), ab_add (ab 0) (a := 404) (b := 12) (c := 416),
        ab_add (ab 0) (a := 404) (b := 28) (c := 432)]
    exact Entails.rfl
  ipm have [hrk2a, hrk2b, hrk2c, hrk2d] consuming hrk2p by hrk2Split
  have hsckSplit : (ptsTo (ab 0 + 400#64 + 36#64) .full (keyToBytes32 C.sendCk.key) ∗
      ptsTo (ab 0 + 400#64 + 36#64 + 32#64) .full (leBytes32 C.sendCk.index)) ⊢
      (ptsTo (ab 0 + 436#64) .full (leBytes128 (word128OfBytesLE C.sckT16 0)) ∗
        ptsTo (ab 0 + 452#64) .full (leBytes32 C.sckMid4) ∗
        ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE C.sckD20 0))) := by
    rw [ab_add (ab 0) (a := 400) (b := 36) (c := 436), leBytes128_word128_exact hsckTl,
        leBytes128_word128_exact hsckDl]
    refine Entails.trans (split_ck36_at (ab 0 + 436#64) C.sendCk) ?_
    rw [ab_add (ab 0) (a := 436) (b := 16) (c := 452), ab_add (ab 0) (a := 436) (b := 20) (c := 456)]
    exact Entails.rfl
  ipm have [hsckT, hsckM, hsckD] consuming [hsckK, hsckI] by hsckSplit
  ipm have ho180' consuming ho180 by (by
    rw [ab_add (ab 0) (a := 80) (b := 68) (c := 148), ab_add (ab 0) (a := 148) (b := 32) (c := 180)]; exact Entails.rfl :
    ptsTo (ab 0 + 80#64 + 68#64 + 32#64) .full (leBytes32 oldSc.chainKey.index) ⊢
      ptsTo (ab 0 + 180#64) .full (leBytes32 oldSc.chainKey.index))
  ipm have [hu1248_16, r1264] consuming hu1248 by u_split_ab (p := ab 0) (off := 1248) (k := 160) (m := 16) (n := 144) (off2 := 1264)
  ipm have [hu1264_16, hu1280_128] consuming r1264 by u_split_ab (p := ab 0) (off := 1264) (k := 144) (m := 16) (n := 128) (off2 := 1280)
  v5_ipm_do prog_enter; prog_pure
  ipm update hu184_32 consuming hz32 by ptsTo_to_uninit
  rw [show (List.replicate 32 (0#8 : BitVec 8)).length = 32 by decide]
  ipm have [hu184_4, r188] consuming hu184_32 by u_split_ab (p := ab 0) (off := 184) (k := 32) (m := 4) (n := 28) (off2 := 188)
  ipm have [hu188_8, r196] consuming r188 by u_split_ab (p := ab 0) (off := 188) (k := 28) (m := 8) (n := 20) (off2 := 196)
  ipm have [hu196_16, hu212_4] consuming r196 by u_split_ab (p := ab 0) (off := 196) (k := 20) (m := 16) (n := 4) (off2 := 212)
  -- Step B52 ops 1..63 up to call 27 13 (PublicKey::serialize)
  v5_ipm_do prog_steps_block
  -- Reassemble rk2 at ab0+184, normalize sckD20/sckT16/prevCtr, reclaim oldSc + ab0+400..472 + ab0+1088
  have hjoin184 : (ptsTo (ab 0 + 184#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE (C.rk2.take 4) 0))) ∗
      ptsTo (ab 0 + 188#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((C.rk2.drop 4).take 8) 0))) ∗
      ptsTo (ab 0 + 196#64) .full (leBytes128 (word128OfBytesLE ((C.rk2.drop 12).take 16) 0)) ∗
      ptsTo (ab 0 + 212#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE (C.rk2.drop 28) 0)))) ⊢
      ptsTo (ab 0 + 184#64) .full C.rk2 := by
    change (ptsTo (ab 0 + 184#64) .full (leBytes32 _) ∗ ptsTo (ab 0 + 188#64) .full (leBytes64 _) ∗
      ptsTo (ab 0 + 196#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 212#64) .full (leBytes32 _)) ⊢ _
    rw [leBytes128_word128_exact hrk2cl, ← sepConj_assoc, ← sepConj_assoc,
        ← ab_add (ab 0) (a := 184) (b := 4) (c := 188), ← ab_add (ab 0) (a := 184) (b := 12) (c := 196),
        ← ab_add (ab 0) (a := 184) (b := 28) (c := 212)]
    exact join_rk32_at (ab 0 + 184#64) C.rk2 hrk2_len
  ipm goal apply by (td_cut_ent hjoin184); ipm frame; ipm intro hrk2At184
  have hnorm_52 : (ptsTo (ab 0 + 224#64) .full (leBytes32 (oldSc.chainKey.index - (if (oldSc.chainKey.index == 0#32) = true then 0#32 else 1#32))) ∗
      ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE C.sckD20 0)) ∗
      ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE C.sckT16 0))) ⊢
      (ptsToU32 (ab 0 + 224#64) .full C.prevCtr ∗ ptsTo (ab 0 + 1248#64) .full C.sckD20 ∗
        ptsTo (ab 0 + 1264#64) .full C.sckT16) := by
    dsimp only [ptsToU32]
    rw [prevCtr_v5_eq, ← hprev, leBytes128_word128_exact hsckDl, leBytes128_word128_exact hsckTl]
    exact Entails.rfl
  ipm goal apply by (td_cut_ent hnorm_52); ipm frame; ipm intro [hpc', hsckD1248, hsckT1264]
  -- Reclaim oldSc (ab0+80..184), ab0+400..472, ab0+1088, and pack recvCk at ab0+976 (Op.call has ElimBupd!)
  ipm update r80 consuming ho80 by ptsTo_to_uninit
  ipm update r84 consuming ho84 by ptsTo_to_uninit
  ipm update r116 consuming ho116 by ptsTo_to_uninit
  ipm update r148 consuming ho148 by ptsTo_to_uninit
  ipm update r180 consuming ho180' by ptsTo_to_uninit
  rw [ab_add (ab 0) (a := 80) (b := 4) (c := 84), ab_add (ab 0) (a := 84) (b := 32) (c := 116),
      ab_add (ab 0) (a := 80) (b := 68) (c := 148),
      oldSc.ratchetKey.publicKey.bytes.toList_length, oldSc.ratchetKey.privateKey.bytes.toList_length,
      show (keyToBytes32 oldSc.chainKey.key).length = 32 by simp [keyToBytes32]]
  ipm have s1 consuming [r80, r84] by u_merge_ab (p := ab 0) (off := 80) (m := 4) (n := 32) (k := 36) (off2 := 84)
  ipm have s2 consuming [s1, r116] by u_merge_ab (p := ab 0) (off := 80) (m := 36) (n := 32) (k := 68) (off2 := 116)
  ipm have s3 consuming [s2, r148] by u_merge_ab (p := ab 0) (off := 80) (m := 68) (n := 32) (k := 100) (off2 := 148)
  ipm have hu80_104 consuming [s3, r180] by u_merge_ab (p := ab 0) (off := 80) (m := 100) (n := 4) (k := 104) (off2 := 180)
  ipm update r400 consuming hcct by ptsTo_to_uninit
  ipm update r404 consuming hrk2a by ptsTo_to_uninit
  ipm update r408 consuming hrk2b by ptsTo_to_uninit
  ipm update r416 consuming hrk2c by ptsTo_to_uninit
  ipm update r432 consuming hrk2d by ptsTo_to_uninit
  ipm update r436 consuming hsckT by ptsTo_to_uninit
  ipm update r452 consuming hsckM by ptsTo_to_uninit
  ipm update r456 consuming hsckD by ptsTo_to_uninit
  rw [leBytes128_word128_exact hrk2cl, hrk2cl, leBytes128_word128_exact hsckTl, hsckTl,
      leBytes128_word128_exact hsckDl, hsckDl]
  ipm have t1 consuming [r400, r404] by u_merge_ab (p := ab 0) (off := 400) (m := 4) (n := 4) (k := 8) (off2 := 404)
  ipm have t2 consuming [t1, r408] by u_merge_ab (p := ab 0) (off := 400) (m := 8) (n := 8) (k := 16) (off2 := 408)
  ipm have hu400_32 consuming [t2, r416] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 16) (k := 32) (off2 := 416)
  ipm have v1 consuming [r432, r436] by u_merge_ab (p := ab 0) (off := 432) (m := 4) (n := 16) (k := 20) (off2 := 436)
  ipm have v2 consuming [v1, r452] by u_merge_ab (p := ab 0) (off := 432) (m := 20) (n := 4) (k := 24) (off2 := 452)
  ipm have hu432_40 consuming [v2, r456] by u_merge_ab (p := ab 0) (off := 432) (m := 24) (n := 16) (k := 40) (off2 := 456)
  ipm update r1088 consuming h1088 by ptsTo_to_uninit
  rw [hrckDl]
  ipm have hu1088_128 consuming [r1088, hu1104] by u_merge_ab (p := ab 0) (off := 1088) (m := 16) (n := 112) (k := 128) (off2 := 1104)
  have hpack976 : (ptsTo (ab 0 + 976#64) .full C.rckT16 ∗ ptsTo (ab 0 + 992#64) .full (leBytes32 C.rckMid4) ∗
      ptsTo (ab 0 + 996#64) .full C.rckD20) ⊢ ChainKeyAt (ab 0 + 976#64) .full C.recvCk := by
    rw [← sepConj_assoc, ← ab_add (ab 0) (a := 976) (b := 16) (c := 992),
        ← ab_add (ab 0) (a := 976) (b := 20) (c := 996)]
    exact pack_ck36_at (ab 0 + 976#64) C.recvCk (ab0_off_bound hab (off := 976) (len := 36) (by omega))
  ipm have hck976 consuming [h976, h992, h996] by hpack976
  -- Call 27 13: PublicKey::serialize (arg = smPtr+0x38, rets = [serPtr, serLen])
  have hSer := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 27 13 1 2
    (tdSymAddr_abi_sym 27 (E.pext.public_key_serialize_ok (C.smPtr + 0x38#64) dqSm C.sm.senderRatchetKey pa1 sa1))
    (by dsimp only [publicKeySerializeSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr2_bupd hSer.1 hSer.2 (xs := [C.smPtr + 0x38#64]) rfl rfl)
  ipm goal split left [hsmPk, hheap]
  · dsimp only [tdRegsOfGprs, publicKeySerializeSpec, PublicKeyAt]
    ipm update intro; ipm goal split; · exact ⟨rfl, by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfGprs, publicKeySerializeSpec]
  ipm intro pure serPtr, pure serLen, [hsmPk, hbox, hheap]
  dsimp only [BoxSliceRegsOwn]
  ipm have [pure hserP, hserBack] from hyp hbox
  rcases hserP with ⟨_, hserNz, hserBnd, hserLen⟩; rw [hser33] at hserLen hserBnd
  have hserLen33 : serLen = 33#64 := hserLen
  -- Step B52 ops 65..70 → B63 → B64
  v5_ipm_do prog_steps_block
  v5_ipm_do simp only [hserLen33, show ((33#64 : BitVec 64) &&& 0x8000000000000000#64 == 0#64) = true from rfl,
    ↓reduceIte]; prog_enter
  ipm have [hu0_8, r8] consuming hu0_28 by u_split_ab0 (p := ab 0) (k := 28) (m := 8) (n := 20)
  ipm have [hu8_8, r16] consuming r8 by u_split_ab (p := ab 0) (off := 8) (k := 20) (m := 8) (n := 12) (off2 := 16)
  ipm have [hu16_4, hu20_8] consuming r16 by u_split_ab (p := ab 0) (off := 16) (k := 12) (m := 4) (n := 8) (off2 := 20)
  v5_ipm_do prog_steps_block
  ipm ctx rename H to h16_sck
  v5_ipm_do prog_enter; prog_steps_block
  ipm ctx rename H to h0_ser
  -- Call 29 15: no_alloc_shim
  have hShim := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 29 15 0 0
    (by rw [tdSymAddr_29]; exact rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hrt)
    (by dsimp only [rustNoAllocShimSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr0_bupd hShim.1 hShim.2 (xs := []) rfl rfl)
  ipm goal split left []
  · dsimp only [tdRegsOfGprs, rustNoAllocShimSpec]; ipm update intro; ipm goal pure
  dsimp only [tdRegsOfGprs, rustNoAllocShimSpec]
  ipm intro _
  v5_ipm_do prog_steps_block
  -- Call 30 6: __rust_alloc (33, 1)
  have hAlloc := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 30 6 2 1
    (by rw [tdSymAddr_30]; exact td_alloc_ok m 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) E.hpl E.hrt E.hm)
    (by dsimp only [tdAllocSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr1_bupd hAlloc.1 hAlloc.2 (xs := [33#64, 1#64]) rfl rfl)
  ipm goal split left [hheap]
  · dsimp only [tdRegsOfGprs, tdAllocSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfGprs, tdAllocSpec]
  ipm intro pure newBuf, [pure hnbP, hnbUn, hnbBlk, hheap]
  rcases hnbP with ⟨hnb_nz, _, hnb_bnd⟩
  have hnbNe0 : (newBuf == 0#64) = false := by
    cases h : (newBuf == 0#64)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hnb_nz
  v5_ipm_do prog_steps_block
  v5_ipm_do simp only [hnbNe0, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
  ipm ctx rename H to h8_nb
  -- Unpack hserBack (len = 33 ≠ 0) and call 11 8: memcpy (newBuf, serPtr, 33)
  have hserBackEq : (if C.sm.senderRatchetKey.serialize.length = 0 then emp
      else ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr C.sm.senderRatchetKey.serialize.length) =
      (ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33) := by
    rw [hser33]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  ipm have [hserBs, hserBlk] consuming hserBack by hserBackEq
  have hMc := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 11 8 3 1
    (tdSymAddr_abi_sym 11 (td_memcpy_uninit_ok (onExit := onExit) .full C.sm.senderRatchetKey.serialize E.hpl E.hctx))
    (by dsimp only [memcpyUninitSpec, tdMcs]; omega)
  ipm goal apply by (td_call_gpr1_bupd hMc.1 hMc.2 (xs := [newBuf, serPtr, 33#64]) rfl rfl)
  ipm goal split left [hnbUn, hserBs]
  · dsimp only [tdRegsOfGprs, memcpyUninitSpec]
    ipm update intro; ipm goal split
    · exact ⟨by rw [hser33]; rfl, by simpa using hnb_bnd, by simpa [hser33] using hserBnd⟩
    ipm frame
  dsimp only [tdRegsOfGprs, memcpyUninitSpec]
  ipm intro pure _mc, [hnbBs, hserBs, pure _hmc]
  v5_ipm_do dsimp only [wpOps]; prog_term
  ipm have hk70' from hyp hk70 with [val newBuf, val serPtr, proof (show serPtr ≠ 0#64 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + 33 ≤ 2 ^ 64 from ⟨hserNz, hnb_nz, hnb_bnd⟩)]
  ipm have h8_nb' consuming h8_nb by (by change ptsTo _ _ (leBytes64 _) ⊢ _; exact Entails.rfl :
    ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 newBuf)) ⊢ ptsToU64 (ab 0 + 8#64) .full newBuf)
  ipm goal apply hyp hk70'
  dsimp only [td2bTrMid, td2bKeySlots, ChainKeyAt, ptsToU64, ptsToU32]
  ipm frame

private abbrev td2bWp24 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp) (C : Td2bCtx) : SepProp :=
  tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 24
    [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
     .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64),
     .int .w64 (BitVec.zeroExtend 64 C.msgType32),
     .int .w64 (BitVec.zeroExtend 64 C.rckMid4), .int .w64 (ab 0 + 1408#64),
     .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)]

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk72_to_24_ok (C : Td2bCtx) (hrk2 : C.rk2.length = 32)
    (newBuf serPtr rcBuf : BitVec 64) (rcCap pa4 sa4 : Nat)
    (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hlt_cap : C.tr.ratchet.receiverChains.length < rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    (ctx ∗ ptsToU64 (ab 0) .full serPtr ∗ ptsToU64 (ab 0 + 8#64) .full newBuf ∗
      ptsToU32 (ab 0 + 16#64) .full C.sckMid4 ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 64#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 C.oldChs.length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full C.oldChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) ∗
      m.Block rcBuf (104 * rcCap) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 400#64) .full (some (.ofChainKey C.recvCk)) ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 432#64) 592 ∗
      td2bKeySlots ab C ∗ m.Heap pa4 sa4 ∗
      ((td2bOut24 m ab C ∗ m.Heap pa4 sa4) -∗ td2bWp24 pl ctx m pops ab retPost tailPost C)) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 72
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 C.oldChs.length),
       .int .w64 (BitVec.zeroExtend 64 C.rckMid4), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 400#64), .int .w64 serPtr] := by
  dsimp only [td2bTrMid, td2bKeySlots]
  ipm enter as [pers hctx, h0ser, h8nb, h16sck, hu20, hrcCap, hrcBuf, hrcLen, hsl, hun, hblk, hckPb,
    hnbBs, hnbBlk, hserBs, hserBlk, [hmt, hu80, hrk2p, hmfj, hpc, hu228, hpqr, hlik, hrik],
    hu320, hu432, [hnp, hns, hu1088, hrck0, hrck1, hsck0, hsck1, hu1280], hheap, hk24]
  have hold_len : C.oldChs.length = C.tr.ratchet.receiverChains.length := List.length_map ..
  have hser33 : C.sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [C.sm.senderRatchetKey.bytes.toList_length]
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)
  have hmul104 : BitVec.ofNat 64 C.oldChs.length * 104#64 = BitVec.ofNat 64 (104 * C.oldChs.length) := by
    have := mul_104_bv (n := C.oldChs.length) (by omega); simpa using this
  have helem_eq : rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 = elemPtr := by
    dsimp only [elemPtr]; rw [hmul104]
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h2 : elemPtr.toNat = rcBuf.toNat + 104 * C.oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- Split uninit slot at elemPtr into exact store chunks (8, 8, 8, 8, 16, 16, 8, 16, 16) + remainder
  have hsplit_un : ptsToUninit elemPtr (104 * (rcCap - C.oldChs.length)) =
      (ptsToUninit elemPtr 8 ∗ ptsToUninit (elemPtr + 8#64) 8 ∗ ptsToUninit (elemPtr + 16#64) 8 ∗
        ptsToUninit (elemPtr + 24#64) 8 ∗ ptsToUninit (elemPtr + 32#64) 16 ∗
        ptsToUninit (elemPtr + 48#64) 16 ∗ ptsToUninit (elemPtr + 64#64) 8 ∗
        ptsToUninit (elemPtr + 72#64) 16 ∗ ptsToUninit (elemPtr + 88#64) 16 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (C.oldChs.length + 1))) (104 * (rcCap - (C.oldChs.length + 1)))) := by
    have ha104 : elemPtr + BitVec.ofNat 64 104 = rcBuf + BitVec.ofNat 64 (104 * (C.oldChs.length + 1)) := by
      dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 104 * (rcCap - C.oldChs.length) = 104 + 104 * (rcCap - (C.oldChs.length + 1)) by omega,
        ptsToUninit_add (by omega), ha104,
        show (104 : Nat) = 8 + (8 + (8 + (8 + (16 + (16 + (8 + (16 + 16))))))) by decide]
    repeat rw [ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  ipm have [he0, he8, he16, he24, he32, he48, he64, he72, he88, hunRem] consuming hun by hsplit_un
  rw [← helem_eq]
  -- Relocate OptProtoChainKeyOwn from ab0+400 to elemPtr+72
  ipm have ⟨ckBs, [pure hckBs, hckBsP, hwandCk]⟩ consuming hckPb by
    (reloc_optChainKey m.Block .full (some (.ofChainKey C.recvCk)) (ab 0 + 400#64) (elemPtr + 72#64) (by bv_omega))
  have hck0l : (ckBs.take 16).length = 16 := by simp [hckBs]
  have hck1l : (ckBs.drop 16).length = 16 := by simp [hckBs]
  have hckSp : ptsTo (ab 0 + 400#64) .full ckBs =
      (ptsTo (ab 0 + 400#64) .full (leBytes128 (word128OfBytesLE (ckBs.take 16) 0)) ∗
        ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE (ckBs.drop 16) 0))) := by
    rw [leBytes128_word128_exact hck0l, leBytes128_word128_exact hck1l,
        ptsTo_split2 (p := ab 0 + 400#64) (bs := ckBs) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 400) (b := 16) (c := 416)]
  ipm have [hck0, hck1] consuming hckBsP by hckSp
  -- Step B72 all 46 ops (stores 104B ProtoChainOwn + increments rcLen, branches to B73 since 33 ≠ 0)
  v5_ipm_do prog_enter; prog_steps_block
  -- Reassemble newCh = ProtoChainOwn at elemPtr and append to ProtoChainSliceOwn
  let newCh : ProtoChainData := ProtoChainData.ofReceiverChain C.newRc
  have hpack_ch : (ptsTo elemPtr .full (leBytes64 33#64) ∗
      ptsTo (elemPtr + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 33#64) ∗
      ptsTo (elemPtr + 24#64) .full (leBytes64 0#64) ∗
      ptsTo (elemPtr + 32#64) .full (leBytes128 0x00000000000000000000000000000001#128) ∗
      ptsTo (elemPtr + 48#64) .full (leBytes128 0x00000000000000080000000000000000#128) ∗
      ptsTo (elemPtr + 64#64) .full (leBytes64 0#64) ∗
      ptsTo (elemPtr + 72#64) .full (leBytes128 (word128OfBytesLE (ckBs.take 16) 0)) ∗
      ptsTo (elemPtr + 88#64) .full (leBytes128 (word128OfBytesLE (ckBs.drop 16) 0)) ∗
      (ptsTo (elemPtr + 72#64) .full ckBs -∗ OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey C.recvCk))) ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33) ⊢
      ProtoChainOwn m.Block elemPtr .full newCh := by
    have h128a : leBytes128 0x00000000000000000000000000000001#128 = leBytes64 1#64 ++ leBytes64 0#64 := by decide
    have h128b : leBytes128 0x00000000000000080000000000000000#128 = leBytes64 0#64 ++ leBytes64 8#64 := by decide
    rw [h128a, h128b, leBytes128_word128_exact hck0l, leBytes128_word128_exact hck1l,
        ptsTo_append (addr := elemPtr + 32#64) (by decide), ptsTo_append (addr := elemPtr + 48#64) (by decide)]
    simp only [show (leBytes64 1#64).length = 8 from rfl, show (leBytes64 0#64).length = 8 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd]
    ipm enter as [p0, p8, p16, p24, [p32, p40], [p48, p56], p64, p72, p88, hw, hnb, hblk]
    ipm have p72All consuming [p72, p88] by (by
      rw [ptsTo_join_step (by rw [hck0l]; bv_omega) (by rw [hck0l, hck1l]; omega), List.take_append_drop]
      exact Entails.rfl :
      (ptsTo (elemPtr + 72#64) .full (ckBs.take 16) ∗ ptsTo (elemPtr + 88#64) .full (ckBs.drop 16)) ⊢
        ptsTo (elemPtr + 72#64) .full ckBs)
    ipm have hckE from hyp hw with [hyp p72All]
    dsimp only [ProtoChainOwn, newCh, ProtoChainData.ofReceiverChain, Td2bCtx.newRc]
    ipm goal split; · exact helem_bnd
    ipm goal split left [p0, p8, p16, hnb, hblk]
    · dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists 33, newBuf
      ipm goal split; · exact ⟨by omega, by omega, by decide, hnb_nz, by omega⟩
      rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]; ipm frame
    ipm goal split left [p24, p32, p40]
    · dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists 0, 1#64
      ipm goal split; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide⟩
      simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame
    ipm goal split left [p48, p56, p64]
    · dsimp only [VecProtoMessageKeyOwn, ptsToU64]; ipm goal exists 0, 8#64
      ipm goal split; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩
      simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; ipm frame
    dsimp only [Option.map]; ipm goal exact hckE
  -- Enter B73 and step up to call 7 5 (__rust_dealloc serPtr 33)
  v5_ipm_do prog_enter; prog_steps_block
  have hDe := td_ext_dealloc E serPtr 33 pa4 sa4
  ipm goal apply by (td_call_gpr0_bupd hDe.1 hDe.2 (xs := [serPtr, 33#64, 1#64]) rfl rfl)
  ipm goal split left [hserBs, hserBlk, hheap]
  · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
    ipm update hserUn consuming hserBs by ptsTo_to_uninit
    rw [hser33]; ipm update intro; ipm goal split; · exact ⟨rfl, hserNz⟩
    ipm frame
  dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
  ipm intro hheap
  -- Reclaim hck0, hck1 (ab0+400..432) at B73's Op.load (op 8)
  v5_ipm_do prog_pure
  ipm update r400 consuming hck0 by ptsTo_to_uninit
  ipm update r416 consuming hck1 by ptsTo_to_uninit
  rw [leBytes128_word128_exact hck0l, hck0l, leBytes128_word128_exact hck1l, hck1l]
  ipm have hu400_32 consuming [r400, r416] by u_merge_ab (p := ab 0) (off := 400) (m := 16) (n := 16) (k := 32) (off2 := 416)
  ipm have hu320_112 consuming [hu320, hu400_32] by u_merge_ab (p := ab 0) (off := 320) (m := 80) (n := 32) (k := 112) (off2 := 400)
  ipm have hu320_704 consuming [hu320_112, hu432] by u_merge_ab (p := ab 0) (off := 320) (m := 112) (n := 592) (k := 704) (off2 := 432)
  -- Step B73 op 8 → B74 → branch len+1 < 6 (true!) → B78
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_enter; prog_steps_block
  have hlt6 : BitVec.ult (BitVec.ofNat 64 C.oldChs.length + 1#64) 6#64 = true := by
    have := C.hrcs_lt5; rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_add, ofNat64_toNat (by omega)]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  v5_ipm_do simp only [hlt6, ↓reduceIte]; prog_enter; prog_pure_n 5
  -- Materialize pad4 from hu228 at B78's Op.load (op 5)!
  ipm update exists pad4, [pure hpad4, hpad4p] from hyp hu228
  -- Pack newCh + append to ProtoChainSliceOwn + VecProtoChainOwn
  have hpack_ch' : (ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64) .full (leBytes64 33#64) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 8#64) .full (leBytes64 newBuf) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 16#64) .full (leBytes64 33#64) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 24#64) .full (leBytes64 0#64) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 32#64) .full (leBytes128 0x00000000000000000000000000000001#128) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 48#64) .full (leBytes128 0x00000000000000080000000000000000#128) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 64#64) .full (leBytes64 0#64) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 72#64) .full (ckBs.take 16) ∗
      ptsTo (rcBuf + BitVec.ofNat 64 C.oldChs.length * 104#64 + 88#64) .full (leBytes128 (word128OfBytesLE (ckBs.drop 16) 0)) ∗
      (ptsTo (elemPtr + 72#64) .full ckBs -∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey C.recvCk))) ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33) ⊢
      ProtoChainOwn m.Block elemPtr .full newCh := by
    rw [← leBytes128_word128_exact hck0l]; simp only [helem_eq]; exact hpack_ch
  ipm goal apply by (td_cut_ent hpack_ch'); ipm frame; ipm intro hchOut
  ipm have hslApp consuming [hsl, hchOut] by (protoChainSlice_append_singleton m.Block C.oldChs rcBuf newCh (by omega))
  let appendedChs := C.oldChs ++ [newCh]
  have happ_map : C.appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by
    simp [Td2bCtx.appendedRcs, appendedChs, Td2bCtx.oldChs, newCh]
  have happ_len : appendedChs.length = C.oldChs.length + 1 := by simp [appendedChs]
  have hdrop_map : C.newRcs.map ProtoChainData.ofReceiverChain = appendedChs := by
    have := C.hrcs_lt5
    rw [List.map_drop, happ_map,
        show C.appendedRcs.length = C.oldChs.length + 1 by simp [Td2bCtx.appendedRcs, Td2bCtx.oldChs],
        Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
  have hpack_v : (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 64#64) .full rcBuf ∗
      ptsTo (ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 C.oldChs.length + 1#64)) ∗
      ProtoChainSliceOwn m.Block rcBuf .full appendedChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (C.oldChs.length + 1))) (104 * (rcCap - (C.oldChs.length + 1))) ∗
      m.Block rcBuf (104 * rcCap)) ⊢
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full (C.newRcs.map .ofReceiverChain) := by
    rw [hdrop_map]; dsimp only [VecProtoChainOwn, ptsToU64]
    ipm enter as [c0, b0, l0, sl, un, bl]
    ipm goal exists rcCap, rcBuf
    ipm goal split; · exact ⟨ab0_off_bound hab (off := 56) (len := 24) (by omega), by omega, hc63, h104, hbnz, hbal, hbbnd⟩
    have hcne : rcCap ≠ 0 := by omega
    have hlenEq : BitVec.ofNat 64 C.oldChs.length + 1#64 = BitVec.ofNat 64 appendedChs.length := by
      rw [happ_len]; bv_omega
    rw [hlenEq]; simp only [hcne, ↓reduceIte, happ_len, ab_add (ab 0) (a := 56) (b := 8) (c := 64),
      ab_add (ab 0) (a := 56) (b := 16) (c := 72)]
    ipm frame
  ipm goal apply by (td_cut_ent hpack_v); ipm frame; ipm intro hvecOut
  -- Prepare B78 loads (newPub, newPriv, sckD20, sckT16, rckD20, rckT16) & split scratch
  let npb := C.newPub.bytes.toList; let nsb := C.newPriv.bytes.toList
  have hnp32 : npb.length = 32 := C.newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := C.newPriv.bytes.toList_length
  have hnp_t : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d : (nsb.drop 16).length = 16 := by simp [hns32]
  have hs0l : C.sckD20.length = 16 := by simp [Td2bCtx.sckD20, keyToBytes32, leBytes32]
  have hs1l : C.sckT16.length = 16 := by simp [Td2bCtx.sckT16, keyToBytes32]
  have hr0l : C.rckD20.length = 16 := by simp [Td2bCtx.rckD20, keyToBytes32, leBytes32]
  have hr1l : C.rckT16.length = 16 := by simp [Td2bCtx.rckT16, keyToBytes32]
  ipm have [hnp0, hnp1] consuming hnp by (by
    rw [leBytes128_word128_exact hnp_t, leBytes128_word128_exact hnp_d,
        ptsTo_split2 (p := ab 0 + 1024#64) (bs := npb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1024) (b := 16) (c := 1040)]; exact Entails.rfl :
    ptsTo (ab 0 + 1024#64) .full npb ⊢
      ptsTo (ab 0 + 1024#64) .full (leBytes128 (word128OfBytesLE (npb.take 16) 0)) ∗
      ptsTo (ab 0 + 1040#64) .full (leBytes128 (word128OfBytesLE (npb.drop 16) 0)))
  ipm have [hns0, hns1] consuming hns by (by
    rw [leBytes128_word128_exact hns_t, leBytes128_word128_exact hns_d,
        ptsTo_split2 (p := ab 0 + 1056#64) (bs := nsb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1056) (b := 16) (c := 1072)]; exact Entails.rfl :
    ptsTo (ab 0 + 1056#64) .full nsb ⊢
      ptsTo (ab 0 + 1056#64) .full (leBytes128 (word128OfBytesLE (nsb.take 16) 0)) ∗
      ptsTo (ab 0 + 1072#64) .full (leBytes128 (word128OfBytesLE (nsb.drop 16) 0)))
  ipm have hrck0' consuming hrck0 by (by rw [leBytes128_word128_exact hr0l]; exact Entails.rfl :
    ptsTo (ab 0 + 1216#64) .full C.rckD20 ⊢ ptsTo (ab 0 + 1216#64) .full (leBytes128 (word128OfBytesLE C.rckD20 0)))
  ipm have hrck1' consuming hrck1 by (by rw [leBytes128_word128_exact hr1l]; exact Entails.rfl :
    ptsTo (ab 0 + 1232#64) .full C.rckT16 ⊢ ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE C.rckT16 0)))
  ipm have hsck0' consuming hsck0 by (by rw [leBytes128_word128_exact hs0l]; exact Entails.rfl :
    ptsTo (ab 0 + 1248#64) .full C.sckD20 ⊢ ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE C.sckD20 0)))
  ipm have hsck1' consuming hsck1 by (by rw [leBytes128_word128_exact hs1l]; exact Entails.rfl :
    ptsTo (ab 0 + 1264#64) .full C.sckT16 ⊢ ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE C.sckT16 0)))
  ipm have [hu80_4, r84] consuming hu80 by u_split_ab (p := ab 0) (off := 80) (k := 104) (m := 4) (n := 100) (off2 := 84)
  ipm have [hu84_16, r100] consuming r84 by u_split_ab (p := ab 0) (off := 84) (k := 100) (m := 16) (n := 84) (off2 := 100)
  ipm have [hu100_16, r116] consuming r100 by u_split_ab (p := ab 0) (off := 100) (k := 84) (m := 16) (n := 68) (off2 := 116)
  ipm have [hu116_16, r132] consuming r116 by u_split_ab (p := ab 0) (off := 116) (k := 68) (m := 16) (n := 52) (off2 := 132)
  ipm have [hu132_16, r148] consuming r132 by u_split_ab (p := ab 0) (off := 132) (k := 52) (m := 16) (n := 36) (off2 := 148)
  ipm have [hu148_16, r164] consuming r148 by u_split_ab (p := ab 0) (off := 148) (k := 36) (m := 16) (n := 20) (off2 := 164)
  ipm have [hu164_4, hu168_16] consuming r164 by u_split_ab (p := ab 0) (off := 164) (k := 20) (m := 4) (n := 16) (off2 := 168)
  ipm have [hu320_368, r688] consuming hu320_704 by u_split_ab (p := ab 0) (off := 320) (k := 704) (m := 368) (n := 336) (off2 := 688)
  ipm have [hu688_16, r704] consuming r688 by u_split_ab (p := ab 0) (off := 688) (k := 336) (m := 16) (n := 320) (off2 := 704)
  ipm have [hu704_16, hu720_304] consuming r704 by u_split_ab (p := ab 0) (off := 704) (k := 320) (m := 16) (n := 304) (off2 := 720)
  ipm have [hu1088_16, r1104] consuming hu1088 by u_split_ab (p := ab 0) (off := 1088) (k := 128) (m := 16) (n := 112) (off2 := 1104)
  ipm have [hu1104_16, r1120] consuming r1104 by u_split_ab (p := ab 0) (off := 1104) (k := 112) (m := 16) (n := 96) (off2 := 1120)
  ipm have [hu1120_16, r1136] consuming r1120 by u_split_ab (p := ab 0) (off := 1120) (k := 96) (m := 16) (n := 80) (off2 := 1136)
  ipm have [hu1136_16, r1152] consuming r1136 by u_split_ab (p := ab 0) (off := 1136) (k := 80) (m := 16) (n := 64) (off2 := 1152)
  ipm have [hu1152_16, r1168] consuming r1152 by u_split_ab (p := ab 0) (off := 1152) (k := 64) (m := 16) (n := 48) (off2 := 1168)
  ipm have [hu1168_16, hu1184_32] consuming r1168 by u_split_ab (p := ab 0) (off := 1168) (k := 48) (m := 16) (n := 32) (off2 := 1184)
  -- Step ALL of B78 ops 5..72 right to B24!
  v5_ipm_do prog_steps_block
  -- Pack TripleRatchetOwn, normalize ab0+688/704, bundle |==> reclaims for ab0+0..32 and ab0+720..1408, apply hk24!
  have hpack_tr : (VecProtoChainOwn m.Block (ab 0 + 56#64) .full (C.newRcs.map .ofReceiverChain) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 84#64) .full (leBytes128 (word128OfBytesLE (npb.take 16) 0)) ∗
      ptsTo (ab 0 + 100#64) .full (leBytes128 (word128OfBytesLE (npb.drop 16) 0)) ∗
      ptsTo (ab 0 + 116#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (nsb.take 16) 0))) ∗
      ptsTo (ab 0 + 132#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (nsb.drop 16) 0))) ∗
      ptsTo (ab 0 + 148#64) .full (leBytes128 (word128OfBytesLE C.sckT16 0)) ∗
      ptsTo (ab 0 + 164#64) .full (Val.encodeLE .w32 (.int .w32 C.sckMid4)) ∗
      ptsTo (ab 0 + 168#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE C.sckD20 0))) ∗
      ptsTo (ab 0 + 184#64) .full C.rk2 ∗
      ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 C.tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 224#64) .full C.prevCtr ∗
      ptsTo (ab 0 + 228#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 232#64) .full C.tr.pqrState ∗
      IdentityKeyAt (ab 0 + 256#64) .full C.tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full C.tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full { C.tr with ratchet := C.rs' } := by
    change (_ ∗ _ ∗ _ ∗ _ ∗ ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes128 _) ∗ _ ∗
        ptsTo _ _ (leBytes32 _) ∗ ptsTo _ _ (leBytes128 _) ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ⊢ _
    rw [leBytes128_word128_exact hnp_t, leBytes128_word128_exact hnp_d,
        leBytes128_word128_exact hns_t, leBytes128_word128_exact hns_d,
        leBytes128_word128_exact hs1l, leBytes128_word128_exact hs0l]
    ipm enter as [a1, a2, p0, p1, s0, s1, ck0, ck1, ck2, a3, a4, a5, a6, a7, a8, a9]
    ipm have hpkAll consuming [p0, p1] by (by
      rw [ptsTo_join_step (by rw [hnp_t]; bv_omega) (by rw [hnp_t, hnp_d]; omega), List.take_append_drop]; exact Entails.rfl :
      (ptsTo (ab 0 + 84#64) .full (npb.take 16) ∗ ptsTo (ab 0 + 100#64) .full (npb.drop 16)) ⊢ ptsTo (ab 0 + 84#64) .full npb)
    ipm have hskAll consuming [s0, s1] by (by
      rw [ptsTo_join_step (by rw [hns_t]; bv_omega) (by rw [hns_t, hns_d]; omega), List.take_append_drop]; exact Entails.rfl :
      (ptsTo (ab 0 + 116#64) .full (nsb.take 16) ∗ ptsTo (ab 0 + 132#64) .full (nsb.drop 16)) ⊢ ptsTo (ab 0 + 116#64) .full nsb)
    ipm have hckAll consuming [ck0, ck1, ck2] by (by
      rw [← sepConj_assoc, ← ab_add (ab 0) (a := 148) (b := 16) (c := 164),
          ← ab_add (ab 0) (a := 148) (b := 20) (c := 168)]
      exact pack_ck36_at (ab 0 + 148#64) C.sendCk (ab0_off_bound hab (off := 148) (len := 36) (by omega)) :
      (ptsTo (ab 0 + 148#64) .full C.sckT16 ∗ ptsTo (ab 0 + 164#64) .full (leBytes32 C.sckMid4) ∗
        ptsTo (ab 0 + 168#64) .full C.sckD20) ⊢ ChainKeyAt (ab 0 + 148#64) .full C.sendCk)
    ipm goal apply by (pack_tripleRatchet_ab0 m.Block ab hab C.tr C.newPub C.newPriv C.rk2 C.sendCk C.newRcs
      C.prevCtr pad4 hrk2 hpad4)
    ipm frame
  have hre0_32 : (ptsToU64 (ab 0) .full serPtr ∗ ptsToU64 (ab 0 + 8#64) .full newBuf ∗
      ptsToU32 (ab 0 + 16#64) .full C.sckMid4 ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      ptsToU32 (ab 0 + 28#64) .full C.msgType32) ⊢ |==> ptsToUninit (ab 0) 32 := by
    ipm enter as [p0, p8, p16, u20, p28]
    ipm update u0 consuming p0 by ptsToU64_to_uninit
    ipm update u8 consuming p8 by ptsToU64_to_uninit
    ipm update u16 consuming p16 by ptsToU32_to_uninit
    ipm update u28 consuming p28 by ptsToU32_to_uninit
    ipm have a1 consuming [u0, u8] by u_merge (p := ab 0) (m := 8) (n := 8) (k := 16)
    ipm have a2 consuming [a1, u16] by u_merge (p := ab 0) (m := 16) (n := 4) (k := 20)
    ipm have a3 consuming [a2, u20] by u_merge (p := ab 0) (m := 20) (n := 8) (k := 28)
    ipm have a4 consuming [a3, u28] by u_merge (p := ab 0) (m := 28) (n := 4) (k := 32)
    ipm update intro; ipm goal exact a4
  have hre720_688 : (ptsToUninit (ab 0 + 720#64) 304 ∗
      ptsTo (ab 0 + 1024#64) .full (leBytes128 (word128OfBytesLE (npb.take 16) 0)) ∗
      ptsTo (ab 0 + 1040#64) .full (leBytes128 (word128OfBytesLE (npb.drop 16) 0)) ∗
      ptsTo (ab 0 + 1056#64) .full (leBytes128 (word128OfBytesLE (nsb.take 16) 0)) ∗
      ptsTo (ab 0 + 1072#64) .full (leBytes128 (word128OfBytesLE (nsb.drop 16) 0)) ∗
      ptsToUninit (ab 0 + 1088#64) 16 ∗
      ptsTo (ab 0 + 1104#64) .full (leBytes128 (word128OfBytesLE (npb.take 16) 0)) ∗
      ptsTo (ab 0 + 1120#64) .full (leBytes128 (word128OfBytesLE (npb.drop 16) 0)) ∗
      ptsTo (ab 0 + 1136#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (nsb.take 16) 0))) ∗
      ptsTo (ab 0 + 1152#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (nsb.drop 16) 0))) ∗
      ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE C.sckT16 0)) ∗
      ptsToUninit (ab 0 + 1184#64) 32 ∗
      ptsTo (ab 0 + 1216#64) .full (leBytes128 (word128OfBytesLE C.rckD20 0)) ∗
      ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE C.rckT16 0)) ∗
      ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE C.sckD20 0)) ∗
      ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE C.sckT16 0)) ∗
      ptsToUninit (ab 0 + 1280#64) 128) ⊢ |==> ptsToUninit (ab 0 + 720#64) 688 := by
    change (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes128 _) ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ⊢ _
    rw [leBytes128_word128_exact hnp_t, leBytes128_word128_exact hnp_d,
        leBytes128_word128_exact hns_t, leBytes128_word128_exact hns_d,
        leBytes128_word128_exact hs1l, leBytes128_word128_exact hs0l,
        leBytes128_word128_exact hr0l, leBytes128_word128_exact hr1l]
    ipm enter as [u720, p1, p2, p3, p4, u1088, q1, q2, q3, q4, q5, u1184, r1, r2, r3, r4, u1280]
    ipm update v1 consuming p1 by ptsTo_to_uninit; ipm update v2 consuming p2 by ptsTo_to_uninit
    ipm update v3 consuming p3 by ptsTo_to_uninit; ipm update v4 consuming p4 by ptsTo_to_uninit
    ipm update w1 consuming q1 by ptsTo_to_uninit; ipm update w2 consuming q2 by ptsTo_to_uninit
    ipm update w3 consuming q3 by ptsTo_to_uninit; ipm update w4 consuming q4 by ptsTo_to_uninit
    ipm update w5 consuming q5 by ptsTo_to_uninit; ipm update x1 consuming r1 by ptsTo_to_uninit
    ipm update x2 consuming r2 by ptsTo_to_uninit; ipm update x3 consuming r3 by ptsTo_to_uninit
    ipm update x4 consuming r4 by ptsTo_to_uninit
    rw [hnp_t, hnp_d, hns_t, hns_d, hs1l, hs0l, hr0l, hr1l]
    ipm have a1 consuming [u720, v1] by u_merge_ab (p := ab 0) (off := 720) (m := 304) (n := 16) (k := 320) (off2 := 1024)
    ipm have a2 consuming [a1, v2] by u_merge_ab (p := ab 0) (off := 720) (m := 320) (n := 16) (k := 336) (off2 := 1040)
    ipm have a3 consuming [a2, v3] by u_merge_ab (p := ab 0) (off := 720) (m := 336) (n := 16) (k := 352) (off2 := 1056)
    ipm have a4 consuming [a3, v4] by u_merge_ab (p := ab 0) (off := 720) (m := 352) (n := 16) (k := 368) (off2 := 1072)
    ipm have a5 consuming [a4, u1088] by u_merge_ab (p := ab 0) (off := 720) (m := 368) (n := 16) (k := 384) (off2 := 1088)
    ipm have a6 consuming [a5, w1] by u_merge_ab (p := ab 0) (off := 720) (m := 384) (n := 16) (k := 400) (off2 := 1104)
    ipm have a7 consuming [a6, w2] by u_merge_ab (p := ab 0) (off := 720) (m := 400) (n := 16) (k := 416) (off2 := 1120)
    ipm have a8 consuming [a7, w3] by u_merge_ab (p := ab 0) (off := 720) (m := 416) (n := 16) (k := 432) (off2 := 1136)
    ipm have a9 consuming [a8, w4] by u_merge_ab (p := ab 0) (off := 720) (m := 432) (n := 16) (k := 448) (off2 := 1152)
    ipm have a10 consuming [a9, w5] by u_merge_ab (p := ab 0) (off := 720) (m := 448) (n := 16) (k := 464) (off2 := 1168)
    ipm have a11 consuming [a10, u1184] by u_merge_ab (p := ab 0) (off := 720) (m := 464) (n := 32) (k := 496) (off2 := 1184)
    ipm have a12 consuming [a11, x1] by u_merge_ab (p := ab 0) (off := 720) (m := 496) (n := 16) (k := 512) (off2 := 1216)
    ipm have a13 consuming [a12, x2] by u_merge_ab (p := ab 0) (off := 720) (m := 512) (n := 16) (k := 528) (off2 := 1232)
    ipm have a14 consuming [a13, x3] by u_merge_ab (p := ab 0) (off := 720) (m := 528) (n := 16) (k := 544) (off2 := 1248)
    ipm have a15 consuming [a14, x4] by u_merge_ab (p := ab 0) (off := 720) (m := 544) (n := 16) (k := 560) (off2 := 1264)
    ipm have a16 consuming [a15, u1280] by u_merge_ab (p := ab 0) (off := 720) (m := 560) (n := 128) (k := 688) (off2 := 1280)
    ipm update intro; ipm goal exact a16
  have hnorm688 : (ptsTo (ab 0 + 688#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE C.rckD20 0))) ∗
      ptsTo (ab 0 + 704#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE C.rckT16 0)))) ⊢
      (ptsTo (ab 0 + 688#64) .full C.rckD20 ∗ ptsTo (ab 0 + 704#64) .full C.rckT16) := by
    change (ptsTo (ab 0 + 688#64) .full (leBytes128 _) ∗ ptsTo (ab 0 + 704#64) .full (leBytes128 _)) ⊢ _
    rw [leBytes128_word128_exact hr0l, leBytes128_word128_exact hr1l]; exact Entails.rfl
  ipm goal apply by (td_cut_ent hpack_tr); ipm frame; ipm intro htrOut
  ipm goal apply by (td_cut_ent hnorm688); ipm frame; ipm intro [h688Out, h704Out]
  ipm goal apply by (td_cut_ent hre0_32); ipm frame; ipm intro hu0_32b
  ipm goal apply by (td_cut_ent hre720_688); ipm frame; ipm intro hu720_688b
  ipm goal apply hyp hk24; dsimp only [td2bOut24]; ipm frame

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk70_to_24_ok (C : Td2bCtx) (hrk2_len : C.rk2.length = 32)
    (newBuf serPtr : BitVec 64) (pa2 sa2 : Nat)
    (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hpa2 : pops.callPhys + mallocPhysCost 32 ≤ pa2)
    (hsa2 : pops.callSlots + mallocSlotsCost 32 ≤ sa2) :
    (ctx ∗ ptsToU64 (ab 0) .full serPtr ∗ ptsToU64 (ab 0 + 8#64) .full newBuf ∗
      ptsToU32 (ab 0 + 16#64) .full C.sckMid4 ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      VecProtoChainOwn m.Block (ab 0 + 56#64) .full C.oldChs ∗
      td2bTrMid m ab C ∗ ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsToUninit (ab 0 + 400#64) 32 ∗ ptsToUninit (ab 0 + 432#64) 40 ∗
      ptsToUninit (ab 0 + 472#64) 504 ∗ ChainKeyAt (ab 0 + 976#64) .full C.recvCk ∗
      ptsToUninit (ab 0 + 1012#64) 12 ∗ td2bKeySlots ab C ∗
      ptsTo newBuf .full C.sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full C.sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      m.Heap pa2 sa2 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa2 - (pops.callPhys + mallocPhysCost 32) ≤ pa4 ∧
         sa2 - (pops.callSlots + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (td2bOut24 m ab C ∗ m.Heap pa4 sa4) -∗ td2bWp24 pl ctx m pops ab retPost tailPost C)) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 70
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 33#64,
       .int .w64 (BitVec.zeroExtend 64 C.rckMid4), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 400#64), .int .w64 serPtr] := by
  ipm enter as [pers hctx, h0ser, h8nb, h16sck, hu20, hrcs, htrMid, hu320, hu400, hu432, hu472,
    hck976, hu1012, hkeys, hnbBs, hnbBlk, hserBs, hserBlk, hheap, hk24]
  have hold_len : C.oldChs.length = C.tr.ratchet.receiverChains.length := List.length_map ..
  v5_ipm_do prog_enter; prog_steps_block
  -- Call 35 1: ChainKey::to_pb (sret = ab0+400, arg = ab0+976)
  have hToPb := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 35 1 1
    (tdSymAddr_abi_sym 35 (E.pext.chain_key_to_pb_ok (ab 0 + 400#64) (ab 0 + 976#64) .full C.recvCk pa2 sa2))
    (by dsimp only [chainKeyToPbSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hToPb.1 hToPb.2 (sretPtr := ab 0 + 400#64) (xs := [ab 0 + 976#64]) rfl rfl)
  ipm goal split left [hu400, hck976, hheap]
  · dsimp only [tdRegsOfSret, chainKeyToPbSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, ab0_off_bound hab (off := 400) (len := 32) (by omega), by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfSret, chainKeyToPbSpec]
  ipm intro [hckPb, hck976, hheap]
  -- Reclaim hck976 (36B) at B70's Op.load (op 4) and merge hu432..1024 → 592B
  v5_ipm_do prog_pure
  dsimp only [ChainKeyAt, ptsToU32]
  ipm have [pure _h976, hk976, hi976] from hyp hck976
  ipm have h976All consuming [hk976, hi976] by (by
    rw [ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])]; exact Entails.rfl :
    (ptsTo (ab 0 + 976#64) .full (keyToBytes32 C.recvCk.key) ∗
      ptsTo (ab 0 + 976#64 + 32#64) .full (leBytes32 C.recvCk.index)) ⊢
      ptsTo (ab 0 + 976#64) .full (keyToBytes32 C.recvCk.key ++ leBytes32 C.recvCk.index))
  ipm update r976 consuming h976All by ptsTo_to_uninit
  rw [show (keyToBytes32 C.recvCk.key ++ leBytes32 C.recvCk.index).length = 36 by simp [keyToBytes32, leBytes32]]
  ipm have hu432_544 consuming [hu432, hu472] by u_merge_ab (p := ab 0) (off := 432) (m := 40) (n := 504) (k := 544) (off2 := 472)
  ipm have hu432_580 consuming [hu432_544, r976] by u_merge_ab (p := ab 0) (off := 432) (m := 544) (n := 36) (k := 580) (off2 := 976)
  ipm have hu432_592 consuming [hu432_580, hu1012] by u_merge_ab (p := ab 0) (off := 432) (m := 580) (n := 12) (k := 592) (off2 := 1012)
  -- Unpack VecProtoChainOwn at ab0+56, step ops 4..7 (load rcLen, rcCap; cmp ne)
  dsimp only [VecProtoChainOwn]
  ipm have ⟨rcCap, rcBuf, [pure hrcP, hrcCap, hrcBuf, hrcLen, hrcBack]⟩ from hyp hrcs
  rcases hrcP with ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
  ipm have hrcBuf' consuming hrcBuf by (by rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 56#64 + 8#64) .full rcBuf ⊢ ptsToU64 (ab 0 + 64#64) .full rcBuf)
  ipm have hrcLen' consuming hrcLen by (by rw [ab_add (ab 0) (a := 56) (b := 16) (c := 72)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 56#64 + 16#64) .full (BitVec.ofNat 64 C.oldChs.length) ⊢
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 C.oldChs.length))
  dsimp only [ptsToU64]
  let pa3 := pa2 - mallocPhysCost 32; let sa3 := sa2 - mallocSlotsCost 32
  v5_ipm_do prog_steps_block
  -- Branch on rcLen != rcCap
  by_cases hlt_c : C.oldChs.length < rcCap
  · have hne : (BitVec.ofNat 64 C.oldChs.length != BitVec.ofNat 64 rcCap) = true := by
      simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht; omega
    v5_ipm_do simp only [hne, ↓reduceIte]
    have hcnz : rcCap ≠ 0 := by omega
    simp only [hcnz, ↓reduceIte]
    ipm have [hsl, hun, hblk] from hyp H1
    ipm goal apply by (td_blk72_to_24_ok E ab retPost tailPost hab C hrk2_len newBuf serPtr rcBuf rcCap pa3 sa3
      hserNz hnb_nz hnb_bnd (by omega) hcap63 h104 hbnz hbal hbbnd)
    dsimp only [ptsToU32, ptsToU64]; ipm frame
    ipm intro [hout, hheap]
    ipm have hk24' from hyp hk24 with [val pa3, val sa3, proof (show pa2 - (pops.callPhys + mallocPhysCost 32) ≤ pa3 ∧
      sa2 - (pops.callSlots + mallocSlotsCost 32) ≤ sa3 from ⟨by omega, by omega⟩)]
    ipm goal apply hyp hk24'; ipm frame
  · have heq_c : C.oldChs.length = rcCap := by omega
    have hne : (BitVec.ofNat 64 C.oldChs.length != BitVec.ofNat 64 rcCap) = false := by
      rw [heq_c]; simp
    v5_ipm_do simp only [hne, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    -- Prepare usedBs / B_used via ireloc_protoChainSlice and call 36 4 (grow_one)
    have hprep :
        (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full C.oldChs ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) ∗
          m.Block rcBuf (104 * rcCap)) ⊢
        ∃ₛ (usedBs : List (BitVec 8)) (B_used : SepProp),
          ⌜usedBs.length = 104 * C.oldChs.length ∧
            (∀ dst : BitVec 64, dst.toNat + 104 * C.oldChs.length ≤ 2 ^ 64 →
              (ptsTo dst .full usedBs ∗ B_used ⊢ ProtoChainSliceOwn m.Block dst .full C.oldChs))⌝ ∗
          B_used ∗
          (if rcCap = 0 then emp else ptsTo rcBuf .full usedBs ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
            m.Block rcBuf (104 * rcCap)) := by
      by_cases hcz : rcCap = 0
      · have hold_nil : C.oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hcz; simp only [↓reduceIte]; ipm enter as _
        ipm goal exists [], emp
        ipm goal split; · exact ⟨by simp [hold_nil], fun dst _ => by
          rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
        ipm frame
      · simp only [hcz, ↓reduceIte]; ipm enter as [hsl, hun, hblk]
        ipm have ⟨usedBs, B_used, [pure huP, husedBs, hB_used]⟩ consuming hsl by
          (ireloc_protoChainSlice m.Block C.oldChs (by omega) rcBuf)
        ipm goal exists usedBs, B_used; ipm goal split; · exact huP
        ipm have hun' consuming hun by (by
          rw [← huP.1, show 104 * (rcCap - C.oldChs.length) = 104 * rcCap - usedBs.length by omega] :
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * C.oldChs.length)) (104 * (rcCap - C.oldChs.length)) = _)
        ipm frame
    ipm have ⟨usedBs, B_used, [pure huP, hB_used, hrcBack']⟩ consuming H1 by hprep
    rcases huP with ⟨husedLen, hpack_used⟩
    have hGr := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 36 4 1 0
      (tdSymAddr_abi_sym 36 (E.pext.grow_one_chain_ok (ab 0 + 56#64) rcBuf rcCap usedBs pa3 sa3 (by have := C.hrcs_lt5; omega)))
      (by dsimp only [rawVecGrowOneSpec, tdMcs]; omega)
    ipm goal apply by (td_call_gpr0_bupd hGr.1 hGr.2 (xs := [ab 0 + 56#64]) rfl rfl)
    ipm goal split left [hrcCap, hrcBuf', hrcBack', hheap]
    · dsimp only [tdRegsOfGprs, rawVecGrowOneSpec, ptsToU64]
      ipm update intro; ipm goal split
      · have := C.hrcs_lt5
        exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 56) (len := 16) (by omega),
          by decide, by omega, by omega, by omega, by omega⟩
      rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64)]; ipm frame
    dsimp only [tdRegsOfGprs, rawVecGrowOneSpec]
    ipm intro ⟨newCap, newBufG, pa4, sa4, [pure hgp, hcapG, hbufG, husedG, hunG, hblkG, hheap]⟩
    rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
    v5_ipm_do dsimp only [wpOps]; prog_term
    ipm have hbufG' consuming hbufG by (by rw [ab_add (ab 0) (a := 56) (b := 8) (c := 64)]; exact Entails.rfl :
      ptsToU64 (ab 0 + 56#64 + 8#64) .full newBufG ⊢ ptsToU64 (ab 0 + 64#64) .full newBufG)
    ipm have hslG consuming [husedG, hB_used] by (hpack_used newBufG (by omega))
    ipm have hunG' consuming hunG by (by
      rw [husedLen, show 104 * newCap - 104 * C.oldChs.length = 104 * (newCap - C.oldChs.length) by omega] :
      ptsToUninit (newBufG + BitVec.ofNat 64 usedBs.length) (104 * newCap - usedBs.length) = _)
    ipm goal apply by (td_blk72_to_24_ok E ab retPost tailPost hab C hrk2_len newBuf serPtr newBufG newCap pa4 sa4
      hserNz hnb_nz hnb_bnd (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd')
    dsimp only [ptsToU32, ptsToU64]; ipm frame
    ipm intro [hout, hheap]
    ipm have hk24' from hyp hk24 with [val pa4, val sa4, proof (show pa2 - (pops.callPhys + mallocPhysCost 32) ≤ pa4 ∧
      sa2 - (pops.callSlots + mallocSlotsCost 32) ≤ sa4 from ⟨by omega, by omega⟩)]
    ipm goal apply hyp hk24'; ipm frame

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk45_to_24_ok (sretPtr statePtr smPtr nextPtr : BitVec 64)
    (msgType32 : BitVec 64) (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (sm : SignalMessage) (rk1 rk2 : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (tape : List (BitVec 8)) (pa sa : Nat)
    (h32 : (tape.take 32).length = 32) (hrcs_lt5 : tr.ratchet.receiverChains.length < 5)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hcc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk))
    (hevict : pops.dhRatchetEvict = true)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa) :
    let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
    let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let C : Td2bCtx := { msgType32 := msgType32.truncate 32, smPtr, sretPtr, statePtr, tr, sm,
                         newPub, newPriv, rk2, sendCk, recvCk, prevCtr, hrcs_lt5 }
    (ctx ∗ ptsToUninit (ab 0) 32 ∗ TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗
      ptsToUninit (ab 0 + 472#64) 936 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      (∀ₛ (rs' : RatchetState) (pa4 sa4 : Nat),
        ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
          rs' = C.rs' ∧
          pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
          sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (td2bOut24 m ab C ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ m.Heap pa4 sa4) -∗
        td2bWp24 pl ctx m pops ab retPost tailPost C)) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 45
      [.int .w64 sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 statePtr,
       .int .w64 smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 msgType32,
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 56#64)] := by
  intro newPriv newPub prevCtr C
  ipm enter as [pers hctx, hu0_32, hmid, hu472, hsmPk, hcoins, hheap, hk24]
  ipm goal apply by (td_blk45_to_52_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr nextPtr
    dqSm dqTape tr oldSc rk1 recvCk rk2 sendCk sm tape pa sa h32 (by omega) (by omega) hcc2)
  ipm frame
  ipm intro pure pa1, pure sa1, pure hpa1, [hu0_28, hmt, hmid2, hu472', h976, h992, h996, hu1012,
    hnp, hns, h1088, hu1104, h1216, h1232, hu1248, hsmPk, hcoinsNext, hheap]
  rcases hpa1 with ⟨hpa1, hsa1, hrk2_len⟩
  ipm goal apply by (td_blk52_to_70_ok E ab retPost tailPost hab C hrk2_len dqSm oldSc pa1 sa1 rfl (by omega) (by omega))
  dsimp only [C, Td2bCtx.rckT16, Td2bCtx.rckD20, Td2bCtx.rckMid4]; ipm frame
  ipm intro pure newBuf, pure serPtr, pure hbufP, [h0ser, h8nb, h16sck, hu20, hrcs, htrMid, hu320,
    hu400, hu432, hu472'', hck976, hu1012', hkeys, hnbBs, hnbBlk, hserBs, hserBlk, hsmPk, hheap]
  rcases hbufP with ⟨hserNz, hnb_nz, hnb_bnd⟩
  ipm goal apply by (td_blk70_to_24_ok E ab retPost tailPost hab C hrk2_len newBuf serPtr
    (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)
    hserNz hnb_nz hnb_bnd (by omega) (by omega))
  ipm frame
  ipm intro pure pa4, pure sa4, pure hpa4, [hout, hheap]
  have heval : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (C.rs', recvCk) := by
    unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only; rw [dite_eq_left h32]
    dsimp only [C, Td2bCtx.rs', Td2bCtx.newRcs, Td2bCtx.appendedRcs, Td2bCtx.newRc, newPub, newPriv, prevCtr]
    rw [hcc2]; simp only [hevict, ↓reduceIte]
  ipm have hk24' from hyp hk24 with [val C.rs', val pa4, val sa4,
    proof (show evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (C.rs', recvCk) ∧
      C.rs' = C.rs' ∧ pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
      sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4 from
      ⟨heval, rfl, by omega, by omega⟩)]
  ipm goal apply hyp hk24'; ipm frame

/-! ### Stage 3 & 4 (`B24 → B25 → B35 → B36 → B37 → B38 → B39 → B55`) -/

private structure Td34Ctx (pops : CliProtocolModelOps) where
  msgType32 : BitVec 64
  smPtr : BitVec 64
  sretPtr : BitVec 64
  statePtr : BitVec 64
  receiverPtr : BitVec 64
  senderPtr : BitVec 64
  dqS : Dfrac
  dqR : Dfrac
  dqSm : Dfrac
  sm : SignalMessage
  smAddrs : Option (List (BitVec 8))
  smPad : List (BitVec 8)
  senderName : List (BitVec 8)
  senderDev32 : BitVec 32
  recipientName : List (BitVec 8)
  recipientDev32 : BitVec 32
  hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64
  hsender_nz : senderPtr ≠ 0#64
  hsm_nz : smPtr ≠ 0#64
  hsm_al : smPtr.toNat % 8 = 0
  hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64
  hsmPad : smPad.length = 7
  hsm_ser_lo : 8 ≤ sm.serialized.length
  hsm_ser_hi : sm.serialized.length < 2 ^ 58
  hsm_addrs : smAddrs = sm.addresses
  hsm_pqr : sm.pqRatchet.length ≤ 2097152
  hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true
  hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true
  hvm : pops.allowSignalMsgVerifyMac

private abbrev Td34Ctx.serAddrs {pops : CliProtocolModelOps} (C : Td34Ctx pops) : Option (List (BitVec 8)) :=
  serializeProtocolAddresses uuidTryParse C.senderName C.senderDev32 C.recipientName C.recipientDev32

private structure MkgPack (ab : AllocaId → BitVec 64) where
  mkgPtr : BitVec 64
  mkg : MessageKeyGenerator
  mkgCap : Nat
  pad4 : List (BitVec 8)
  tail52 : List (BitVec 8)
  q0 : List (BitVec 8)
  q1 : List (BitVec 8)
  q2 : List (BitVec 8)
  q3 : List (BitVec 8)
  hmkg_seed_lt : mkg.seed.length < 2 ^ 61
  hp4 : pad4.length = 4
  ht52 : tail52.length = 52
  hmkg_le : mkg.seed.length ≤ mkgCap
  hmkg_63 : mkgCap < 2 ^ 63
  hmkg_nz : mkgPtr ≠ 0#64
  hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64
  hq0 : q0.length = 16
  hq1 : q1.length = 16
  hq2 : q2.length = 16
  hq3 : q3.length = 16
  hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0)
  hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
    ptsToU32 (ab 0 + 432#64) .full mkg.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
    (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
     ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3)

private abbrev td34TrParts {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) : SepProp :=
  RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗
  RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
  IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey

private abbrev td34MkgSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (M : MkgPack ab) : SepProp :=
  ptsTo (ab 0 + 1104#64) .full M.q0 ∗ ptsTo (ab 0 + 1120#64) .full M.q1 ∗
  ptsTo (ab 0 + 1136#64) .full M.q2 ∗ ptsTo (ab 0 + 1152#64) .full M.q3 ∗
  ptsToUninit (ab 0 + 1168#64) 112 ∗
  (if M.mkgCap = 0 then emp else ptsTo M.mkgPtr .full M.mkg.seed ∗
    ptsToUninit (M.mkgPtr + BitVec.ofNat 64 M.mkg.seed.length) (M.mkgCap - M.mkg.seed.length) ∗
    m.Block M.mkgPtr M.mkgCap)

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk24_to_25_ok (C : Td34Ctx pops)
    (ck : ChainKey) (pa sa : Nat) (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    let ckb := keyToBytes32 ck.key
    let rckT16 := ckb.take 16
    let rckMid4 := word32OfBytesLE ((ckb.drop 16).take 4) 0
    let rckD20 := ckb.drop 20 ++ leBytes32 ck.index
    (ctx ∗ (|==> ptsToUninit (ab 0) 32) ∗
      ptsToU64 (ab 0 + 32#64) .full C.receiverPtr ∗
      ptsToU32 (ab 0 + 40#64) .full C.sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsToU64 (ab 0 + 48#64) .full C.senderPtr ∗
      ptsToUninit (ab 0 + 320#64) 368 ∗
      ptsTo (ab 0 + 688#64) .full rckD20 ∗ ptsTo (ab 0 + 704#64) .full rckT16 ∗
      (|==> ptsToUninit (ab 0 + 720#64) 688) ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗ m.Heap pa sa ∗
      (∀ₛ (pa1 sa1 : Nat) (fmtBytes : List (BitVec 8)),
        ⌜pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
        (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full C.receiverPtr ∗
          ptsToU32 (ab 0 + 40#64) .full C.sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
          ptsToU64 (ab 0 + 48#64) .full C.senderPtr ∗
          ptsToUninit (ab 0 + 320#64) 400 ∗ ChainKeyAt (ab 0 + 720#64) .full ck ∗
          ptsToUninit (ab 0 + 756#64) 220 ∗ RustVecU8Own m.Block (ab 0 + 976#64) .full fmtBytes ∗
          ptsToUninit (ab 0 + 1000#64) 408 ∗
          ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗ m.Heap pa1 sa1) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 25
          [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
           .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 C.msgType32,
           .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 24
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 C.msgType32,
       .int .w64 (BitVec.zeroExtend 64 rckMid4), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 704#64)] := by
  intro ckb rckT16 rckMid4 rckD20
  ipm enter as [pers hctx, hu0_32b, hrecv, hcnt, hu44, hsender, hu320, h688, h704, hu720b, hsAddr, hheap, hk25]
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : rckT16.length = 16 := by simp [rckT16, hckb32]
  have hck_d20 : rckD20.length = 16 := by simp [rckD20, hckb32, leBytes32]
  -- Enter B24, step pure ops 0..1 to expose op 2 (Op.load), unwrap both |==> uninits!
  v5_ipm_do prog_enter; prog_pure_n 2
  ipm update hu0_32 from hyp hu0_32b
  ipm update hu720 from hyp hu720b
  -- Split hu720 (688B) for stores in B24: 720(16), 736(4), 740(16), 756(220), 976(8), 984(8), 992(8), 1000(24), 1024(8), 1032(8), 1040(8), 1048(360)
  ipm have [hu720a, r736] consuming hu720 by u_split_ab (p := ab 0) (off := 720) (k := 688) (m := 16) (n := 672) (off2 := 736)
  ipm have [hu736, r740] consuming r736 by u_split_ab (p := ab 0) (off := 736) (k := 672) (m := 4) (n := 668) (off2 := 740)
  ipm have [hu740, r756] consuming r740 by u_split_ab (p := ab 0) (off := 740) (k := 668) (m := 16) (n := 652) (off2 := 756)
  ipm have [hu756, r976] consuming r756 by u_split_ab (p := ab 0) (off := 756) (k := 652) (m := 220) (n := 432) (off2 := 976)
  ipm have [hu976, r984] consuming r976 by u_split_ab (p := ab 0) (off := 976) (k := 432) (m := 8) (n := 424) (off2 := 984)
  ipm have [hu984, r992] consuming r984 by u_split_ab (p := ab 0) (off := 984) (k := 424) (m := 8) (n := 416) (off2 := 992)
  ipm have [hu992, r1000] consuming r992 by u_split_ab (p := ab 0) (off := 992) (k := 416) (m := 8) (n := 408) (off2 := 1000)
  ipm have [hu1000, r1024] consuming r1000 by u_split_ab (p := ab 0) (off := 1000) (k := 408) (m := 24) (n := 384) (off2 := 1024)
  ipm have [hu1024, r1032] consuming r1024 by u_split_ab (p := ab 0) (off := 1024) (k := 384) (m := 8) (n := 376) (off2 := 1032)
  ipm have [hu1032, r1040] consuming r1032 by u_split_ab (p := ab 0) (off := 1032) (k := 376) (m := 8) (n := 368) (off2 := 1040)
  ipm have [hu1040, hu1048] consuming r1040 by u_split_ab (p := ab 0) (off := 1040) (k := 368) (m := 8) (n := 360) (off2 := 1048)
  -- Prepare w128 loads at ab0+688 and ab0+704, step ops 2..39 up to call 9 6 (ProtocolAddress::fmt)
  ipm have h688' consuming h688 by (by rw [leBytes128_word128_exact hck_d20]; exact Entails.rfl :
    ptsTo (ab 0 + 688#64) .full rckD20 ⊢ ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE rckD20 0)))
  ipm have h704' consuming h704 by (by rw [leBytes128_word128_exact hck_t16]; exact Entails.rfl :
    ptsTo (ab 0 + 704#64) .full rckT16 ⊢ ptsTo (ab 0 + 704#64) .full (leBytes128 (word128OfBytesLE rckT16 0)))
  dsimp only [ptsToU64]
  v5_ipm_do prog_steps_block
  -- Reclaim h688', h704' into hu320_400; pack ChainKeyAt at ab0+720; call 9 6 (ProtocolAddress::fmt)
  have hre320 : (ptsToUninit (ab 0 + 320#64) 368 ∗
      ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE rckD20 0)) ∗
      ptsTo (ab 0 + 704#64) .full (leBytes128 (word128OfBytesLE rckT16 0))) ⊢
      |==> ptsToUninit (ab 0 + 320#64) 400 := by
    rw [leBytes128_word128_exact hck_d20, leBytes128_word128_exact hck_t16]
    ipm enter as [u, p1, p2]
    ipm update u1 consuming p1 by ptsTo_to_uninit
    ipm update u2 consuming p2 by ptsTo_to_uninit
    rw [hck_d20, hck_t16]
    ipm have a1 consuming [u, u1] by u_merge_ab (p := ab 0) (off := 320) (m := 368) (n := 16) (k := 384) (off2 := 688)
    ipm have a2 consuming [a1, u2] by u_merge_ab (p := ab 0) (off := 320) (m := 384) (n := 16) (k := 400) (off2 := 704)
    ipm update intro; ipm goal exact a2
  ipm goal apply by (td_cut_ent hre320); ipm frame; ipm intro hb320; ipm update hu320_400 from hyp hb320
  have hpack_ck720 : (ptsTo (ab 0 + 720#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE rckT16 0))) ∗
      ptsTo (ab 0 + 736#64) .full (Val.encodeLE .w32 (.int .w32 rckMid4)) ∗
      ptsTo (ab 0 + 740#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE rckD20 0)))) ⊢
      ChainKeyAt (ab 0 + 720#64) .full ck := by
    change (ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes32 _) ∗ ptsTo _ _ (leBytes128 _)) ⊢ _
    rw [leBytes128_word128_exact hck_t16, leBytes128_word128_exact hck_d20,
        ← ab_add (ab 0) (a := 720) (b := 16) (c := 736), ← ab_add (ab 0) (a := 720) (b := 20) (c := 740),
        ← sepConj_assoc]
    exact pack_ck36_at (ab 0 + 720#64) ck (ab0_off_bound hab (off := 720) (len := 36) (by omega))
  ipm goal apply by (td_cut_ent hpack_ck720); ipm frame; ipm intro hck720
  have hFmt := td_ext_gpr (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 9 6 2 1
    (tdSymAddr_abi_sym 9 (E.hfmt_ok C.senderPtr (ab 0 + 1024#64) (ab 0 + 976#64)
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) C.dqS C.senderName C.senderDev32 pa sa))
    (by dsimp only [protocolAddressFmtSpec, tdMcs]; omega)
  have hfmtArgs : (ptsTo (ab 0 + 976#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
      ptsTo (ab 0 + 984#64) .full (leBytes64 1#64) ∗
      ptsTo (ab 0 + 992#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
      ptsTo (ab 0 + 1024#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 976#64))) ∗
      ptsTo (ab 0 + 1032#64) .full (Val.encodeLE .w64 (.int .w64
        ((progArch arm64V4Arch .erased tdProg (tdEnvCtx pl ctx m pops) tdCallCfg (fun o _ => onExit o)).symAddr
          (tdEnvCtx pl ctx m pops) 8))) ∗
      ptsTo (ab 0 + 1040#64) .full (Val.encodeLE .w64 (.int .w64 1610612768#64))) ⊢
      (ptsToU64 (ab 0 + 976#64) .full 0#64 ∗ ptsToU64 (ab 0 + 976#64 + 8#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 976#64 + 16#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 1024#64) .full (ab 0 + 976#64) ∗
        ptsToU64 (ab 0 + 1024#64 + 8#64) .full (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) ∗
        ptsToU64 (ab 0 + 1024#64 + 16#64) .full 0x60000020#64) := by
    change (ptsTo _ _ (leBytes64 _) ∗ _ ∗ ptsTo _ _ (leBytes64 _) ∗ ptsTo _ _ (leBytes64 _) ∗
        ptsTo _ _ (leBytes64 (tdSymAddr pl 8)) ∗ ptsTo _ _ (leBytes64 0x60000020#64)) ⊢ _
    rw [tdSymAddr_8, ab_add (ab 0) (a := 976) (b := 8) (c := 984),
        ab_add (ab 0) (a := 976) (b := 16) (c := 992),
        ab_add (ab 0) (a := 1024) (b := 8) (c := 1032),
        ab_add (ab 0) (a := 1024) (b := 16) (c := 1040)]
    dsimp only [ptsToU64]; exact Entails.rfl
  ipm goal apply by (td_cut_ent hfmtArgs); ipm frame; ipm intro [hf0, hf1, hf2, hg0, hg1, hg2]
  ipm goal apply by (td_call_gpr1_bupd hFmt.1 hFmt.2 (xs := [C.senderPtr, ab 0 + 1024#64]) rfl rfl)
  ipm goal split left [hsAddr, hf0, hf1, hf2, hg0, hg1, hg2, hheap]
  · dsimp only [tdRegsOfGprs, protocolAddressFmtSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1024) (len := 24) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 976) (len := 24) (by omega),
        Or.inr rfl, serviceIdParse_length_le_1048576 C.hsnd_sid, by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfGprs, protocolAddressFmtSpec]
  ipm intro pure rfmt, ⟨pa1, sa1, fmtBytes, [pure hfmtP, hsAddr, hu1024_24, hfmtVec, hheap]⟩
  -- Step ops 41..43, branch false (rfmt.truncate 32 == 0) → B25
  v5_ipm_do prog_steps_block
  have hfmtBr : (rfmt.truncate 32 != 0#32) = false := by rw [hfmtP.1]; rfl
  v5_ipm_do simp only [hfmtBr, Bool.false_eq_true, ↓reduceIte]
  ipm have hu1000_48 consuming [hu1000, hu1024_24] by u_merge_ab (p := ab 0) (off := 1000) (m := 24) (n := 24) (k := 48) (off2 := 1024)
  ipm have hu1000_408 consuming [hu1000_48, hu1048] by u_merge_ab (p := ab 0) (off := 1000) (m := 48) (n := 360) (k := 408) (off2 := 1048)
  ipm have hk25' from hyp hk25 with [val pa1, val sa1, val fmtBytes,
    proof (show pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1 from ⟨hfmtP.2.1, hfmtP.2.2⟩)]
  ipm goal apply hyp hk25'; ipm frame

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk25_to_35_ok (C : Td34Ctx pops) (tr : TripleRatchet (List (BitVec 8)))
    (ck : ChainKey) (msgType : MessageType) (fmtBytes : List (BitVec 8)) (pa1 sa1 : Nat)
    (mkg : MessageKeyGenerator) (rs2 : RatchetState)
    (hmt : C.msgType32.truncate 8 = messageTypeByte msgType)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hcmk_ok : pops.allowConsumeMk) (hcmk_dom : pops.consumeMkDom C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa1 : pops.consumeMkPhys ≤ pa1) (hsa1 : pops.consumeMkSlots ≤ sa1)
    (hcmk : pops.consumeMkEval F C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet = (.ok mkg, rs2)) :
    (ctx ∗ ptsToUninit (ab 0) 32 ∗
      ptsToU32 (ab 0 + 40#64) .full C.sm.counter ∗
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
      ptsToUninit (ab 0 + 320#64) 400 ∗ ChainKeyAt (ab 0 + 720#64) .full ck ∗
      RustVecU8Own m.Block (ab 0 + 976#64) .full fmtBytes ∗
      PublicKeyAt (C.smPtr + 0x38#64) C.dqSm C.sm.senderRatchetKey ∗ m.Heap pa1 sa1 ∗
      (∀ₛ (pa2 sa2 fmtCap : Nat) (fmtPtr : BitVec 64) (pad4 tail52 : List (BitVec 8)),
        ⌜pa1 - pops.consumeMkPhys ≤ pa2 ∧ sa1 - pops.consumeMkSlots ≤ sa2 ∧
          mkg.seed.length < 2 ^ 61 ∧ pad4.length = 4 ∧ tail52.length = 52 ∧
          fmtBytes.length ≤ fmtCap ∧ fmtCap < 2 ^ 63 ∧ fmtPtr ≠ 0#64⌝ -∗
        (ptsToUninit (ab 0) 28 ∗ ptsToU32 (ab 0 + 28#64) .full (C.msgType32.truncate 32) ∗
          ptsToU32 (ab 0 + 40#64) .full C.sm.counter ∗
          td34TrParts m ab tr rs2 ∗ ptsToUninit (ab 0 + 320#64) 80 ∗
          ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗ ptsTo (ab 0 + 404#64) .full pad4 ∗
          RustVecU8Own m.Block (ab 0 + 408#64) .full mkg.seed ∗
          ptsTo (ab 0 + 432#64) .full (leBytes32 mkg.counter) ∗ ptsTo (ab 0 + 436#64) .full tail52 ∗
          ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
          ptsToU64 (ab 0 + 976#64) .full (BitVec.ofNat 64 fmtCap) ∗
          ptsToU64 (ab 0 + 984#64) .full fmtPtr ∗
          ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
          ptsTo fmtPtr .full fmtBytes ∗
          (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
            m.Block fmtPtr fmtCap) ∗
          PublicKeyAt (C.smPtr + 0x38#64) C.dqSm C.sm.senderRatchetKey ∗ m.Heap pa2 sa2) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 35
          [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
           .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
           .int .w64 (BitVec.ofNat 64 fmtCap), .int .w64 (ab 0 + 1408#64),
           .int .w64 (ab 0 + 400#64), .int .w64 fmtPtr])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 25
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 C.msgType32,
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  cases hcmk_e : pops.consumeMkEval F C.sm.senderRatchetKey ck C.sm.counter msgType tr.ratchet with
  | mk mkRes rs2' =>
  rw [hcmk_e] at hcmk; rcases Prod.mk.inj hcmk with ⟨rfl, rfl⟩
  ipm enter as [pers hctx, hu0_32, hcnt, htr, hu320, hck, hfmt, hsmPk, hheap, hk35]
  -- Unpack RustVecU8Own fmtBytes at ab0+976 and TripleRatchetOwn at ab0+56 (without unfolding inside hk35!)
  ipm have ⟨fmtCap, fmtPtr, [pure hfmtP, h976, h984, h992, hfmtBack]⟩ consuming hfmt by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl :
      RustVecU8Own m.Block (ab 0 + 976#64) .full fmtBytes ⊢ _)
  rcases hfmtP with ⟨_, hfmt_le, hfmt_63, hfmt_nz, _⟩
  ipm have h984' consuming h984 by (by rw [ab_add (ab 0) (a := 976) (b := 8) (c := 984)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 976#64 + 8#64) .full fmtPtr ⊢ ptsToU64 (ab 0 + 984#64) .full fmtPtr)
  ipm have h992' consuming h992 by (by rw [ab_add (ab 0) (a := 976) (b := 16) (c := 992)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 976#64 + 16#64) .full (BitVec.ofNat 64 fmtBytes.length) ⊢
      ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 fmtBytes.length))
  ipm have [hfmtBs, hfmtRest] consuming hfmtBack by (vecBacking_full.trans (vec_backing_split_ptsTo hfmt_le))
  ipm have [hu0_28, hu28_4] consuming hu0_32 by u_split (p := ab 0) (k := 32) (m := 28) (n := 4)
  ipm have [hu320_80, r400] consuming hu320 by u_split_ab (p := ab 0) (off := 320) (k := 400) (m := 80) (n := 320) (off2 := 400)
  ipm have [hu400_88, hu488_232] consuming r400 by u_split_ab (p := ab 0) (off := 400) (k := 320) (m := 88) (n := 232) (off2 := 488)
  ipm have [pure _htrB, hrs, hpqr, hlik, hrik] consuming htr by
    (by dsimp only [TripleRatchetOwn]; exact Entails.rfl :
      TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ⊢ _)
  ipm have hpqr' consuming hpqr by (by rw [ab_add (ab 0) (a := 56) (b := 176) (c := 232)]; exact Entails.rfl :
    RustVecU8Own m.Block (ab 0 + 56#64 + 176#64) .full tr.pqrState ⊢ RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState)
  ipm have hlik' consuming hlik by (by rw [ab_add (ab 0) (a := 56) (b := 200) (c := 256)]; exact Entails.rfl :
    IdentityKeyAt (ab 0 + 56#64 + 200#64) .full tr.localIdentityKey ⊢ IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey)
  ipm have hrik' consuming hrik by (by rw [ab_add (ab 0) (a := 56) (b := 232) (c := 288)]; exact Entails.rfl :
    IdentityKeyAt (ab 0 + 56#64 + 232#64) .full tr.remoteIdentityKey ⊢ IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey)
  ipm have hcnt' consuming hcnt by (by dsimp only [ptsToU32]; exact Entails.rfl :
    ptsToU32 (ab 0 + 40#64) .full C.sm.counter ⊢ ptsTo (ab 0 + 40#64) .full (leBytes32 C.sm.counter))
  ipm have h976' consuming h976 by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 976#64) .full (BitVec.ofNat 64 fmtCap) ⊢ ptsTo (ab 0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)))
  ipm have h984'' consuming h984' by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 984#64) .full fmtPtr ⊢ ptsTo (ab 0 + 984#64) .full (leBytes64 fmtPtr))
  ipm have h992'' consuming h992' by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 fmtBytes.length) ⊢ ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)))
  -- Step B25 ops 0..22 up to call 10 7 (consume_message_key)
  v5_ipm_do prog_enter; prog_steps_block
  ipm ctx rename H to h28_mt
  have hCmk := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 10 7 7
    (tdSymAddr_abi_sym 10 (E.pext.ratchet_consume_mk_ok hcmk_ok (ab 0 + 400#64) (ab 0 + 56#64) (C.smPtr + 0x38#64)
      (ab 0 + 720#64) fmtPtr C.dqSm .full .full tr.ratchet C.sm.senderRatchetKey ck C.sm.counter
      msgType fmtBytes pa1 sa1))
    (by dsimp only [ratchetConsumeMessageKeySpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hCmk.1 hCmk.2 (sretPtr := ab 0 + 400#64)
    (xs := [ab 0 + 56#64, C.smPtr + 0x38#64, ab 0 + 720#64, BitVec.zeroExtend 64 C.sm.counter,
      BitVec.zeroExtend 64 (C.msgType32.truncate 32), fmtPtr, BitVec.ofNat 64 fmtBytes.length]) rfl rfl)
  ipm goal split left [hu400_88, hrs, hsmPk, hck, hfmtBs, hheap]
  · dsimp only [tdRegsOfSret, ratchetConsumeMessageKeySpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, rfl, by simp, by rw [← hmt]; bv_omega, rfl, rfl,
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 88) (by omega),
        by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
    rw [hcmk_e]; simp only [reduceCtorEq, ↓reduceIte, sepConj_emp]; ipm frame
  dsimp only [tdRegsOfSret, ratchetConsumeMessageKeySpec]
  simp only [hcmk_e, reduceCtorEq, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
  ipm intro ⟨pa2, sa2, [pure hp2, ⟨pad4, tail52, [pure hresP, h400t, h404p, hmkgVec, h432c, h436p]⟩,
    hrs2, hsmPk, hu720_36, hfmtBs, hheap]⟩
  have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk_e
  ipm have h400t' consuming h400t by (by dsimp only [ptsToU32]; exact Entails.rfl :
    ptsToU32 (ab 0 + 400#64) .full 1#32 ⊢ ptsTo (ab 0 + 400#64) .full (leBytes32 1#32))
  ipm have h404p' consuming h404p by (by rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404)]; exact Entails.rfl :
    ptsTo (ab 0 + 400#64 + 4#64) .full pad4 ⊢ ptsTo (ab 0 + 404#64) .full pad4)
  ipm have hmkgVec' consuming hmkgVec by (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408)]; exact Entails.rfl :
    RustVecU8Own m.Block (ab 0 + 400#64 + 8#64) .full mkg.seed ⊢ RustVecU8Own m.Block (ab 0 + 408#64) .full mkg.seed)
  ipm have h432c' consuming h432c by (by rw [ab_add (ab 0) (a := 400) (b := 32) (c := 432)]; dsimp only [ptsToU32]; exact Entails.rfl :
    ptsToU32 (ab 0 + 400#64 + 32#64) .full mkg.counter ⊢ ptsTo (ab 0 + 432#64) .full (leBytes32 mkg.counter))
  ipm have h436p' consuming h436p by (by rw [ab_add (ab 0) (a := 400) (b := 36) (c := 436)]; exact Entails.rfl :
    ptsTo (ab 0 + 400#64 + 36#64) .full tail52 ⊢ ptsTo (ab 0 + 436#64) .full tail52)
  ipm have h28_mt' consuming h28_mt by (by change ptsTo _ _ (leBytes32 _) ⊢ _; exact Entails.rfl :
    ptsTo (ab 0 + 28#64) .full (Val.encodeLE .w32 (.int .w32 (C.msgType32.truncate 32))) ⊢
      ptsTo (ab 0 + 28#64) .full (leBytes32 (C.msgType32.truncate 32)))
  -- Step B25 ops 24..28 (load tag=1, check 1 != 2 → true, ground!) → B35
  v5_ipm_do prog_steps_block
  have hdec1 : Val.decodeLE MemW.w32 (List.take 4 (List.drop 0 (leBytes32 1#32))) = Val.int W.w32 1#32 := by decide
  v5_ipm_do simp only [hdec1, ↓reduceDIte, show (1#32 != 2#32) = true by decide, ↓reduceIte,
    show BitVec.zeroExtend W.w64.bits 1#32 = 1#64 by decide]
  ipm have hk35' from hyp hk35 with [val pa2, val sa2, val fmtCap, val fmtPtr, val pad4, val tail52,
    proof (show pa1 - pops.consumeMkPhys ≤ pa2 ∧ sa1 - pops.consumeMkSlots ≤ sa2 ∧
      mkg.seed.length < 2 ^ 61 ∧ pad4.length = 4 ∧ tail52.length = 52 ∧
      fmtBytes.length ≤ fmtCap ∧ fmtCap < 2 ^ 63 ∧ fmtPtr ≠ 0#64 from
      ⟨hp2.1, hp2.2, hmkg_seed_lt, hresP.2.2.1, hresP.2.2.2, hfmt_le, hfmt_63, hfmt_nz⟩)]
  ipm goal apply hyp hk35'; dsimp only [td34TrParts, ptsToU64, ptsToU32]; ipm frame

include E in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk35_to_37_ok (C : Td34Ctx pops) (fmtPtr : BitVec 64)
    (mkg : MessageKeyGenerator) (fmtBytes pad4 tail52 : List (BitVec 8)) (fmtCap pa2 sa2 : Nat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61) (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU32 (ab 0 + 40#64) .full C.sm.counter ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
      ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗ ptsTo (ab 0 + 404#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 408#64) .full mkg.seed ∗
      ptsTo (ab 0 + 432#64) .full (leBytes32 mkg.counter) ∗ ptsTo (ab 0 + 436#64) .full tail52 ∗
      ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗ ptsToUninit (ab 0 + 756#64) 220 ∗
      ptsToU64 (ab 0 + 976#64) .full (BitVec.ofNat 64 fmtCap) ∗
      ptsToU64 (ab 0 + 984#64) .full fmtPtr ∗
      ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
      ptsToUninit (ab 0 + 1000#64) 408 ∗ ptsTo fmtPtr .full fmtBytes ∗
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
        m.Block fmtPtr fmtCap) ∗ m.Heap pa2 sa2 ∗
      (∀ₛ (M : MkgPack ab), ⌜M.mkg = mkg ∧ M.pad4 = pad4⌝ -∗
        (ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 0 + 16#64) .full M.mkgPtr ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 M.mkgCap) ∗
          (|==> ptsToUninit (ab 0 + 320#64) 784) ∗ td34MkgSlots m ab M ∗
          (|==> (ptsToUninit (ab 0 + 1280#64) 48 ∗ ptsToUninit (ab 0 + 1328#64) 80)) ∗ m.Heap pa2 sa2) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 37
          [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
           .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
           .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
           .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 35
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
       .int .w64 (BitVec.ofNat 64 fmtCap), .int .w64 (ab 0 + 1408#64),
       .int .w64 (ab 0 + 400#64), .int .w64 fmtPtr] := by
  ipm enter as [pers hctx, hu0_28, hcnt, hu44, hu320_80, h400t, h404p, hmkgVec, h432c, h436p,
    hu488, hu720, hu756, h976, h984, h992, hu1000, hfmtBs, hfmtRest, hheap, hk37]
  -- Unpack RustVecU8Own mkg.seed at ab0+408 and construct MkgPack
  dsimp only [RustVecU8Own]
  ipm have ⟨mkgCap, mkgPtr, [pure hmkgP, h408, h416, h424, hmkgBack]⟩ from hyp hmkgVec
  rcases hmkgP with ⟨_, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  ipm have hmkgBack' consuming hmkgBack by vecBacking_full
  ipm have h416' consuming h416 by (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 408#64 + 8#64) .full mkgPtr ⊢ ptsToU64 (ab 0 + 416#64) .full mkgPtr)
  ipm have h424' consuming h424 by (by rw [ab_add (ab 0) (a := 408) (b := 16) (c := 424)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 408#64 + 16#64) .full (BitVec.ofNat 64 mkg.seed.length) ⊢
      ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mkg.seed.length))
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16; let q2 := (tail52.drop 20).take 16; let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 432#64) .full mkg.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
      (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
       ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3) := by
    dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
    rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
        ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
    rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
        ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
  have hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 = ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
  let M : MkgPack ab :=
    { mkgPtr, mkg, mkgCap, pad4, tail52, q0, q1, q2, q3, hmkg_seed_lt, hp4, ht52,
      hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd := fun _ => hmkg_bnd, hq0, hq1, hq2, hq3, hp4_eq, hsp_mkg64 }
  ipm have [hq0s, hq1s, hq2s, hq3s] consuming [h424', h432c, h436p] by
    (hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full _ ∗ ptsTo (ab 0 + 432#64) .full _ ∗ _) = _)
  ipm have h404p' consuming h404p by hp4_eq
  -- Enter B35, step pure op 0 to expose op 1 (Op.load), reclaim hcnt (ab0+40..44) + merge with hu44 → hu40_8!
  v5_ipm_do prog_enter; prog_pure
  ipm update r40 consuming hcnt by ptsToU32_to_uninit
  ipm have hu40_8 consuming [r40, hu44] by u_merge_ab (p := ab 0) (off := 40) (m := 4) (n := 4) (k := 8) (off2 := 44)
  -- Split hu0_28 (16+8+4) and hu1000 (104+16+16+16+16+112+16+16+96)
  ipm have [hu0_16, r16] consuming hu0_28 by u_split (p := ab 0) (k := 28) (m := 16) (n := 12)
  ipm have [hu16_8, hu24_4] consuming r16 by u_split_ab (p := ab 0) (off := 16) (k := 12) (m := 8) (n := 4) (off2 := 24)
  ipm have [hu1000_104, r1104] consuming hu1000 by u_split_ab (p := ab 0) (off := 1000) (k := 408) (m := 104) (n := 304) (off2 := 1104)
  ipm have [hu1104, r1120] consuming r1104 by u_split_ab (p := ab 0) (off := 1104) (k := 304) (m := 16) (n := 288) (off2 := 1120)
  ipm have [hu1120, r1136] consuming r1120 by u_split_ab (p := ab 0) (off := 1120) (k := 288) (m := 16) (n := 272) (off2 := 1136)
  ipm have [hu1136, r1152] consuming r1136 by u_split_ab (p := ab 0) (off := 1136) (k := 272) (m := 16) (n := 256) (off2 := 1152)
  ipm have [hu1152, r1168] consuming r1152 by u_split_ab (p := ab 0) (off := 1152) (k := 256) (m := 16) (n := 240) (off2 := 1168)
  ipm have [hu1168, r1280] consuming r1168 by u_split_ab (p := ab 0) (off := 1168) (k := 240) (m := 112) (n := 128) (off2 := 1280)
  ipm have [hu1280, r1296] consuming r1280 by u_split_ab (p := ab 0) (off := 1280) (k := 128) (m := 16) (n := 112) (off2 := 1296)
  ipm have [hu1296, hu1312] consuming r1296 by u_split_ab (p := ab 0) (off := 1296) (k := 112) (m := 16) (n := 96) (off2 := 1312)
  -- Prepare w128 loads for q0..q3 and step all 42 ops of B35!
  ipm have hq0s' consuming hq0s by (by rw [leBytes128_word128_exact hq0]; exact Entails.rfl :
    ptsTo (ab 0 + 424#64) .full q0 ⊢ ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE q0 0)))
  ipm have hq1s' consuming hq1s by (by rw [leBytes128_word128_exact hq1]; exact Entails.rfl :
    ptsTo (ab 0 + 440#64) .full q1 ⊢ ptsTo (ab 0 + 440#64) .full (leBytes128 (word128OfBytesLE q1 0)))
  ipm have hq2s' consuming hq2s by (by rw [leBytes128_word128_exact hq2]; exact Entails.rfl :
    ptsTo (ab 0 + 456#64) .full q2 ⊢ ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE q2 0)))
  ipm have hq3s' consuming hq3s by (by rw [leBytes128_word128_exact hq3]; exact Entails.rfl :
    ptsTo (ab 0 + 472#64) .full q3 ⊢ ptsTo (ab 0 + 472#64) .full (leBytes128 (word128OfBytesLE q3 0)))
  dsimp only [ptsToU64, ptsToU32]
  v5_ipm_do prog_steps_block
  -- Build |==> reclaims for 320..1104 (784B) and 1280..1408 (48+80) and normalize stored q0..q3 / mkgPtr / mkgCap
  have hre320_784 : (ptsToUninit (ab 0 + 320#64) 80 ∗
      ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE pad4 0)) ∗
      ptsTo (ab 0 + 408#64) .full (leBytes64 (BitVec.ofNat 64 mkgCap)) ∗
      ptsTo (ab 0 + 416#64) .full (leBytes64 mkgPtr) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE q0 0)) ∗
      ptsTo (ab 0 + 440#64) .full (leBytes128 (word128OfBytesLE q1 0)) ∗
      ptsTo (ab 0 + 456#64) .full (leBytes128 (word128OfBytesLE q2 0)) ∗
      ptsTo (ab 0 + 472#64) .full (leBytes128 (word128OfBytesLE q3 0)) ∗
      ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗ ptsToUninit (ab 0 + 756#64) 220 ∗
      ptsTo (ab 0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
      ptsTo (ab 0 + 984#64) .full (leBytes64 fmtPtr) ∗
      ptsTo (ab 0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
      ptsToUninit (ab 0 + 1000#64) 104) ⊢ |==> ptsToUninit (ab 0 + 320#64) 784 := by
    rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
        leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
    ipm enter as [u320, p400, p404, p408, p416, p424, p440, p456, p472, u488, u720, u756, p976, p984, p992, u1000]
    ipm update r400 consuming p400 by ptsTo_to_uninit
    ipm update r404 consuming p404 by ptsTo_to_uninit
    ipm update r408 consuming p408 by ptsTo_to_uninit
    ipm update r416 consuming p416 by ptsTo_to_uninit
    ipm update r424 consuming p424 by ptsTo_to_uninit
    ipm update r440 consuming p440 by ptsTo_to_uninit
    ipm update r456 consuming p456 by ptsTo_to_uninit
    ipm update r472 consuming p472 by ptsTo_to_uninit
    ipm update r976 consuming p976 by ptsTo_to_uninit
    ipm update r984 consuming p984 by ptsTo_to_uninit
    ipm update r992 consuming p992 by ptsTo_to_uninit
    rw [hq0, hq1, hq2, hq3]
    simp only [show (leBytes32 1#32).length = 4 from rfl,
      show (leBytes32 (word32OfBytesLE pad4 0)).length = 4 from rfl,
      show (leBytes64 (BitVec.ofNat 64 mkgCap)).length = 8 from rfl,
      show (leBytes64 mkgPtr).length = 8 from rfl,
      show (leBytes64 (BitVec.ofNat 64 fmtCap)).length = 8 from rfl,
      show (leBytes64 fmtPtr).length = 8 from rfl,
      show (leBytes64 (BitVec.ofNat 64 fmtBytes.length)).length = 8 from rfl]
    ipm have a1 consuming [u320, r400] by u_merge_ab (p := ab 0) (off := 320) (m := 80) (n := 4) (k := 84) (off2 := 400)
    ipm have a2 consuming [a1, r404] by u_merge_ab (p := ab 0) (off := 320) (m := 84) (n := 4) (k := 88) (off2 := 404)
    ipm have a3 consuming [a2, r408] by u_merge_ab (p := ab 0) (off := 320) (m := 88) (n := 8) (k := 96) (off2 := 408)
    ipm have a4 consuming [a3, r416] by u_merge_ab (p := ab 0) (off := 320) (m := 96) (n := 8) (k := 104) (off2 := 416)
    ipm have a5 consuming [a4, r424] by u_merge_ab (p := ab 0) (off := 320) (m := 104) (n := 16) (k := 120) (off2 := 424)
    ipm have a6 consuming [a5, r440] by u_merge_ab (p := ab 0) (off := 320) (m := 120) (n := 16) (k := 136) (off2 := 440)
    ipm have a7 consuming [a6, r456] by u_merge_ab (p := ab 0) (off := 320) (m := 136) (n := 16) (k := 152) (off2 := 456)
    ipm have a8 consuming [a7, r472] by u_merge_ab (p := ab 0) (off := 320) (m := 152) (n := 16) (k := 168) (off2 := 472)
    ipm have a9 consuming [a8, u488] by u_merge_ab (p := ab 0) (off := 320) (m := 168) (n := 232) (k := 400) (off2 := 488)
    ipm have a10 consuming [a9, u720] by u_merge_ab (p := ab 0) (off := 320) (m := 400) (n := 36) (k := 436) (off2 := 720)
    ipm have a11 consuming [a10, u756] by u_merge_ab (p := ab 0) (off := 320) (m := 436) (n := 220) (k := 656) (off2 := 756)
    ipm have a12 consuming [a11, r976] by u_merge_ab (p := ab 0) (off := 320) (m := 656) (n := 8) (k := 664) (off2 := 976)
    ipm have a13 consuming [a12, r984] by u_merge_ab (p := ab 0) (off := 320) (m := 664) (n := 8) (k := 672) (off2 := 984)
    ipm have a14 consuming [a13, r992] by u_merge_ab (p := ab 0) (off := 320) (m := 672) (n := 8) (k := 680) (off2 := 992)
    ipm have a15 consuming [a14, u1000] by u_merge_ab (p := ab 0) (off := 320) (m := 680) (n := 104) (k := 784) (off2 := 1000)
    ipm update intro; ipm goal exact a15
  have hre1280 : (ptsTo (ab 0 + 1280#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE q0 0))) ∗
      ptsTo (ab 0 + 1296#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE q1 0))) ∗
      ptsToUninit (ab 0 + 1312#64) 96) ⊢
      |==> (ptsToUninit (ab 0 + 1280#64) 48 ∗ ptsToUninit (ab 0 + 1328#64) 80) := by
    change (ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes128 _) ∗ _) ⊢ _
    rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1]
    ipm enter as [p0, p1, u]
    ipm update r0 consuming p0 by ptsTo_to_uninit
    ipm update r1 consuming p1 by ptsTo_to_uninit
    rw [hq0, hq1]
    ipm have a1 consuming [r0, r1] by u_merge_ab (p := ab 0) (off := 1280) (m := 16) (n := 16) (k := 32) (off2 := 1296)
    ipm have a2 consuming [a1, u] by u_merge_ab (p := ab 0) (off := 1280) (m := 32) (n := 96) (k := 128) (off2 := 1312)
    ipm have [b1, b2] consuming a2 by u_split_ab (p := ab 0) (off := 1280) (k := 128) (m := 48) (n := 80) (off2 := 1328)
    ipm update intro; ipm frame
  have hnorm_b35 : (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 mkgPtr)) ∗
      ptsTo (ab 0 + 40#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 mkgCap))) ∗
      ptsTo (ab 0 + 1104#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE q0 0))) ∗
      ptsTo (ab 0 + 1120#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE q1 0))) ∗
      ptsTo (ab 0 + 1136#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE q2 0))) ∗
      ptsTo (ab 0 + 1152#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE q3 0)))) ⊢
      (ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsTo (ab 0 + 1104#64) .full q0 ∗ ptsTo (ab 0 + 1120#64) .full q1 ∗
        ptsTo (ab 0 + 1136#64) .full q2 ∗ ptsTo (ab 0 + 1152#64) .full q3) := by
    change (ptsTo _ _ (leBytes64 _) ∗ ptsTo _ _ (leBytes64 _) ∗ ptsTo _ _ (leBytes128 _) ∗
        ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes128 _)) ⊢ _
    rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
        leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
    dsimp only [ptsToU64]; exact Entails.rfl
  ipm goal apply by (td_cut_ent hre320_784); ipm frame; ipm intro hu320_784b
  ipm goal apply by (td_cut_ent hre1280); ipm frame; ipm intro hu1280b
  ipm goal apply by (td_cut_ent hnorm_b35); ipm frame; ipm intro [h16p, h40c, hq0d, hq1d, hq2d, hq3d]
  -- Branch on fmtCap == 0: if 0 → B37 direct; else → B36 (__rust_dealloc fmtPtr fmtCap 1) → B37
  by_cases hcz : fmtCap = 0
  · subst hcz; simp only [↓reduceIte]
    have hbrT : (BitVec.ofNat 64 0 == 0#64) = true := by decide
    v5_ipm_do simp only [hbrT, ↓reduceIte]
    ipm have hk37' from hyp hk37 with [val M, proof (show M.mkg = mkg ∧ M.pad4 = pad4 from ⟨rfl, rfl⟩)]
    ipm goal apply hyp hk37'; dsimp only [M, td34MkgSlots]; ipm frame
  · have hbrF : (BitVec.ofNat 64 fmtCap == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; exact hcz ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h))
    ipm have [hfmtUn, hfmtBlk] consuming hfmtRest by (by simp [hcz]; exact Entails.rfl :
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
        m.Block fmtPtr fmtCap) ⊢
      ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap)
    v5_ipm_do simp only [hbrF, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    have hDe := td_ext_dealloc E fmtPtr fmtCap pa2 sa2
    ipm goal apply by (td_call_gpr0_bupd hDe.1 hDe.2 (xs := [fmtPtr, BitVec.ofNat 64 fmtCap, 1#64]) rfl rfl)
    ipm goal split left [hfmtBs, hfmtUn, hfmtBlk, hheap]
    · dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
      ipm have hfmtUnAllB consuming [hfmtBs, hfmtUn] by (reclaim_vec_backing hfmt_le)
      ipm update hfmtUnAll from hyp hfmtUnAllB
      ipm update intro; ipm goal split; · exact ⟨rfl, hfmt_nz⟩
      ipm frame
    dsimp only [tdRegsOfGprs, freeBlockNoRefundSpec]
    ipm intro hheap
    v5_ipm_do dsimp only [wpOps]; prog_term
    ipm have hk37' from hyp hk37 with [val M, proof (show M.mkg = mkg ∧ M.pad4 = pad4 from ⟨rfl, rfl⟩)]
    ipm goal apply hyp hk37'; dsimp only [M, td34MkgSlots]; ipm frame

include E hab in
omit [∀ rv, ElimBupd (retPost rv)] in
private theorem td_blk37_to_38_ok (C : Td34Ctx pops) (M : MkgPack ab)
    (tr : TripleRatchet (List (BitVec 8))) (spqrOut : Recv) (pa2 sa2 : Nat)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hpa2 : pops.spqrRecvPhys ≤ pa2) (hsa2 : pops.spqrRecvSlots ≤ sa2)
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState C.sm.pqRatchet = .ok spqrOut)
    (hterm : pops.spqrRecvTerminates tr.pqrState C.sm.pqRatchet) :
    (ctx ∗ RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
      (|==> ptsToUninit (ab 0 + 320#64) 784) ∗
      (|==> (ptsToUninit (ab 0 + 1280#64) 48 ∗ ptsToUninit (ab 0 + 1328#64) 80)) ∗
      RustVecU8Own m.Block C.smPtr C.dqSm C.sm.pqRatchet ∗
      SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (∀ₛ (spqrPtr : BitVec 64) (spqrCap pa3 sa3 : Nat),
        ⌜spqrOut.state.length ≤ spqrCap ∧ spqrCap < 2 ^ 63 ∧ spqrPtr ≠ 0#64 ∧
          pa2 - pops.spqrRecvPhys ≤ pa3 ∧ sa2 - pops.spqrRecvSlots ≤ sa3⌝ -∗
        (RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
          ptsToUninit (ab 0 + 320#64) 784 ∗
          ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 1328#64) 80 ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          RustVecU8Own m.Block C.smPtr C.dqSm C.sm.pqRatchet ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3) -∗
        tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 38
          [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
           .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
           .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE M.pad4 0)),
           .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 1408#64),
           .int .w64 (BitVec.ofNat 64 spqrCap), .int .w64 (ab 0 + 400#64),
           .int .w64 (ab 0 + 56#64)])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 37
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
       .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE M.pad4 0)),
       .int .w64 (ab 0 + 1408#64), .int .w64 (ab 0 + 400#64)] := by
  ipm enter as [pers hctx, hpqr, hu320b, hu1280b, hsmPqr, hspqrHw, hheap, hk38]
  v5_ipm_do prog_enter; prog_steps_block
  -- Unwrap both |==> uninits right before call 16 3 (spqr::recv)
  ipm update hu320_784 from hyp hu320b
  ipm update [hu1280_48, hu1328_80] from hyp hu1280b
  have hSpqr := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 16 3 2
    (tdSymAddr_abi_sym 16 (E.pext.spqr_recv_ok E.hmlkem (ab 0 + 232#64) C.smPtr (ab 0 + 1280#64)
      .full C.dqSm tr.pqrState C.sm.pqRatchet pa2 sa2))
    (by dsimp only [spqrRecvSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hSpqr.1 hSpqr.2 (sretPtr := ab 0 + 1280#64)
    (xs := [ab 0 + 232#64, C.smPtr]) rfl rfl)
  ipm goal split left [hu1280_48, hpqr, hsmPqr, hheap, hspqrHw]
  · dsimp only [tdRegsOfSret, spqrRecvSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 232) (by omega) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 232) (len := 24) (by omega),
        C.hsm_nz, C.hsm_al, by have := C.hsm120; omega,
        ab0_off_ne_zero hab (off := 1280) (by omega) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1280) (len := 48) (by omega),
        hpqr_len, hpqr_val, C.hsm_pqr, by rw [hrecv]; rfl, hterm, by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfSret, spqrRecvSpec]
  ipm intro ⟨pa3, sa3, [pure hp3, hspRes, hpqr, hsmPqr, hheap, hspqrHw]⟩
  rw [hrecv]
  ipm have [pure _hspB, hspVec, hpqOpt] consuming hspRes by
    (by dsimp only [SpqrRecvResultOwn]; exact Entails.rfl :
      SpqrRecvResultOwn m.Block (ab 0 + 1280#64) .full (.ok spqrOut) ⊢ _)
  ipm have ⟨spqrCap, spqrPtr, [pure hspP, h1280, h1288, h1296, hspBack]⟩ consuming hspVec by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl :
      RustVecU8Own m.Block (ab 0 + 1280#64) .full spqrOut.state ⊢ _)
  rcases hspP with ⟨_, hspqr_le, hspqr_63, hspqr_nz, _⟩
  ipm have hspBack' consuming hspBack by vecBacking_full
  ipm have h1288' consuming h1288 by (by rw [ab_add (ab 0) (a := 1280) (b := 8) (c := 1288)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 1280#64 + 8#64) .full spqrPtr ⊢ ptsToU64 (ab 0 + 1288#64) .full spqrPtr)
  ipm have h1296' consuming h1296 by (by rw [ab_add (ab 0) (a := 1280) (b := 16) (c := 1296)]; exact Entails.rfl :
    ptsToU64 (ab 0 + 1280#64 + 16#64) .full (BitVec.ofNat 64 spqrOut.state.length) ⊢
      ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length))
  ipm have hpqOpt' consuming hpqOpt by (by rw [ab_add (ab 0) (a := 1280) (b := 24) (c := 1304)]; exact Entails.rfl :
    OptVecU8Own m.Block (ab 0 + 1280#64 + 24#64) .full spqrOut.key ⊢ OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key)
  ipm have h1280' consuming h1280 by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ⊢ ptsTo (ab 0 + 1280#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
  -- Step ops 10..16: load spqrCap at ab0+1408+(-128)=ab0+1280, branch false (spqrCap + 1 != 0) → B38
  v5_ipm_do prog_steps_block
  have hne0 : (BitVec.ofNat 64 spqrCap + 1#64 == 0#64) = false := ofNat64_add_one_ne_zero hspqr_63
  v5_ipm_do simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  ipm have hk38' from hyp hk38 with [val spqrPtr, val spqrCap, val pa3, val sa3,
    proof (show spqrOut.state.length ≤ spqrCap ∧ spqrCap < 2 ^ 63 ∧ spqrPtr ≠ 0#64 ∧
      pa2 - pops.spqrRecvPhys ≤ pa3 ∧ sa2 - pops.spqrRecvSlots ≤ sa3 from
      ⟨hspqr_le, hspqr_63, hspqr_nz, hp3.1, hp3.2⟩)]
  ipm goal apply hyp hk38'; dsimp only [ptsToU64]; ipm frame

private local instance instTdBlockAbsorbs55 : BlockAbsorbsBupd cliTryDecryptHs_l2 55 false := ⟨by decide⟩

include E hab in
private theorem td_blk38_to_55_ok (C : Td34Ctx pops) (M : MkgPack ab) (spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrOut : Recv) (spqrCap : Nat)
    (salt : CryptoGames.HKDF.Salt) (pa3 sa3 : Nat)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63) (hspqr_nz : spqrPtr ≠ 0#64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost 23 ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost 23 ≤ sa3)
    (hmac_false : pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed M.mkg) salt).macKey = false) :
    (ctx ∗ ptsToUninit C.sretPtr 48 ∗
      ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 0 + 16#64) .full M.mkgPtr ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
      ptsToU32 (ab 0 + 28#64) .full (C.msgType32.truncate 32) ∗
      ptsToU64 (ab 0 + 32#64) .full C.receiverPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 M.mkgCap) ∗
      ptsToU64 (ab 0 + 48#64) .full C.senderPtr ∗
      td34TrParts m ab tr rs2 ∗ ptsToUninit (ab 0 + 320#64) 784 ∗ td34MkgSlots m ab M ∗
      ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
      ptsToUninit (ab 0 + 1328#64) 80 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
        m.Block spqrPtr spqrCap) ∗
      ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
      ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
      SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ∗ m.Heap pa3 sa3 ∗
      (∀ₛ pa' sa' : Nat, ⌜pa3 - (2 * pops.callPhys + mallocPhysCost 23) ≤ pa' ∧
        sa3 - (2 * pops.callSlots + mallocSlotsCost 23) ≤ sa'⌝ -∗
        (MacFailSpeOwn m.Block C.sretPtr ∗
          ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
          ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32 ∗
          SignalMessageOwn m.Block C.smPtr C.dqSm C.sm C.smAddrs ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1408) -∗ retPost [])) ⊢
    tdWpBlock (onExit := onExit) pl ctx m pops ab retPost tailPost 38
      [.int .w64 C.sretPtr, .int .w64 (ab 0 + 320#64), .int .w64 C.statePtr,
       .int .w64 C.smPtr, .int .w64 (ab 0 + 1280#64), .int .w64 1#64,
       .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE M.pad4 0)),
       .int .w64 (ab 0 + 1280#64), .int .w64 (ab 0 + 1408#64),
       .int .w64 (BitVec.ofNat 64 spqrCap), .int .w64 (ab 0 + 400#64),
       .int .w64 (ab 0 + 56#64)] := by
  dsimp only [td34TrParts, td34MkgSlots]
  ipm enter as [pers hctx, hsret, hu0_16, h16mkg, hu24_4, hmt, hrecv, h40mkg, hsender,
    [hrs2, hpqr, hlik, hrik], hu320, [hq0p, hq1p, hq2p, hq3p, hu1168, hmkgBack],
    h1280, h1288, h1296, hpqOpt, hu1328, hspBack, hsAddr, hrAddr, hsmUnp, hheap, hk]
  let mks := evalMkgGenerateKeys F (.seed M.mkg) salt
  -- Relocate OptVecU8Own from ab0+1304 to ab0+864
  ipm have ⟨pq24, [pure hpq24, hpq24p, hpqWand]⟩ consuming hpqOpt by
    (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1304#64) (ab 0 + 864#64)
      (ab0_off_bound hab (off := 864) (len := 24) (by omega)))
  have hpq16l : (pq24.take 16).length = 16 := by simp [hpq24]
  have hpq8l : (pq24.drop 16).length = 8 := by simp [hpq24]
  ipm have [hpqLo, hpqHi] consuming hpq24p by (by
    rw [ptsTo_split2 (p := ab 0 + 1304#64) (bs := pq24) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1304) (b := 16) (c := 1320),
        leBytes128_word128_exact hpq16l, leBytes64_word64_exact hpq8l]; exact Entails.rfl :
    ptsTo (ab 0 + 1304#64) .full pq24 ⊢
      ptsTo (ab 0 + 1304#64) .full (leBytes128 (word128OfBytesLE (pq24.take 16) 0)) ∗
      ptsTo (ab 0 + 1320#64) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)))
  -- Split hu0_16 (8+8) and hu320 (80, 4, 4, 8, 8, 16, 16, 16, 16, 376, 16, 8, 216)
  ipm have [hu0_8, hu8_8] consuming hu0_16 by u_split (p := ab 0) (k := 16) (m := 8) (n := 8)
  ipm have [hu320_80, r400] consuming hu320 by u_split_ab (p := ab 0) (off := 320) (k := 784) (m := 80) (n := 704) (off2 := 400)
  ipm have [hu400, r404] consuming r400 by u_split_ab (p := ab 0) (off := 400) (k := 704) (m := 4) (n := 700) (off2 := 404)
  ipm have [hu404, r408] consuming r404 by u_split_ab (p := ab 0) (off := 404) (k := 700) (m := 4) (n := 696) (off2 := 408)
  ipm have [hu408, r416] consuming r408 by u_split_ab (p := ab 0) (off := 408) (k := 696) (m := 8) (n := 688) (off2 := 416)
  ipm have [hu416, r424] consuming r416 by u_split_ab (p := ab 0) (off := 416) (k := 688) (m := 8) (n := 680) (off2 := 424)
  ipm have [hu424, r440] consuming r424 by u_split_ab (p := ab 0) (off := 424) (k := 680) (m := 16) (n := 664) (off2 := 440)
  ipm have [hu440, r456] consuming r440 by u_split_ab (p := ab 0) (off := 440) (k := 664) (m := 16) (n := 648) (off2 := 456)
  ipm have [hu456, r472] consuming r456 by u_split_ab (p := ab 0) (off := 456) (k := 648) (m := 16) (n := 632) (off2 := 472)
  ipm have [hu472, r488] consuming r472 by u_split_ab (p := ab 0) (off := 472) (k := 632) (m := 16) (n := 616) (off2 := 488)
  ipm have [hu488, r864] consuming r488 by u_split_ab (p := ab 0) (off := 488) (k := 616) (m := 376) (n := 240) (off2 := 864)
  ipm have [hu864, r880] consuming r864 by u_split_ab (p := ab 0) (off := 864) (k := 240) (m := 16) (n := 224) (off2 := 880)
  ipm have [hu880, hu888] consuming r880 by u_split_ab (p := ab 0) (off := 880) (k := 224) (m := 8) (n := 216) (off2 := 888)
  -- Prepare w128 loads for M.q0..M.q3 and step B38 ops 0..65 up to call 17 3 (generate_keys)!
  ipm have hq0p' consuming hq0p by (by rw [leBytes128_word128_exact M.hq0]; exact Entails.rfl :
    ptsTo (ab 0 + 1104#64) .full M.q0 ⊢ ptsTo (ab 0 + 1104#64) .full (leBytes128 (word128OfBytesLE M.q0 0)))
  ipm have hq1p' consuming hq1p by (by rw [leBytes128_word128_exact M.hq1]; exact Entails.rfl :
    ptsTo (ab 0 + 1120#64) .full M.q1 ⊢ ptsTo (ab 0 + 1120#64) .full (leBytes128 (word128OfBytesLE M.q1 0)))
  ipm have hq2p' consuming hq2p by (by rw [leBytes128_word128_exact M.hq2]; exact Entails.rfl :
    ptsTo (ab 0 + 1136#64) .full M.q2 ⊢ ptsTo (ab 0 + 1136#64) .full (leBytes128 (word128OfBytesLE M.q2 0)))
  ipm have hq3p' consuming hq3p by (by rw [leBytes128_word128_exact M.hq3]; exact Entails.rfl :
    ptsTo (ab 0 + 1152#64) .full M.q3 ⊢ ptsTo (ab 0 + 1152#64) .full (leBytes128 (word128OfBytesLE M.q3 0)))
  ipm have h16mkg' consuming h16mkg by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 16#64) .full M.mkgPtr ⊢ ptsTo (ab 0 + 16#64) .full (leBytes64 M.mkgPtr))
  ipm have h40mkg' consuming h40mkg by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 M.mkgCap) ⊢ ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 M.mkgCap)))
  ipm have h1280' consuming h1280 by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ⊢ ptsTo (ab 0 + 1280#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
  ipm have h1288' consuming h1288 by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 1288#64) .full spqrPtr ⊢ ptsTo (ab 0 + 1288#64) .full (leBytes64 spqrPtr))
  ipm have h1296' consuming h1296 by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ⊢ ptsTo (ab 0 + 1296#64) .full (leBytes64 (BitVec.ofNat 64 spqrOut.state.length)))
  v5_ipm_do prog_enter; prog_steps_block
  -- Pack OptVecU8Own at ab0+864, MessageKeyGenValOwn at ab0+400, reclaim ab0+888..1408 into 392+84+44!
  have hpack_pq : (ptsTo (ab 0 + 864#64) .full (leBytes128 (word128OfBytesLE (pq24.take 16) 0)) ∗
      ptsTo (ab 0 + 880#64) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)) ∗
      (ptsTo (ab 0 + 864#64) .full pq24 -∗ OptVecU8Own m.Block (ab 0 + 864#64) .full spqrOut.key)) ⊢
      OptVecU8Own m.Block (ab 0 + 864#64) .full spqrOut.key := by
    rw [leBytes128_word128_exact hpq16l, leBytes64_word64_exact hpq8l]
    ipm enter as [p0, p1, hw]
    ipm have pAll consuming [p0, p1] by (by
      rw [ptsTo_join_step (by rw [hpq16l]; bv_omega) (by rw [hpq16l, hpq8l]; omega), List.take_append_drop]
      exact Entails.rfl :
      (ptsTo (ab 0 + 864#64) .full (pq24.take 16) ∗ ptsTo (ab 0 + 880#64) .full (pq24.drop 16)) ⊢
        ptsTo (ab 0 + 864#64) .full pq24)
    ipm goal apply hyp hw; ipm goal exact pAll
  have hpack_mkg : (ptsTo (ab 0 + 400#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE M.pad4 0)) ∗
      ptsTo (ab 0 + 408#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 M.mkgCap))) ∗
      ptsTo (ab 0 + 416#64) .full (Val.encodeLE .w64 (.int .w64 M.mkgPtr)) ∗
      ptsTo (ab 0 + 424#64) .full (leBytes128 (word128OfBytesLE M.q0 0)) ∗
      ptsTo (ab 0 + 440#64) .full (leBytes128 (word128OfBytesLE M.q1 0)) ∗
      ptsTo (ab 0 + 456#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE M.q2 0))) ∗
      ptsTo (ab 0 + 472#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE M.q3 0))) ∗
      (if M.mkgCap = 0 then emp else ptsTo M.mkgPtr .full M.mkg.seed ∗
        ptsToUninit (M.mkgPtr + BitVec.ofNat 64 M.mkg.seed.length) (M.mkgCap - M.mkg.seed.length) ∗
        m.Block M.mkgPtr M.mkgCap)) ⊢
      MessageKeyGenValOwn m.Block (ab 0 + 400#64) .full (.seed M.mkg) := by
    change (_ ∗ _ ∗ ptsTo _ _ (leBytes64 _) ∗ ptsTo _ _ (leBytes64 _) ∗ _ ∗ _ ∗
        ptsTo _ _ (leBytes128 _) ∗ ptsTo _ _ (leBytes128 _) ∗ _) ⊢ _
    rw [leBytes128_word128_exact M.hq0, leBytes128_word128_exact M.hq1,
        leBytes128_word128_exact M.hq2, leBytes128_word128_exact M.hq3]
    ipm enter as [p400, p404, p408, p416, p424, p440, p456, p472, hback]
    ipm have [p424L, p432C, p436T] consuming [p424, p440, p456, p472] by M.hsp_mkg64.symm
    ipm have p404' consuming p404 by (M.hp4_eq.symm : ptsTo (ab 0 + 404#64) .full (leBytes32 _) = _)
    ipm have p416' consuming p416 by (by rw [ab_add (ab 0) (a := 408) (b := 8) (c := 416)]; exact Entails.rfl :
      ptsTo (ab 0 + 416#64) .full (leBytes64 M.mkgPtr) ⊢ ptsTo (ab 0 + 408#64 + 8#64) .full (leBytes64 M.mkgPtr))
    ipm have p424L' consuming p424L by (by rw [ab_add (ab 0) (a := 408) (b := 16) (c := 424)]; dsimp only [ptsToU64]; exact Entails.rfl :
      ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 M.mkg.seed.length) ⊢
        ptsTo (ab 0 + 408#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 M.mkg.seed.length)))
    ipm have hvOut consuming [p408, p416', p424L', hback] by (by
      simp only [← sepConj_assoc]
      exact pack_rustVecU8_at m.Block (ab 0 + 408#64) M.mkgPtr M.mkgCap M.mkg.seed
        (ab0_off_bound hab (off := 408) (len := 24) (by omega)) M.hmkg_le M.hmkg_63 M.hmkg_nz M.hmkg_bnd :
      (ptsTo (ab 0 + 408#64) .full (leBytes64 (BitVec.ofNat 64 M.mkgCap)) ∗
        ptsTo (ab 0 + 408#64 + 8#64) .full (leBytes64 M.mkgPtr) ∗
        ptsTo (ab 0 + 408#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 M.mkg.seed.length)) ∗ _) ⊢
        RustVecU8Own m.Block (ab 0 + 408#64) .full M.mkg.seed)
    dsimp only [MessageKeyGenValOwn, ptsToU32, ptsToU64]
    ipm goal exists M.pad4, M.tail52
    ipm goal split
    · exact ⟨ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 400) (len := 88) (by omega), M.hp4, M.ht52⟩
    rw [ab_add (ab 0) (a := 400) (b := 4) (c := 404), ab_add (ab 0) (a := 400) (b := 8) (c := 408),
        ab_add (ab 0) (a := 400) (b := 32) (c := 432), ab_add (ab 0) (a := 400) (b := 36) (c := 436)]
    ipm frame
  have hre888 : (ptsToUninit (ab 0 + 888#64) 216 ∗
      ptsTo (ab 0 + 1104#64) .full (leBytes128 (word128OfBytesLE M.q0 0)) ∗
      ptsTo (ab 0 + 1120#64) .full (leBytes128 (word128OfBytesLE M.q1 0)) ∗
      ptsTo (ab 0 + 1136#64) .full (leBytes128 (word128OfBytesLE M.q2 0)) ∗
      ptsTo (ab 0 + 1152#64) .full (leBytes128 (word128OfBytesLE M.q3 0)) ∗
      ptsToUninit (ab 0 + 1168#64) 112 ∗
      ptsTo (ab 0 + 1280#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)) ∗
      ptsTo (ab 0 + 1288#64) .full (leBytes64 spqrPtr) ∗
      ptsTo (ab 0 + 1296#64) .full (leBytes64 (BitVec.ofNat 64 spqrOut.state.length)) ∗
      ptsTo (ab 0 + 1304#64) .full (leBytes128 (word128OfBytesLE (pq24.take 16) 0)) ∗
      ptsTo (ab 0 + 1320#64) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)) ∗
      ptsToUninit (ab 0 + 1328#64) 80) ⊢
      |==> (ptsToUninit (ab 0 + 888#64) 392 ∗ ptsToUninit (ab 0 + 1280#64) 84 ∗ ptsToUninit (ab 0 + 1364#64) 44) := by
    rw [leBytes128_word128_exact M.hq0, leBytes128_word128_exact M.hq1,
        leBytes128_word128_exact M.hq2, leBytes128_word128_exact M.hq3,
        leBytes128_word128_exact hpq16l, leBytes64_word64_exact hpq8l]
    ipm enter as [u888, q0, q1, q2, q3, u1168, p1280, p1288, p1296, p1304, p1320, u1328]
    ipm update r0 consuming q0 by ptsTo_to_uninit; ipm update r1 consuming q1 by ptsTo_to_uninit
    ipm update r2 consuming q2 by ptsTo_to_uninit; ipm update r3 consuming q3 by ptsTo_to_uninit
    ipm update s0 consuming p1280 by ptsTo_to_uninit; ipm update s1 consuming p1288 by ptsTo_to_uninit
    ipm update s2 consuming p1296 by ptsTo_to_uninit; ipm update s3 consuming p1304 by ptsTo_to_uninit
    ipm update s4 consuming p1320 by ptsTo_to_uninit
    rw [M.hq0, M.hq1, M.hq2, M.hq3, hpq16l, hpq8l]
    simp only [show (leBytes64 (BitVec.ofNat 64 spqrCap)).length = 8 from rfl,
      show (leBytes64 spqrPtr).length = 8 from rfl,
      show (leBytes64 (BitVec.ofNat 64 spqrOut.state.length)).length = 8 from rfl]
    ipm have a1 consuming [u888, r0] by u_merge_ab (p := ab 0) (off := 888) (m := 216) (n := 16) (k := 232) (off2 := 1104)
    ipm have a2 consuming [a1, r1] by u_merge_ab (p := ab 0) (off := 888) (m := 232) (n := 16) (k := 248) (off2 := 1120)
    ipm have a3 consuming [a2, r2] by u_merge_ab (p := ab 0) (off := 888) (m := 248) (n := 16) (k := 264) (off2 := 1136)
    ipm have a4 consuming [a3, r3] by u_merge_ab (p := ab 0) (off := 888) (m := 264) (n := 16) (k := 280) (off2 := 1152)
    ipm have a5 consuming [a4, u1168] by u_merge_ab (p := ab 0) (off := 888) (m := 280) (n := 112) (k := 392) (off2 := 1168)
    ipm have b1 consuming [s0, s1] by u_merge_ab (p := ab 0) (off := 1280) (m := 8) (n := 8) (k := 16) (off2 := 1288)
    ipm have b2 consuming [b1, s2] by u_merge_ab (p := ab 0) (off := 1280) (m := 16) (n := 8) (k := 24) (off2 := 1296)
    ipm have b3 consuming [b2, s3] by u_merge_ab (p := ab 0) (off := 1280) (m := 24) (n := 16) (k := 40) (off2 := 1304)
    ipm have b4 consuming [b3, s4] by u_merge_ab (p := ab 0) (off := 1280) (m := 40) (n := 8) (k := 48) (off2 := 1320)
    ipm have b5 consuming [b4, u1328] by u_merge_ab (p := ab 0) (off := 1280) (m := 48) (n := 80) (k := 128) (off2 := 1328)
    ipm have [c1, c2] consuming b5 by u_split_ab (p := ab 0) (off := 1280) (k := 128) (m := 84) (n := 44) (off2 := 1364)
    ipm update intro; ipm frame
  ipm goal apply by (td_cut_ent hpack_pq); ipm frame; ipm intro hpq864
  ipm goal apply by (td_cut_ent hpack_mkg); ipm frame; ipm intro hmkgVal
  ipm goal apply by (td_cut_ent hre888); ipm frame; ipm intro hb888
  ipm update [hu888_392, hu1280_84, hu1364_44] from hyp hb888
  -- Call 17 3: generate_keys (sret = ab0+1280, xs = [ab0+400, ab0+864])
  have hGk := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 17 3 2
    (tdSymAddr_abi_sym 17 (E.pext.mkg_generate_keys_ok C.hvm (ab 0 + 400#64) (ab 0 + 864#64) (ab 0 + 1280#64)
      (.seed M.mkg) spqrOut.key salt pa3 sa3))
    (by dsimp only [mkgGenerateKeysSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hGk.1 hGk.2 (sretPtr := ab 0 + 1280#64)
    (xs := [ab 0 + 400#64, ab 0 + 864#64]) rfl rfl)
  ipm goal split left [hu1280_84, hmkgVal, hpq864, hheap]
  · dsimp only [tdRegsOfSret, mkgGenerateKeysSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 88) (by omega),
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 864) (len := 24) (by omega),
        ab0_off_bound hab (off := 1280) (len := 84) (by omega),
        hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact M.hmkg_seed_lt)⟩
    ipm frame
  dsimp only [tdRegsOfSret, mkgGenerateKeysSpec]
  ipm intro ⟨pa4, sa4, [pure hp4, hmksAt, hu400_88, hu864_24, hheap]⟩
  -- Unpack MessageKeysAt at ab0+1280, split hu400_88 (48+40), step ops 67..81 up to call 18 7 (verify_mac)
  ipm have [pure _hmkB, hckey, hmack, hiv, hmctr] consuming hmksAt by
    (by dsimp only [MessageKeysAt]; exact Entails.rfl : MessageKeysAt (ab 0 + 1280#64) .full mks ⊢ _)
  ipm have hmack' consuming hmack by (by rw [ab_add (ab 0) (a := 1280) (b := 32) (c := 1312)]; exact Entails.rfl :
    ptsTo (ab 0 + 1280#64 + 32#64) .full (keyToBytes32 mks.macKey) ⊢ ptsTo (ab 0 + 1312#64) .full (keyToBytes32 mks.macKey))
  ipm have hiv' consuming hiv by (by rw [ab_add (ab 0) (a := 1280) (b := 64) (c := 1344)]; exact Entails.rfl :
    ptsTo (ab 0 + 1280#64 + 64#64) .full (blockToBytesLE mks.iv) ⊢ ptsTo (ab 0 + 1344#64) .full (blockToBytesLE mks.iv))
  ipm have hmctr' consuming hmctr by (by rw [ab_add (ab 0) (a := 1280) (b := 80) (c := 1360)]; exact Entails.rfl :
    ptsToU32 (ab 0 + 1280#64 + 80#64) .full mks.counter ⊢ ptsToU32 (ab 0 + 1360#64) .full mks.counter)
  ipm have [hu400_48, hu448_40] consuming hu400_88 by u_split_ab (p := ab 0) (off := 400) (k := 88) (m := 48) (n := 40) (off2 := 448)
  ipm have hrecv' consuming hrecv by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 32#64) .full C.receiverPtr ⊢ ptsTo (ab 0 + 32#64) .full (leBytes64 C.receiverPtr))
  ipm have hsender' consuming hsender by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 48#64) .full C.senderPtr ⊢ ptsTo (ab 0 + 48#64) .full (leBytes64 C.senderPtr))
  v5_ipm_do prog_steps_block
  -- Pack SmUnpacked → SignalMessageOwn and call 18 7 (verify_mac_with_addresses)
  ipm have hsmOwn consuming hsmUnp by (by
    dsimp only [SignalMessageOwn, SmUnpacked]
    ipm enter as h; ipm goal exists C.smPad; ipm goal split; · exact ⟨C.hsm120, C.hsmPad⟩
    ipm goal exact h :
    SmUnpacked m.Block C.smPtr C.dqSm C.sm C.smAddrs C.smPad ⊢ SignalMessageOwn m.Block C.smPtr C.dqSm C.sm C.smAddrs)
  have hser_some : C.serAddrs ≠ none := by
    have hs := serializeProtocolAddresses_isSome C.senderDev32 C.recipientDev32 C.hsnd_sid C.hrcp_sid
    intro hn; simp [hn] at hs
  have hVm := td_ext_sret (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) (pops := pops) 18 7 7
    (tdSymAddr_abi_sym 18 (E.pext.signal_msg_verify_mac_ok C.hvm (ab 0 + 400#64) C.smPtr C.senderPtr C.receiverPtr
      (ab 0 + 288#64) (ab 0 + 256#64) (ab 0 + 1312#64) C.dqSm .full .full .full C.sm C.smAddrs
      (ProtocolAddressOwn m.Block C.senderPtr C.dqS C.senderName C.senderDev32 ∗
       ProtocolAddressOwn m.Block C.receiverPtr C.dqR C.recipientName C.recipientDev32)
      C.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4
      (fun _ => ⟨C.dqS, C.dqR, C.senderName, C.recipientName, C.senderDev32, C.recipientDev32, rfl, rfl⟩)))
    (by dsimp only [signalMessageVerifyMacSpec, tdMcs]; omega)
  ipm goal apply by (td_call_sret_bupd hVm.1 hVm.2 (sretPtr := ab 0 + 400#64)
    (xs := [C.smPtr, C.senderPtr, C.receiverPtr, ab 0 + 288#64, ab 0 + 256#64, ab 0 + 1312#64, 32#64]) rfl rfl)
  ipm goal split left [hu400_48, hsmOwn, hsAddr, hrAddr, hrik, hlik, hmack', hheap]
  · dsimp only [tdRegsOfSret, signalMessageVerifyMacSpec]
    ipm update intro; ipm goal split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 48) (by omega), ab0_off_bound hab (off := 1312) (len := 32) (by omega),
        C.hsm_ser_lo, C.hsm_ser_hi, C.hsm_addrs,
        ⟨fun h0 => absurd h0 C.hsender_nz, fun hn => absurd hn hser_some⟩, by omega, by omega⟩
    ipm frame
  dsimp only [tdRegsOfSret, signalMessageVerifyMacSpec]
  ipm intro ⟨pa5, sa5, [pure hp5, hvmRes, hsmOwn, [hsAddr, hrAddr], hrik, hlik, hmack', hheap]⟩
  -- Unpack MAC-failure ResultNeg2AnyErrOwn (resultOkNeg2Word, 0#8, macPad)
  rw [show pops.verifyMacEval F C.sm C.serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false from hmac_false]
  ipm have ⟨macPad, [pure hmacP, h400w, h408b, h409p]⟩ consuming hvmRes by (by
    simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]; exact Entails.rfl :
    ResultNeg2AnyErrOwn m.Block 1 (fun p d (v : Bool) => ptsToU8 p d (if v then 1#8 else 0#8))
      (ab 0 + 400#64) .full (if false = true then some true else some false) ⊢ _)
  ipm have h400w' consuming h400w by (by dsimp only [ptsToU64]; exact Entails.rfl :
    ptsToU64 (ab 0 + 400#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ⊢
      ptsTo (ab 0 + 400#64) .full (leBytes64 LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word))
  ipm have h408b' consuming h408b by (by rw [ab_add (ab 0) (a := 400) (b := 8) (c := 408)]; dsimp only [ptsToU8]; exact Entails.rfl :
    ptsToU8 (ab 0 + 400#64 + 8#64) .full 0#8 ⊢ ptsTo (ab 0 + 408#64) .full [0#8])
  ipm have h409p' consuming h409p by (by rw [ab_add (ab 0) (a := 400) (b := 9) (c := 409)]; exact Entails.rfl :
    ptsTo (ab 0 + 400#64 + 9#64) .full macPad ⊢ ptsTo (ab 0 + 409#64) .full macPad)
  -- Step B38 ops 83..91 (loads 400w, 408b; resultOkNeg2Word + 2 == 0) → B39 → B55!
  v5_ipm_do prog_steps_block
  have hdecNeg2 : Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word))) =
      Val.int W.w64 LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word := by decide
  have hneNeg2 : (LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word + 2#64 != 0#64) = false := by decide
  v5_ipm_do simp only [hdecNeg2, ↓reduceDIte, hneNeg2, Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
  v5_ipm_do prog_branch_true
  -- Reclaim small stack slots, td34TrParts (via reclaim_tr_from_parts), and ab0+320..1408, then apply td_blk55_ok!
  have hnorm8_40 : (ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)) ∗
      ptsTo (ab 0 + 40#64) .full (leBytes64 spqrPtr)) ⊢
      (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToU64 (ab 0 + 40#64) .full spqrPtr) := Entails.rfl
  ipm goal apply by (td_cut_ent hnorm8_40); ipm frame; ipm intro [h8cap, h40ptr]
  ipm update r16 consuming h16mkg' by ptsTo_to_uninit
  ipm update r32 consuming hrecv' by ptsTo_to_uninit
  ipm update r48 consuming hsender' by ptsTo_to_uninit
  simp only [show (leBytes64 M.mkgPtr).length = 8 from rfl,
    show (leBytes64 C.receiverPtr).length = 8 from rfl,
    show (leBytes64 C.senderPtr).length = 8 from rfl]
  ipm have hu16_12 consuming [r16, hu24_4] by u_merge_ab (p := ab 0) (off := 16) (m := 8) (n := 4) (k := 12) (off2 := 24)
  ipm have htrPartsB consuming [hrs2, hpqr, hlik, hrik] by (by
    refine Entails.trans (by sep_perm) (reclaim_tr_from_parts m.Block ab hab tr rs2) :
    (RatchetStateOwn m.Block (ab 0 + 56#64) .full rs2 ∗ RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey) ⊢
      |==> (VecProtoChainOwn m.Block (ab 0 + 56#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 80#64) 152 ∗ RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 256#64) 64))
  ipm update [hrcVec, hu80_152, hpqrOut, hu256_64] from hyp htrPartsB
  ipm update r400 consuming h400w' by ptsTo_to_uninit
  ipm update r408 consuming h408b' by ptsTo_to_uninit
  ipm update r409 consuming h409p' by ptsTo_to_uninit
  ipm update r1280 consuming hckey by ptsTo_to_uninit
  ipm update r1312 consuming hmack' by ptsTo_to_uninit
  ipm update r1344 consuming hiv' by ptsTo_to_uninit
  ipm update r1360 consuming hmctr' by ptsToU32_to_uninit
  rw [hmacP.2.2]
  simp only [show (leBytes64 LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word).length = 8 from rfl,
    List.length_singleton, show (keyToBytes32 mks.cipherKey).length = 32 from by simp [keyToBytes32],
    show (keyToBytes32 mks.macKey).length = 32 from by simp [keyToBytes32],
    show (blockToBytesLE mks.iv).length = 16 from by simp [blockToBytesLE]]
  ipm have m1 consuming [hu256_64, hu320_80] by u_merge_ab (p := ab 0) (off := 256) (m := 64) (n := 80) (k := 144) (off2 := 320)
  ipm have m2 consuming [m1, r400] by u_merge_ab (p := ab 0) (off := 256) (m := 144) (n := 8) (k := 152) (off2 := 400)
  ipm have m3 consuming [m2, r408] by u_merge_ab (p := ab 0) (off := 256) (m := 152) (n := 1) (k := 153) (off2 := 408)
  ipm have m4 consuming [m3, r409] by u_merge_ab (p := ab 0) (off := 256) (m := 153) (n := 39) (k := 192) (off2 := 409)
  ipm have m5 consuming [m4, hu448_40] by u_merge_ab (p := ab 0) (off := 256) (m := 192) (n := 40) (k := 232) (off2 := 448)
  ipm have m6 consuming [m5, hu488] by u_merge_ab (p := ab 0) (off := 256) (m := 232) (n := 376) (k := 608) (off2 := 488)
  ipm have m7 consuming [m6, hu864_24] by u_merge_ab (p := ab 0) (off := 256) (m := 608) (n := 24) (k := 632) (off2 := 864)
  ipm have m8 consuming [m7, hu888_392] by u_merge_ab (p := ab 0) (off := 256) (m := 632) (n := 392) (k := 1024) (off2 := 888)
  ipm have m9 consuming [m8, r1280] by u_merge_ab (p := ab 0) (off := 256) (m := 1024) (n := 32) (k := 1056) (off2 := 1280)
  ipm have m10 consuming [m9, r1312] by u_merge_ab (p := ab 0) (off := 256) (m := 1056) (n := 32) (k := 1088) (off2 := 1312)
  ipm have m11 consuming [m10, r1344] by u_merge_ab (p := ab 0) (off := 256) (m := 1088) (n := 16) (k := 1104) (off2 := 1344)
  ipm have m12 consuming [m11, r1360] by u_merge_ab (p := ab 0) (off := 256) (m := 1104) (n := 4) (k := 1108) (off2 := 1360)
  ipm have hu256_1152 consuming [m12, hu1364_44] by u_merge_ab (p := ab 0) (off := 256) (m := 1108) (n := 44) (k := 1152) (off2 := 1364)
  ipm goal apply by (td_blk55_ok E ab retPost tailPost hab (C.msgType32.truncate 32) C.sretPtr spqrPtr
    (rs2.receiverChains.map .ofReceiverChain) tr.pqrState spqrOut.state spqrCap pa5 sa5
    C.hsret48 hspqr_le hspqr_63 hspqr_nz (by omega) (by omega))
  ipm frame
  ipm intro [hspe, hheap, hall]
  ipm have hk' from hyp hk with [val (pa5 - mallocPhysCost 23), val (sa5 - mallocSlotsCost 23),
    proof (show pa3 - (2 * pops.callPhys + mallocPhysCost 23) ≤ pa5 - mallocPhysCost 23 ∧
      sa3 - (2 * pops.callSlots + mallocSlotsCost 23) ≤ sa5 - mallocSlotsCost 23 from ⟨by omega, by omega⟩)]
  ipm goal apply hyp hk'; ipm frame

end Epilogue

/-! ### Top-Level V5 Entry Proof & Headline `AbiCallOk` Theorem -/

private theorem td_v5_mac_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    let abi := tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail
    ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      TdAbOk ab →
      (ctx ∗ abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) ∗
        ptsToUninit (ab 0) 1408) ⊢
      tdWpBlock (onExit := onExit) pl ctx m pops ab
        (fun rets => |==> (allocaRes cliTryDecryptHs_l2.allocas ab ∗
          matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
        (fun rets => |==> (allocaRes cliTryDecryptHs_l2.allocas ab ∗
          matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default)))
        0 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] := by
  intro abi ab a0 a1 a2 a3 a4 a5 a6 hab
  -- Keep retPost/tailPost opaque during the 8-stage composition to avoid unfolding abi.post in whnf!
  generalize hrp : (fun rets => |==> (allocaRes cliTryDecryptHs_l2.allocas ab ∗
    matchGprList 0 rets (fun _ => abi.post (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) default))) = rp
  have hRpBupd : ∀ rv, AtomSep.IPM.ElimBupd (rp rv) := fun rv => by rw [← hrp]; infer_instance
  ipm enter as [pers hctx, hpreAll, huAll]
  ipm have [pure hpre, hsret, hstate, hsAddr, hrAddr, hsmOwn, hcoins, hhw, hheap] consuming hpreAll by
    (by dsimp only [abi, tryDecryptMacFailSpec, tdRegsOfGprs]; exact Entails.rfl :
      abi.pre (tdRegsOfGprs [a0, a1, a2, a3, a4, a5, a6]) ⊢ _)
  rcases hpre with ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
    hsm_nz, hsm_al, hsm_addrs, hbd, hpath, hpa_tot, hsa_tot⟩
  change a0 = sretPtr at h0; change a1 = statePtr at h1; change a2 = senderPtr at h2
  change a3 = receiverPtr at h3; change a4 = smPtr at h4
  change a5.truncate 8 = messageTypeByte msgType at h5; change a6 = sessType at h6
  subst a0; subst a1; subst a2; subst a3; subst a4; subst a6
  rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, _, htr_all⟩
  rcases hpath with ⟨localIk, remoteIk, tr0, oldSc0, rk1_0, recvCk0, h32_0, rk2_0, sendCk0,
    rs'0, mkg0, rs2_0, spqrOut0, salt0, hloc_ok, hrem_ne, hrem_ok, htr0_ok, hrcs0_lt5,
    hfind0_none, hsc0_some, hcc1_0, hcc2_0, hdh0, hcmk0, hspqr0, hterm0, hsalt0, hmac0⟩
  ipm have ⟨smPad, [pure hsmP, hsmPqr, hsmCt, hsmSer, hsmPk, hsmAd, hsmC, hsmPc, hsmVer, hsmP7p]⟩ consuming hsmOwn by
    (by dsimp only [SignalMessageOwn]; exact Entails.rfl : SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)
  ipm have [haesHw, hspqrHw] consuming hhw by
    (by dsimp only [CliHwStorageInv]; exact Entails.rfl : CliHwStorageInv pl ⊢ _)
  have hrc_ex : (∃ tr, pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain := fun ⟨tr, htr⟩ => (htr_all _ tr htr).1
  have hmt_zext : (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = messageTypeByte msgType := by
    rw [show (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = a5.truncate 8 by bv_omega]; exact h5
  -- Stage 1: B0 → B8
  ipm goal apply by (td_blk0_to_8_ok E ab rp rp hab sretPtr statePtr senderPtr receiverPtr smPtr a5 sessType
    dqS dqR sd localIk remoteIk senderName senderDev32 recipientName recipientDev32
    hlik_len hrik_len hloc_ok hrem_ne hrem_ok)
  ipm frame
  ipm intro pure selfW, pure hself, [hu0_48, hsender, hu56b, hstate, hsAddr, hrAddr]
  -- Stage 2a: B8 → B45
  ipm goal apply by (td_blk8_to_45_ok E ab rp rp hab selfW sretPtr statePtr smPtr
    (BitVec.zeroExtend 64 (a5.truncate 32)) (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr senderPtr
    dqSm sd (evalIsSelfSend sd recipientName senderName) tr0 oldSc0 rk1_0 recvCk0 sm physAvail slotsAvail
    hself (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega)
    (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hrc_ex htr0_ok hfind0_none hsc0_some hcc1_0)
  ipm frame
  ipm intro pure pa2, pure sa2, pure hp2, [hu0_32, hrecv, hcnt, hu44, hsender, htrMid, hu472, hstate, hsmPk, hsmC, hheap]
  rcases hp2 with ⟨hpa2, hsa2⟩
  rcases htr_all _ tr0 htr0_ok with ⟨_, _, hmfj_fn, hdh_ok, hpqr_len, hpqr_val, _, hseed_lt, _, _, hvm, _, hcmk_ok, _, hcmk_dh⟩
  -- Stage 2b: B45 → B24
  ipm goal apply by (td_blk45_to_24_ok E ab rp rp hab sretPtr statePtr smPtr nextPtr
    (BitVec.zeroExtend 64 (a5.truncate 32)) dqSm dqTape tr0 oldSc0 sm rk1_0 rk2_0 recvCk0 sendCk0 tape pa2 sa2
    h32_0 hrcs0_lt5 hsc0_some hcc1_0 hcc2_0 hevict
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
  ipm frame
  ipm intro pure rs', pure pa3, pure sa3, pure hdhP, [hout24, hsmPk, hcoinsNext, hheap]
  rcases hdhP with ⟨hdh, hrs'C, hpa3, hsa3⟩
  have hpa3' : physAvail - (4 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa3 := by omega
  have hsa3' : slotsAvail - (4 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa3 := by omega
  clear hpa2 hsa2 hpa3 hsa3
  rw [hdh0] at hdh; injection hdh with hdh; injection hdh with hrs'; subst hrs'
  have hmfj' : rs'0.maxForwardJumps ≤ 25000 := by
    unfold evalDhRatchetStep at hdh0
    rw [hsc0_some] at hdh0; dsimp only at hdh0; rw [hcc1_0] at hdh0; dsimp only at hdh0
    rw [dite_eq_left h32_0, hcc2_0] at hdh0
    simp only [Option.some.injEq, Prod.mk.injEq] at hdh0
    rw [← hdh0.1]; exact hmfj_fn rfl
  let C34 : Td34Ctx pops :=
    { msgType32 := BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32)
      smPtr, sretPtr, statePtr, receiverPtr, senderPtr, dqS, dqR, dqSm, sm, smAddrs, smPad
      senderName, senderDev32, recipientName, recipientDev32
      hsret48, hsender_nz := hsend_nz, hsm_nz, hsm_al, hsm120 := hsmP.1, hsmPad := hsmP.2
      hsm_ser_lo, hsm_ser_hi, hsm_addrs, hsm_pqr, hsnd_sid, hrcp_sid, hvm }
  ipm have [hu0_32b, htr24, hu320_368, h688, h704, hu720b] consuming hout24 by
    (by dsimp only [td2bOut24, Td2bCtx.rckT16, Td2bCtx.rckD20]; rw [← hrs'C]; exact Entails.rfl :
      td2bOut24 m ab _ ⊢
        (|==> ptsToUninit (ab 0) 32) ∗
        TripleRatchetOwn m.Block (ab 0 + 56#64) .full { tr0 with ratchet := rs'0 } ∗
        ptsToUninit (ab 0 + 320#64) 368 ∗
        ptsTo (ab 0 + 688#64) .full ((keyToBytes32 recvCk0.key).drop 20 ++ leBytes32 recvCk0.index) ∗
        ptsTo (ab 0 + 704#64) .full ((keyToBytes32 recvCk0.key).take 16) ∗
        (|==> ptsToUninit (ab 0 + 720#64) 688))
  dsimp only [td2bWp24, Td2bCtx.rckMid4]
  -- Stage 3a: B24 → B25
  ipm goal apply by (td_blk24_to_25_ok E ab rp rp hab C34 recvCk0 pa3 sa3
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
  dsimp only [C34]; ipm frame
  ipm intro pure pa4, pure sa4, pure fmtBytes, pure hfmtP, [hu0_32, hrecv, hcnt, hu44, hsender,
    hu320_400, hck720, hu756_220, hfmtVec, hu1000_408, hsAddr, hheap]
  rcases hfmtP with ⟨hpa4, hsa4⟩
  have hpa4' : physAvail - (5 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 := by omega
  have hsa4' : slotsAvail - (5 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4 := by omega
  clear hpa3' hsa3' hpa4 hsa4
  -- Stage 3b: B25 → B35
  ipm goal apply by (td_blk25_to_35_ok E ab rp rp hab C34 { tr0 with ratchet := rs'0 } recvCk0 msgType fmtBytes pa4 sa4
    mkg0 rs2_0 (by dsimp only [C34]; rw [zext64_trunc32]; exact hmt_zext)
    (hdh_ok rs'0 recvCk0 hdh0) hmfj' hcmk_ok
    (hcmk_dh hfind0_none rs'0 recvCk0 msgType hdh0) (dhRatchetStep_seed_len_lt hseed_lt hdh0)
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hcmk0)
  ipm frame
  ipm intro pure pa5, pure sa5, pure fmtCap, pure fmtPtr, pure pad4, pure tail52, pure hcmkP,
    [hu0_28, hmt28, hcnt, htrParts, hu320_80, h400t, h404p, hmkgVec, h432c, h436p,
     hu488_232, hu720_36, h976, h984, h992, hfmtBs, hfmtRest, hsmPk, hheap]
  rcases hcmkP with ⟨hpa5, hsa5, hmkg_seed_lt, hp4, ht52, hfmt_le, hfmt_63, hfmt_nz⟩
  have hpa5' : physAvail - (5 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 + pops.consumeMkPhys) ≤ pa5 := by omega
  have hsa5' : slotsAvail - (5 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 + pops.consumeMkSlots) ≤ sa5 := by omega
  clear hpa4' hsa4' hpa5 hsa5
  -- Stage 3c: B35 → (B36) → B37
  ipm goal apply by (td_blk35_to_37_ok E ab rp rp C34 fmtPtr mkg0 fmtBytes pad4 tail52 fmtCap pa5 sa5
    hmkg_seed_lt hp4 ht52 hfmt_le hfmt_63 hfmt_nz)
  ipm frame
  ipm intro pure M, pure hMP, [hu0_16, h16mkg, hu24_4, h40mkg, hu320b, hmkgSlots, hu1280b, hheap]
  rcases hMP with ⟨hMmkg, hMpad4⟩
  -- Stage 4a: B37 → B38
  ipm have [hrs2, hpqr, hlik, hrik] consuming htrParts by
    (by dsimp only [td34TrParts]; exact Entails.rfl : td34TrParts m ab { tr0 with ratchet := rs'0 } rs2_0 ⊢ _)
  subst pad4
  ipm goal apply by (td_blk37_to_38_ok E ab rp rp hab C34 M { tr0 with ratchet := rs'0 } spqrOut0 pa5 sa5
    hpqr_len hpqr_val (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega)
    (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hspqr0 hterm0)
  dsimp only [C34]; ipm frame
  ipm intro pure spqrPtr, pure spqrCap, pure pa6, pure sa6, pure hspqrP,
    [hpqr, hu320_784, h1280, h1288, h1296, hpqOpt, hu1328, hspBack, hsmPqr, hspqrHw, hheap]
  rcases hspqrP with ⟨hspqr_le, hspqr_63, hspqr_nz, hpa6, hsa6⟩
  have hpa6' : physAvail - (5 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 + pops.consumeMkPhys + pops.spqrRecvPhys) ≤ pa6 := by omega
  have hsa6' : slotsAvail - (5 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 + pops.consumeMkSlots + pops.spqrRecvSlots) ≤ sa6 := by omega
  clear hpa5' hsa5' hpa6 hsa6
  -- Stage 4b: B38 → B39 → B55 → ... → B21 → rp []
  ipm goal apply by (@td_blk38_to_55_ok _ _ _ _ _ _ _ _ _ E ab rp rp hRpBupd hab C34 M spqrPtr { tr0 with ratchet := rs'0 } rs2_0
    spqrOut0 spqrCap salt0 pa6 sa6 hspqr_le hspqr_63 hspqr_nz hsalt0
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega)
    (by rw [hMmkg]; exact hmac0))
  dsimp only [C34, td34TrParts, SmUnpacked]; ipm frame
  ipm intro pure pa', pure sa', pure herrP, [hspe, hsAddr, hrAddr, hsmOwn, hheap, huAll1408]
  rcases herrP with ⟨hpa', hsa'⟩
  rw [← hrp]
  dsimp only [abi, tryDecryptMacFailSpec, tdRegsOfGprs, matchGprList]
  ipm update intro
  ipm goal split left [huAll1408]
  · ipm goal apply by (td_allocaRes_of_u1408 ab hab); ipm goal exact huAll1408
  ipm goal exists pa', sa', (pops.trSessionAfter sd), (nextPtr + 32#64), (tape.drop 32)
  ipm goal split
  · exact ⟨by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega,
      by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega⟩
  dsimp only [CliHwStorageInv]; ipm frame

/-- Narrow-context `AbiCallOk` contract for `try_decrypt_with_state<Coins>` on
the MAC-failure path, preserving `MacFailSpeOwn` (`tag = 24 ≠ 23`). -/
theorem try_decrypt_with_state_mac_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  td_v5_lift m pops
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (td_ctx_code hctx)
    (Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers tryDecryptWithStateAtom.id)))
    (by dsimp only [tryDecryptMacFailSpec, tryDecryptStackNeed, tdMcs, cliTryDecryptHs_hints]; omega)
    (fun _ => rfl) (fun _ _ => rfl)
    (td_v5_mac_fail_ok ⟨hpl, hndef_mc, hctx, hrt, hm, pext, hfmt_ok, hmlkem⟩
      sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
      tape physAvail slotsAvail hevict)

end BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr
