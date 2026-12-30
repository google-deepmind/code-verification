/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Part 2a: `try_decrypt_with_state` & `Ok` Commit (`Cli.HandshakeDecryptPrekey3a`)

ProofLib V5 proof of `mdp_try_decrypt_at_b296` (`b296 → b297 → b301 → b557 → b560 → b562 → b563`
on `Ok(pt, sd'')`, and `b296 → b507 → ... → b565` on `.err` via `HandshakeDecryptPrekey3a3`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a

open Arm64 (word32OfBytesLE word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro sepImp_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open ProofLib.V4 (AllocaId Val wpBlockStep wpBlockTerm wpBlockTerm_eq_step wpTerm envGet)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch wpBlockTerm_bupd_of_absorbs_false)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord resultOkNeg2Word
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn RustVecU8Own
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PreKeySignalMessageOwn PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (cliAddressOwn_to_protocolAddressOwn
  protocolAddressOwn_to_cliAddressOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (setSessionStateRawSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_vecU8)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (TryDecryptWithStateBounded
  evalTryDecryptWithState tryDecryptPhysCost tryDecryptSlotsCost tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128
  relocAt_of_relocHead relocHead_sessionStructure)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (evalTryDecryptWithState_dev32_eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  sepImp_mp_swap split_ptsTo_word32 forget_ptsTo_len u_split_ab u_reclaim8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdpSymAddr_19 mdp_wpOps_elimBupd_pures
  u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (relocHead_speVal_not_dup23)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3 (mdp_try_decrypt_err_dup_b507
  mdp_try_decrypt_err_gen_b507)

attribute [local irreducible] CliHwStorageInv

private def HeldCtx (P : SepProp) : SepProp := P

private theorem split_vec24_4_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) h, split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

local instance instMdpElimBupdBlk556 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 556 args) :=
  ⟨wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (P := MidProg.empty)
    (ext := mdpEnvCtx pl ctx m pops sops) (cfg := { tlsBase := 0#64 })
    (fn := cliHsMsgDecryptPrekey_l1) (ab := ab) (post := retPost) (tailPost := tailPost)
    (onExit := fun o _ => onExit o) (fuel := 16) (blkId := 556) (args := args) (by decide +kernel)⟩

local instance instMdpElimBupdBlk508 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 508 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 96#64, []), (.bin .add .w64, [6, 0])] .w128 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk507 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 507 args) := by
  refine ⟨?_⟩
  let A := progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)
  change (|==> wpBlockTerm A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 507 args) ⊢
    wpBlockTerm A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 507 args
  rw [wpBlockTerm_eq_step A .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 507 args]
  have hBlk : cliHsMsgDecryptPrekey_l1.blocks[507]? = some
      { params := List.replicate 8 (.int .w64),
        ops := ([(.const .w64 6#64, []), (.allocaAddr 0 896, []), (.const .w64 32768#64, []),
          (.insertBits .w64 48 16, [2, 0]), (.const .w64 17#64, []), (.bin .add .w64, [1, 0]),
          (.bin .sub .w64, [13, 0]), (.const .w64 0#64, []), (.cmp .slt .w64, [1, 0]),
          (.cmp .eq .w64, [2, 1]), (.cmp .uge .w64, [17, 4]), (.ovf .subS .w64, [18, 5])].map fun p => .pure p.1 p.2),
        term := .condBr 2 556 [18, 17, 10, 16, 15, 6] 508 [18, 17, 10, 16, 15, 14, 13, 12, 6] } := rfl
  dsimp only [wpBlockStep]; rw [hBlk]; dsimp only
  have hLeak : A.emitLeak .erased (.blockEntry 507) = emp := rfl
  rw [hLeak]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _
  rw [emp_sepConj]
  refine (mdp_wpOps_elimBupd_pures (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops) (ab := ab) (fun env' => ?_) _ _).elim_bupd
  dsimp only [wpTerm]
  have hL2 : A.emitLeak .erased (.branch 507 (envGet env' 2).asBool) = emp := rfl
  rw [hL2]
  change AtomSep.IPM.ElimBupd (emp ∗ _)
  rw [emp_sepConj]
  split
  · exact instMdpElimBupdBlk556 (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)
  · exact instMdpElimBupdBlk508 (pl := pl) (ctx := ctx) (m := m) (pops := pops) (sops := sops)

local instance instMdpElimBupdBlk563 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 563 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.allocaAddr 0 624, [])] .w32 0 _ (by rfl) (by rfl)

set_option maxHeartbeats 600000 in
theorem mdp_try_decrypt_at_b296 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {nextPtr v29 v24 v21 v22 v23 : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    (ha : MdpArgsValid a)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded F K pops sd pm.message rName lName tape)
    (htd_pred : pops.tryDecryptPred sd pm.message .preKey rName rDev lName lDev tape)
    (hset : pops.allowSetSessionState)
    (hpa : tryDecryptPhysCost pops pm.message.ciphertext.length + pops.callPhys + mallocPhysCost 17 ≤ pa)
    (hsa : tryDecryptSlotsCost pops pm.message.ciphertext.length + pops.callSlots + mallocSlotsCost 17 ≤ sa) :
    let res := evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
      lName (lDev.zeroExtend 32) tape
    (ctx ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
     ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
     ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsToUninit (ab 0 + 0x280#64) 48 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗
     ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 344 ∗
     ptsToUninit (ab 0 + 0x940#64) 48 ∗
     SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sd ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
     CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
     CoinsState pl dqTape nextPtr tape ∗
     CliHwStorageInv pl ∗
     (if res.isPanic then abortP else emp) ∗
     m.Heap pa sa ∗
     (match res with
      | .panic => emp
      | .err =>
        ∀ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' tail40 : List (BitVec 8)),
          (⌜pa - tryDecryptPhysCost pops pm.message.ciphertext.length - pops.callPhys - mallocPhysCost 17 ≤ pa' ∧
            sa - tryDecryptSlotsCost pops pm.message.ciphertext.length - pops.callSlots - mallocSlotsCost 17 ≤ sa' ∧
            tail40.length = 40⌝ ∗
           ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
           PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
           ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
           ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
           ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
           ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
           ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
           ptsToUninit (ab 0 + 0x260#64) 20 ∗
           ptsToUninit (ab 0 + 0x280#64) 48 ∗
           ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
           ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗
           ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
           ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
           ptsToUninit (ab 0 + 0x3f0#64) 344 ∗
           ptsToUninit (ab 0 + 0x940#64) 48 ∗
           ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
           PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
           CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
           CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
           CoinsState pl dqTape np' tp' ∗
           CliHwStorageInv pl ∗
           m.Heap pa' sa') -∗ retPost []
      | .ok (pt, sd'') =>
        ∀ₛ (pa1 sa1 : Nat) (np' : BitVec 64) (tp' vecBs24 : List (BitVec 8)),
          (⌜pa - tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa1 ∧
            sa - tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa1 ∧
            vecBs24.length = 24⌝ ∗
           ctx ∗
           SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
           ptsToUninit a.pollSretPtr 48 ∗
           ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
           ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
           ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
           ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
           ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
           ptsToU128 (ab 0 + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
           ptsToU32 (ab 0 + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
           ptsToUninit (ab 0 + 0x280#64) 48 ∗
           ptsToUninit (ab 0 + 0x380#64) 36 ∗
           ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗
           ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
           ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
           ptsToUninit (ab 0 + 0x3f0#64) 344 ∗
           ptsToUninit (ab 0 + 0x940#64) 48 ∗
           ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
           (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
             RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt) ∗
           PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
           CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
           CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
           CoinsState pl dqTape np' tp' ∗
           CliHwStorageInv pl ∗
           m.Heap pa1 sa1) -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 563
            [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
             .int .w64 (ab 0 + 0x220#64), .int .w64 a.cxPtr,
             .int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE vecBs24 0))])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 296
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
       .int .w64 v29, .int .w64 v24, .int .w64 v21, .int .w64 v22, .int .w64 v23] := by
  intro res
  have h280_nz : ab 0 + 0x280#64 ≠ 0#64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h280_al : (ab 0 + 0x280#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h280_48 : (ab 0 + 0x280#64).toNat + 48 ≤ 2 ^ 64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h3f0_344 : (ab 0 + 0x3f0#64).toNat + 344 ≤ 2 ^ 64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have haa0_nz : ab 0 + 0xaa0#64 ≠ 0#64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have haa0_al : (ab 0 + 0xaa0#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have haa0_344 : (ab 0 + 0xaa0#64).toNat + 344 ≤ 2 ^ 64 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  rcases ha with ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, ha_rest⟩
  have ha_valid : MdpArgsValid a := ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, ha_rest⟩
  have hlog_eq : MaxLogOffCtx pl = ptsToU64 ((progArch arm64V4Arch .erased MidProg.empty
      (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
      (mdpEnvCtx pl ctx m pops sops) 19) .discarded 0#64 := by
    dsimp only [MaxLogOffCtx]; rw [← mdpSymAddr_19 pl]; rfl
  have hheld_log : HeldCtx ctx ⊢ HeldCtx ctx ∗ MaxLogOffCtx pl := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ E.hproto.maxLogOff)
  ipm enter as [hctx, hrec, hsret, hst, h68, h88, ha8, hc0, hu260, hu280, hu380, h3b0, h3bc,
    h3d8, h3e0, h3e8, hu3f0, hu940, hss, hpm, hrem, hloc, hcoins, hhw, habort, hheap, hcont]
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  -- Unpack CliAddressOwn & PreKeySignalMessageOwn for try_decrypt_with_state
  ipm have hrem_p consuming [hrem] by cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev
  ipm have ⟨pure rDev32, pure hr32, hrem_pa⟩ from hyp hrem_p
  ipm have hloc_p consuming [hloc] by cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev
  ipm have ⟨pure lDev32, pure hl32, hloc_pa⟩ from hyp hloc_p
  ipm have hpm_u consuming [hpm] by
    (by dsimp only [PreKeySignalMessageOwn]; exact Entails.rfl :
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ pad7Pm : List (BitVec 8),
        ⌜a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧ pad7Pm.length = 7⌝ ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm)
  ipm have ⟨pure pad7Pm, pure hpm_p, hsm, hpkid, hser, hkp, hbk, hik, hreg, hspk, hmv, hpad7⟩ from hyp hpm_u
  rcases hpm_p with ⟨_, hpad7Pm⟩
  have heval_eq := evalTryDecryptWithState_dev32_eq F K pops sd pm.message .preKey
    rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  have hrepack_env :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32 ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.ProtocolAddressOwn m.Block a.localAddrPtr dqL lName lDev32) ⊢
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       CliAddressOwn m.Block a.localAddrPtr dqL lName lDev) := by
    have hrA := hr32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev32
    have hlA := hl32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqL lName lDev32
    have hpm' : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      exact pure_sepConj_intro_left ⟨hct_248, hpad7Pm⟩ (by sep_perm)
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hpm')
        (sepConj_mono_right _ (AtomSep.sepConj_mono hrA hlA)))
  -- Step b296 up to call sym=38 (try_decrypt_with_state)
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 38, 20, 7, 0, E.htry (ab 0 + 0x280#64) (ab 0 + 0xaa0#64) a.remoteAddrPtr a.localAddrPtr a.ctPtr nextPtr
    dqR dqL dqCt dqTape sd pm.message innerAddrs .preKey 0#64 rName rDev32 lName lDev32 tape pa sa,
    tryDecryptWithStateSpec, [hu280, hss, hrem_pa, hloc_pa, hsm, hcoins, hhw, hheap, habort] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, h280_nz, h280_al, h280_48, haa0_nz, haa0_al,
        hrem_nz, hrem_al, hloc_nz, hloc_al, hct_nz, hct_al, hsm_addrs, htry_bnd, ?_, by omega, by omega⟩
      rw [hr32, hl32]; exact htd_pred
    · rw [heval_eq]; ipm frame
  ipm intro htry_post
  dsimp only [res]
  rw [heval_eq]
  -- Branch on res = evalTryDecryptWithState ...
  cases hres : evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
      lName (lDev.zeroExtend 32) tape with
  | panic =>
    dsimp only
    ipm have pure hfalse from hyp htry_post
    exact False.elim hfalse
  | err =>
    dsimp only
    ipm have ⟨pure pa1, pure sa1, pure sdErr, pure np', pure tp', pure hpost_p,
      hres_out, hssErr, hrem_pa, hloc_pa, hsm, hcoins', hhw', hheap1⟩ from hyp htry_post
    rcases hpost_p with ⟨hpa1, hsa1⟩
    ipm have [hpm', hrem', hloc'] consuming [hsm, hpkid, hser, hkp, hbk, hik, hreg, hspk, hmv, hpad7, hrem_pa, hloc_pa] by hrepack_env
    ipm have hrv_e consuming [hres_out] by
      (by dsimp only [PollReadyVecResultOwn, SignalProtocolErrorAnyOwn]; exact Entails.rfl :
        PollReadyVecResultOwn m.Block (ab 0 + 0x280#64) none ⊢
        ∃ₛ rv, SignalProtocolErrorValOwn m.Block (ab 0 + 0x280#64) .full rv)
    ipm have ⟨pure rv, hrv⟩ from hyp hrv_e
    by_cases hdup : ∃ pl40, rv = .copy 23 pl40
    · rcases hdup with ⟨pl40, rfl⟩
      ipm have hrv_u consuming [hrv] by
        (by
          dsimp only [SignalProtocolErrorValOwn]
          rw [show speTagBaseWord + BitVec.ofNat 64 23 = 0x8000000000000017#64 from rfl,
              show (ab 0 + 0x280#64) + 8#64 = ab 0 + 0x288#64 by bv_omega]
          exact Entails.rfl :
          SignalProtocolErrorValOwn m.Block (ab 0 + 0x280#64) .full (.copy 23 pl40) ⊢
          ⌜(ab 0 + 0x280#64).toNat + 48 ≤ 2 ^ 64 ∧ LibsignalBinary.Proofs.Protocol.DefsLayout.isSpeCopyTag 23 = true ∧ pl40.length = 40⌝ ∗
          ptsToU64 (ab 0 + 0x280#64) .full 0x8000000000000017#64 ∗ ptsTo (ab 0 + 0x288#64) .full pl40)
      ipm have [pure hdup_p, hw0, hpl40] from hyp hrv_u
      rcases hdup_p with ⟨_, _, hl40⟩
      -- Finish b296 -> b507 (0x8000000000000017 + 2 ≠ 0)
      v5_ipm_do prog_steps
      simp only [show (!(0x8000000000000017#64 + 2#64 == 0#64)) = true by decide, ↓reduceIte]
      -- Reclaim ab 0 + 0x280 (8B) using ElimBupd on b507
      ipm update hu280_8 consuming [hw0] by u_reclaim8 _ _
      ipm goal apply by mdp_try_decrypt_err_dup_b507 E ab retPost tailPost a (pa := pa1) (sa := sa1)
        (pl40 := pl40) (v28 := a.cxPtr) (v29 := v29) (v24 := v24) (v22 := v22)
        (prev := prev) (sd := sd) (sdErr := sdErr) ha_valid hl40
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hst]; · ipm goal exact hst
      ipm goal split left [hu260]; · ipm goal exact hu260
      ipm goal split left [hpl40]; · ipm goal exact hpl40
      ipm goal split left [hu380]; · ipm goal exact hu380
      ipm goal split left [h3d8]; · ipm goal exact h3d8
      ipm goal split left [h3e0]; · ipm goal exact h3e0
      ipm goal split left [h3e8]; · ipm goal exact h3e8
      ipm goal split left [hssErr]; · ipm goal exact hssErr
      ipm goal split left [hheap1]; · ipm goal exact hheap1
      ipm intro hfin
      ipm have [hurec, hpoll, hst1, hu260', hu288_40, h380', hu3d8_24, huaa0, hheap2] from hyp hfin
      ipm have hu280_48 consuming [hu280_8, hu288_40] by
        Entails.of_eq (uninit_merge_off (ab 0) 0x280 8 40 0x288 48)
      ipm have hcont1 consuming [hcont] by AtomSep.sepForall_elim _ pa1
      ipm have hcont2 consuming [hcont1] by AtomSep.sepForall_elim _ sa1
      ipm have hcont3 consuming [hcont2] by AtomSep.sepForall_elim _ np'
      ipm have hcont4 consuming [hcont3] by AtomSep.sepForall_elim _ tp'
      ipm have hcont5 consuming [hcont4] by AtomSep.sepForall_elim _ pl40
      ipm goal apply hyp hcont5
      ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega, hl40⟩
      ipm frame
    · have hnot : ∀ pl40, rv ≠ .copy 23 pl40 := fun pl40 h => hdup ⟨pl40, h⟩
      ipm have hrel consuming [hrv] by
        relocHead_speVal_not_dup23 m.Block rv hnot (ab 0 + 0x280#64) (ab 0 + 0x280#64) h280_48
      ipm have ⟨pure w0, pure bs40, pure hw0_p, hw0, hbs40, hrvW⟩ from hyp hrel
      rcases hw0_p with ⟨⟨⟨hw0_nr, _⟩, hw0_ne23⟩, hl40⟩
      rw [show (ab 0 + 0x280#64) + 8#64 = ab 0 + 0x288#64 by bv_omega] at *
      have hne_neg2 : (w0 + 2#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact hw0_nr (by unfold resultOkNeg2Word; bv_omega)
      -- Finish b296 -> b507
      v5_ipm_do prog_steps
      rw [hne_neg2]; simp only [Bool.not_false, ↓reduceIte]
      ipm have hspeW consuming [hrvW] by
        (show ((ptsToU64 (ab 0 + 0x280#64) .full w0 ∗ ptsTo (ab 0 + 0x288#64) .full bs40) -∗
            SignalProtocolErrorValOwn m.Block (ab 0 + 0x280#64) .full rv) ⊢
            ((ptsToU64 (ab 0 + 0x280#64) .full w0 ∗ ptsTo (ab 0 + 0x288#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block (ab 0 + 0x280#64) .full) by
          refine sepImp_intro ?_
          exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (Entails.trans (sepImp_mp_swap _ _) (sepExists_intro _ rv)))
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      ipm goal apply by mdp_try_decrypt_err_gen_b507 E hab retPost tailPost a (pa := pa1) (sa := sa1)
        (w0 := w0) (v28 := a.cxPtr) (v29 := v29) (v24 := v24) (v22 := v22) (bs40 := bs40)
        (prev := prev) (sd := sd) (sdErr := sdErr) ha_valid (by omega) (by omega) hw0_ne23 hl40
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hst]; · ipm goal exact hst
      ipm goal split left [hu260]; · ipm goal exact hu260
      ipm goal split left [hw0]; · ipm goal exact hw0
      ipm goal split left [hbs40]; · ipm goal exact hbs40
      ipm goal split left [hspeW]; · ipm goal exact hspeW
      ipm goal split left [hu380]; · ipm goal exact hu380
      ipm goal split left [h3bc]; · ipm goal exact h3bc
      ipm goal split left [h3d8]; · ipm goal exact h3d8
      ipm goal split left [h3e0]; · ipm goal exact h3e0
      ipm goal split left [h3e8]; · ipm goal exact h3e8
      ipm goal split left [hu940]; · ipm goal exact hu940
      ipm goal split left [hssErr]; · ipm goal exact hssErr
      ipm goal split left [hheap1]; · ipm goal exact hheap1
      ipm intro pure pa'; ipm intro pure sa'; ipm intro pure tail40; ipm intro hfin
      ipm have [pure hfin_p, hurec, hpoll, hst1, hu260', hu280', h380', h3bc', hu3d8_24, hu940', huaa0, hheap2] from hyp hfin
      rcases hfin_p with ⟨hpa', hsa', ht40⟩
      ipm have hcont1 consuming [hcont] by AtomSep.sepForall_elim _ pa'
      ipm have hcont2 consuming [hcont1] by AtomSep.sepForall_elim _ sa'
      ipm have hcont3 consuming [hcont2] by AtomSep.sepForall_elim _ np'
      ipm have hcont4 consuming [hcont3] by AtomSep.sepForall_elim _ tp'
      ipm have hcont5 consuming [hcont4] by AtomSep.sepForall_elim _ tail40
      ipm goal apply hyp hcont5
      ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
      ipm frame
  | ok p =>
    rcases p with ⟨pt, sd''⟩
    dsimp only
    ipm have ⟨pure pa1, pure sa1, pure np', pure tp', pure hpost_p,
      hres_out, hss'', hrem_pa, hloc_pa, hsm, hcoins', hhw', hheap1⟩ from hyp htry_post
    rcases hpost_p with ⟨hpa1, hsa1⟩
    ipm have [hpm', hrem', hloc'] consuming [hsm, hpkid, hser, hkp, hbk, hik, hreg, hspk, hmv, hpad7, hrem_pa, hloc_pa] by hrepack_env
    ipm have hok_u consuming [hres_out] by
      (by
        dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
        rw [show (ab 0 + 0x280#64) + 8#64 = ab 0 + 0x288#64 by bv_omega,
            show (ab 0 + 0x280#64) + 32#64 = ab 0 + 0x2a0#64 by bv_omega]
        exact Entails.rfl :
        PollReadyVecResultOwn m.Block (ab 0 + 0x280#64) (some pt) ⊢
        ∃ₛ tail16Ok : List (BitVec 8),
          ⌜(ab 0 + 0x280#64).toNat + 48 ≤ 2 ^ 64 ∧ tail16Ok.length = 16⌝ ∗
          ptsToU64 (ab 0 + 0x280#64) .full (-2#64) ∗
          RustVecU8Own m.Block (ab 0 + 0x288#64) .full pt ∗
          ptsTo (ab 0 + 0x2a0#64) .full tail16Ok)
    ipm have ⟨pure tail16Ok, pure hok_p, hw0_ok, hpt_vec, htail16⟩ from hyp hok_u
    rcases hok_p with ⟨_, htail16Ok⟩
    -- Finish b296 -> b297 -> b301
    v5_ipm_do prog_steps
    simp only [show (!(-2#64 + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    ipm have [hheld, hlog_r] consuming [hheld] by hheld_log
    ipm have hlog_s consuming [hlog_r] by Entails.of_eq hlog_eq
    v5_ipm_do prog_steps_block
    -- Relocate sd'' from ab 0 + 0xaa0 to ab 0 + 0x3f0 for memcpy + set_session_state
    ipm have hrel_ss consuming [hss''] by
      (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
        (ab 0 + 0xaa0#64) (ab 0 + 0x3f0#64) h3f0_344
    ipm have ⟨pure ssBs344, pure hss344, hss_src, hss_wand⟩ from hyp hrel_ss
    -- Step b301: memcpy (sym=0 cc=3, 3 args, 1 ret) + set_session_state (sym=47 cc=21, 2 args, 0 rets) -> b557
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 0, 3, 3, 1, hrm_memcpy_uninit_ok .full ssBs344 E.hpl E.hctx,
      memcpyUninitSpec, [hu3f0, hss_src] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hss344, h3f0_344, haa0_344⟩
      · ipm frame
    ipm intro pure _r0; ipm intro hmc_post
    ipm have [hss_dst, hss_src', _hret0] from hyp hmc_post
    ipm have hss_new consuming [hss_dst, hss_wand] by sepImp_mp_swap _ _
    v5_ipm_do prog_steps
    mdp_exec 47, 21, 2, 0, E.hproto.session_record_set_state_ok hset (a.futPtr + 0xe0#64) (ab 0 + 0x3f0#64)
      prev (some sd) sd'' pa1 sa1,
      setSessionStateRawSpec, [hrec, hss_new, hheap1] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl⟩
      ipm frame
    ipm intro hset_post
    ipm have [hrec_new, hu3f0', hheap2] from hyp hset_post
    -- Relocate pt Vec<u8> from ab 0 + 0x288 to a.futPtr + 0x280, then step b301 -> b557 -> b560 -> b562 -> b563!
    ipm have hrel_pt consuming [hpt_vec] by
      reloc_vecU8 m.Block .full pt (ab 0 + 0x288#64) (a.futPtr + 0x280#64) (by bv_omega)
    ipm have ⟨pure vecBs24, pure hvec24, hvec_pts, hvec_wand⟩ from hyp hrel_pt
    ipm have [hv0, hv4, hv20] consuming [hvec_pts] by
      Entails.of_eq (by
        have h := split_vec24_4_16_4 (ab 0 + 0x288#64) hvec24
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)
    ipm have [hu260_16, hu270_4] consuming [hu260] by u_split_ab (ab 0) 0x260 16 4 0x270
    v5_ipm_do prog_steps
    simp only [show (!(18446744073709551614#64 + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Val.encodeLE, Val.asInt, Val.as128, ↓reduceDIte] at *
    -- Now at b563 (ElimBupd)! Reclaim ab 0 + 0x280..0x2b0 (48B), 0x3d8..0x3f0 (24B), 0xaa0..0xbf8 (344B)
    ipm update hu280_8 consuming [hw0_ok] by u_reclaim8 _ _
    ipm update hu288_4 consuming [hv0] by u_reclaim4 _ _
    ipm update hu28c_16 consuming [hv4] by u_reclaim16 _ _
    ipm update hu29c_4 consuming [hv20] by u_reclaim4 _ _
    ipm update hu2a0_16 consuming [htail16] by forget_ptsTo_len (ab 0 + 0x2a0#64) tail16Ok 16 htail16Ok
    ipm update hu3d8_8 consuming [h3d8] by u_reclaim8 _ _
    ipm update hu3e0_8 consuming [h3e0] by u_reclaim8 _ _
    ipm update hu3e8_8 consuming [h3e8] by u_reclaim8 _ _
    ipm update huaa0_344 consuming [hss_src'] by forget_ptsTo_len (ab 0 + 0xaa0#64) ssBs344 344 hss344
    ipm have hu280_12 consuming [hu280_8, hu288_4] by Entails.of_eq (uninit_merge_off (ab 0) 0x280 8 4 0x288 12)
    ipm have hu280_28 consuming [hu280_12, hu28c_16] by Entails.of_eq (uninit_merge_off (ab 0) 0x280 12 16 0x28c 28)
    ipm have hu280_32 consuming [hu280_28, hu29c_4] by Entails.of_eq (uninit_merge_off (ab 0) 0x280 28 4 0x29c 32)
    ipm have hu280_48 consuming [hu280_32, hu2a0_16] by Entails.of_eq (uninit_merge_off (ab 0) 0x280 32 16 0x2a0 48)
    ipm have hu3d8_16 consuming [hu3d8_8, hu3e0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 8 8 0x3e0 16)
    ipm have hu3d8_24 consuming [hu3d8_16, hu3e8_8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 16 8 0x3e8 24)
    ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
    ipm have hcont1 consuming [hcont] by AtomSep.sepForall_elim _ pa1
    ipm have hcont2 consuming [hcont1] by AtomSep.sepForall_elim _ sa1
    ipm have hcont3 consuming [hcont2] by AtomSep.sepForall_elim _ np'
    ipm have hcont4 consuming [hcont3] by AtomSep.sepForall_elim _ tp'
    ipm have hcont5 consuming [hcont4] by AtomSep.sepForall_elim _ vecBs24
    ipm goal apply hyp hcont5
    ipm goal split left []; · ipm goal pure; exact ⟨hpa1, hsa1, hvec24⟩
    dsimp only [HeldCtx, ptsToU128, ptsToU32]
    ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a
