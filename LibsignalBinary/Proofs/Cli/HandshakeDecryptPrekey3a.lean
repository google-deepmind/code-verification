/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Part 2a: `try_decrypt_with_state` & `Ok` Commit (`Cli.HandshakeDecryptPrekey3a`)

Proves `mdp_try_decrypt_at_1c68` (`+0x1c68 -> +0x3508` on `Ok(pt, sd'')` and `-> +0x35bc` on `.err`
via `HandshakeDecryptPrekey3a3`) and re-exports `HandshakeDecryptPrekey3a1..3a3` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved AbiCallOk
  Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro sepImp_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord resultOkNeg2Word
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn RustVecU8Own
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PreKeySignalMessageOwn PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (cliAddressOwn_to_protocolAddressOwn
  protocolAddressOwn_to_cliAddressOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom tryDecryptWithStateAtom
  hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_contradict_false reloc_vecU8)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (TryDecryptWithStateBounded
  evalTryDecryptWithState tryDecryptPhysCost tryDecryptSlotsCost tryDecryptWithStateSpec
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128
  relocAt_of_relocHead relocHead_sessionStructure)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (evalTryDecryptWithState_dev32_eq
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  sepImp_mp_swap split_ptsTo_word32 liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock MdpPostCloneStackOwn
  reaches_with_maxLogSub uninit_merge reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (mdpWin1c68Atom mdpWin1d90Atom
  mdpWin34a4Atom mdpWin1c68Atom_ok mdpWin1d90Atom_ok mdpWin34a4Atom_ok relocHead_speVal_not_dup23)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3 (mdp_try_decrypt_err_dup_2d30
  mdp_try_decrypt_err_gen_2d30)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30
  tryDecryptWithStateSpec_frameX16 tryDecryptWithStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

private theorem split_vec24_4_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) h, split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 400000 in
theorem mdp_try_decrypt_at_1c68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (htry : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqTape : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {pko20 : List (BitVec 8)} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 432 + HandshakeTryDecrypt0.tryDecryptStackNeed m pops + pops.callStack +
      m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (htry_bnd : TryDecryptWithStateBounded F K pops sd pm.message rName lName tape)
    (htd_pred : pops.tryDecryptPred sd pm.message .preKey rName rDev lName lDev tape)
    (hset : pops.allowSetSessionState)
    (hpa : tryDecryptPhysCost pops pm.message.ciphertext.length + pops.callPhys + mallocPhysCost 17 ≤ pa)
    (hsa : tryDecryptSlotsCost pops pm.message.ciphertext.length + pops.callSlots + mallocSlotsCost 17 ≤ sa)
    (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand_err :
      evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
        lName (lDev.zeroExtend 32) tape = .err →
      ∀ pa' sa' np' tp',
        pa - tryDecryptPhysCost pops pm.message.ciphertext.length - pops.callPhys - mallocPhysCost 17 ≤ pa' →
        sa - tryDecryptSlotsCost pops pm.message.ciphertext.length - pops.callSlots - mallocSlotsCost 17 ≤ sa' →
        (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
          ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
          ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ m.Heap pa' sa') ∗ Frame ⊢ Out)
    (hok : ∀ pt sd'' pa1 sa1 np' tp' vecBs24 (rOk : MachineRegs),
      evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
        lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') →
      pa - tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa1 →
      sa - tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa1 →
      vecBs24.length = 24 →
      rOk.sp = rb0.sp - 0xcf0#64 → rOk.x19 = a.futPtr → rOk.x20 = a.pollSretPtr →
      rOk.x22.truncate 32 = word32OfBytesLE vecBs24 0 → rOk.x23 = resultOkNeg2Word →
      rOk.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOk.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 →
      rOk.x28 = a.cxPtr → SimdV10To15Eq rb0 rOk →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3508#64)
        (ctx ∗ regsOwn rOk ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
          ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
          ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
          ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
          ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (spF + 0xc8#64) 0x198 ∗
          ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
          ptsToU32 (spF + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
          ptsToUninit (spF + 0x274#64) 0x13c ∗
          ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
          ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
          ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
          ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
          ptsToUninit (spF + 0x3d8#64) 0x8a8 ∗
          (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
            RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt) ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa1 sa1 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out)) :
    let spF := rb0.sp - 0xcf0#64
    let res := evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
      lName (lDev.zeroExtend 32) tape
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c68#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        MdpPostCloneStackOwn m spF a pm sd ∗
        (if res.isPanic then abortPre else emp) ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF res; dsimp only [MdpPostCloneStackOwn]
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h280_nz : spF + 0x280#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have h280_al : (spF + 0x280#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h280_48 : (spF + 0x280#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have haa0_nz : spF + 0xaa0#64 ≠ 0#64 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  rcases ha with ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, ha_rest⟩
  have ha_valid : MdpArgsValid a := ⟨hs1, hs2, hs3, hf1, hf2, hf3, hcx1, hcx2, hcx3, hct_nz, hct_al, hct_248,
    hrem_nz, hrem_al, hloc_nz, hloc_al, ha_rest⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqR rName rDev]
  sym_open_inv as ⟨rDev32, hr32⟩
  sep_rw [cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqL lName lDev]
  sym_open_inv as ⟨lDev32, hl32⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, _, hpad7Pm⟩
  sep_rw [← uninit_merge_off spF 0xc8 0x1b8 0x130 0x280 0x2e8,
    ← uninit_merge_off spF 0x280 48 0x100 0x2b0 0x130]
  have heval_eq := evalTryDecryptWithState_dev32_eq F K pops sd pm.message .preKey
    rName rDev32 rDev lName lDev32 lDev tape hr32 hl32
  refine reaches_with_maxLogSub mdpWin1c68Atom 0x1c68 hlog (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin1c68Atom 0x1c68 0 hpl hctx mdpWin1c68Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
  have _ := hsub; have _ := hno_ven mdpWin1c68Atom.id 0x1c
  have _ := hspF_al; have _ := hrem
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx27 ⊢; rw [hsp, hx19, hx20, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 7
  have hpure_try : ((rb0.sp - 0xcf0#64) + 0x280#64) ≠ 0#64 ∧
      ((rb0.sp - 0xcf0#64) + 0x280#64).toNat % 8 = 0 ∧
      ((rb0.sp - 0xcf0#64) + 0x280#64).toNat + 48 ≤ 2 ^ 64 ∧
      ((rb0.sp - 0xcf0#64) + 0xaa0#64) ≠ 0#64 ∧ ((rb0.sp - 0xcf0#64) + 0xaa0#64).toNat % 8 = 0 ∧
      a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧
      a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
      a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧
      innerAddrs = pm.message.addresses ∧
      TryDecryptWithStateBounded F K pops sd pm.message rName lName tape ∧
      pops.tryDecryptPred sd pm.message .preKey rName (rDev32.truncate 8) lName (lDev32.truncate 8) tape ∧
      tryDecryptPhysCost pops pm.message.ciphertext.length ≤ pa ∧
      tryDecryptSlotsCost pops pm.message.ciphertext.length ≤ sa :=
    ⟨h280_nz, h280_al, h280_48, haa0_nz, haa0_al, hrem_nz, hrem_al, hloc_nz, hloc_al,
     hct_nz, hct_al, hsm_addrs, htry_bnd, by rw [hr32, hl32]; exact htd_pred, by omega, by omega⟩
  have _ : pops.tryDecryptPred sd pm.message .preKey rName (rDev32.truncate 8) lName (lDev32.truncate 8) tape := by
    rw [hr32, hl32]; exact htd_pred
  have hcall_try := htry ((rb0.sp - 0xcf0#64) + 0x280#64) ((rb0.sp - 0xcf0#64) + 0xaa0#64)
    a.remoteAddrPtr a.localAddrPtr a.ctPtr nextPtr dqR dqL dqCt dqTape sd pm.message innerAddrs
    .preKey 0#64 rName rDev32 lName lDev32 tape pa sa
  dsimp only [tryDecryptWithStateSpec] at hcall_try
  rw [heval_eq, show res = evalTryDecryptWithState F K pops sd pm.message .preKey
    rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape from rfl] at *
  sym_call (liftMdpAtomOk mdpWin1c68Atom 0x1c68 hcall_try)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  cases hres : evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32)
      lName (lDev.zeroExtend 32) tape with
  | panic =>
    dsimp only
    exact reaches_contradict_false (by sep_cancel)
  | err =>
    dsimp only
    sym_open_inv as ⟨pa1, sa1, sdErr, np', tp', hpa1, hsa1⟩
    have hrepack_env : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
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
      have hpm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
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
        (Entails.trans (sepConj_mono_left _ hpm)
          (sepConj_mono_right _ (AtomSep.sepConj_mono hrA hlA)))
    refine reaches_apply_sub hrepack_env (by sep_frame; exact Entails.rfl) ?_
    dsimp only [PollReadyVecResultOwn, SignalProtocolErrorAnyOwn]
    sym_open_inv as ⟨rv⟩
    by_cases hdup : ∃ pl40, rv = .copy 23 pl40
    · rcases hdup with ⟨pl40, rfl⟩
      dsimp only [SignalProtocolErrorValOwn]
      rw [show speTagBaseWord + BitVec.ofNat 64 23 = 0x8000000000000017#64 from rfl,
          show ((rb0.sp - 0xcf0#64) + 0x280#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x288#64 by bv_omega]
      sym_open_inv as ⟨_, _, hl40⟩
      sym_steps 4; sym_bind_regs r2d30; refine reaches_exit_sub pl ctx 0x2d30#64 ?_
      refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x280#64) 8 ?_
      sep_rw [uninit_merge_off (rb0.sp - 0xcf0#64) 0xc8 0x1b8 8 0x280 0x1c0]
      have h2d30 := mdp_try_decrypt_err_dup_2d30 m a (rem := rem) (pa := pa1) (sa := sa1)
        (pl40 := pl40) (pko20 := pko20) (msgVer32 := pm.message.messageVersion.zeroExtend 32)
        (prev := prev) (sd := sd) (sdErr := sdErr) (rb := r2d30)
        (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ Frame)
        hpl hctx hrt hm ha_valid hsp0 hf_le (by omega) hl40 hpko
        rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1))
        (Entails.trans (by sep_perm) (hwand_err hres pa1 sa1 np' tp' (by omega) (by omega)))
      refine Reaches.mono_pre ?_ h2d30
      dsimp only [ptsToU8, ptsToU32, ptsToU64, ptsToU128]; sep_perm
    · have hnot : ∀ pl40, rv ≠ .copy 23 pl40 := fun pl40 h => hdup ⟨pl40, h⟩
      sep_rw [relocHead_speVal_not_dup23 m.Block rv hnot ((rb0.sp - 0xcf0#64) + 0x280#64)
        ((rb0.sp - 0xcf0#64) + 0x280#64) h280_48]
      sym_open_inv as ⟨w0, bs40, hw0_pair, hl40⟩
      rcases hw0_pair with ⟨⟨hw0_nr, _⟩, hw0_ne23⟩
      rw [show ((rb0.sp - 0xcf0#64) + 0x280#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x288#64 by bv_omega]
      have hw0_cmn : w0 + 2#64 ≠ 0#64 := fun h => hw0_nr (by unfold resultOkNeg2Word; bv_omega)
      sym_steps 3; sym_branch hbne; swap
      · exact False.elim (hw0_cmn (by simpa using hbne))
      · sym_bind_regs r2d30; refine reaches_exit_sub pl ctx 0x2d30#64 ?_
        have hwand_any : (((ptsToU64 ((rb0.sp - 0xcf0#64) + 0x280#64) .full w0 ∗
            ptsTo ((rb0.sp - 0xcf0#64) + 0x288#64) .full bs40) -∗
            SignalProtocolErrorValOwn m.Block ((rb0.sp - 0xcf0#64) + 0x280#64) .full rv)) ⊢
            ((ptsToU64 ((rb0.sp - 0xcf0#64) + 0x280#64) .full w0 ∗
              ptsTo ((rb0.sp - 0xcf0#64) + 0x288#64) .full bs40) -∗
              SignalProtocolErrorAnyOwn m.Block ((rb0.sp - 0xcf0#64) + 0x280#64) .full) := by
          refine sepImp_intro ?_
          exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (Entails.trans (sepImp_mp_swap _ _) (sepExists_intro _ rv))
        refine reaches_apply_sub hwand_any (by sep_frame; exact Entails.rfl) ?_
        have h2d30 := mdp_try_decrypt_err_gen_2d30 m a hp (rem := rem) (pa := pa1) (sa := sa1)
          (w0 := w0) (bs40 := bs40) (pko20 := pko20) (msgVer32 := pm.message.messageVersion.zeroExtend 32)
          (prev := prev) (sd := sd) (sdErr := sdErr) (rb := r2d30)
          (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
            CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
            CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ Frame)
          hpl hctx hrt hm hlog ha_valid hsp0 hf_le (by omega) (by omega) (by omega)
          hw0_ne23 hl40 hpko rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1))
          (fun pa' sa' hpa' hsa' =>
            Entails.trans (by sep_perm) (hwand_err hres pa' sa' np' tp' (by omega) (by omega)))
        refine Reaches.mono_pre ?_ h2d30
        dsimp only [ptsToU8, ptsToU32, ptsToU64, ptsToU128]; sep_perm
  | ok p =>
    rcases p with ⟨pt, sd''⟩
    dsimp only
    sym_open_inv as ⟨pa1, sa1, np', tp', hpa1, hsa1⟩
    have hrepack_env : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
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
      have hpm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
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
        (Entails.trans (sepConj_mono_left _ hpm)
          (sepConj_mono_right _ (AtomSep.sepConj_mono hrA hlA)))
    refine reaches_apply_sub hrepack_env (by sep_frame; exact Entails.rfl) ?_
    dsimp only [PollReadyVecResultOwn, resultOkNeg2Word]
    rw [show ((rb0.sp - 0xcf0#64) + 0x280#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x288#64 by bv_omega,
        show ((rb0.sp - 0xcf0#64) + 0x280#64) + 32#64 = (rb0.sp - 0xcf0#64) + 0x2a0#64 by bv_omega]
    sym_open_inv as ⟨tail16Ok, _, htail16Ok⟩
    sym_steps 9; sym_bind_regs r1d90; refine reaches_exit_sub pl ctx 0x1d90#64 ?_
    sep_rw [← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 344 0x558 0x548 0x6b0,
      (relocAt_of_relocHead (relocHead_sessionStructure m.Block sd''))
        ((rb0.sp - 0xcf0#64) + 0xaa0#64) ((rb0.sp - 0xcf0#64) + 0x3f0#64) (by bv_omega)]
    sym_open_inv as ⟨ssBs344, hss344⟩
    refine reaches_with_mdpSub mdpWin1d90Atom 0x1d90 0 hpl hctx mdpWin1d90Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub2 hno_ven2 => ?_
    have _ := hsub2; have _ := hno_ven2 mdpWin1d90Atom.id 0xc; have _ := hno_ven2 mdpWin1d90Atom.id 0x18
    sym_steps 3
    have hmc_len : ssBs344.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := hss344
    have hmc_dst : ((rb0.sp - 0xcf0#64) + 0x3f0#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
    have hmc_src : ((rb0.sp - 0xcf0#64) + 0xaa0#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
    sym_call (liftMdpSymOk mdpWin1d90Atom 0x1d90 (hrm_memcpy_uninit_ok .full ssBs344 hpl hctx))
    have hcs2 := ‹CalleeSavedPreserved _ _›
    have hpack_ss : (ptsTo ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full ssBs344 ∗
        (ptsTo ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full ssBs344 -∗
          SessionStructureOwn m.Block ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full sd'')) ⊢
        SessionStructureOwn m.Block ((rb0.sp - 0xcf0#64) + 0x3f0#64) .full sd'' := sepImp_mp_swap _ _
    refine reaches_apply_sub hpack_ss (by sep_frame; exact Entails.rfl) ?_
    sym_steps 2
    sym_call (liftMdpSymOk mdpWin1d90Atom 0x1d90
      (hp.session_record_set_state_ok hset (a.futPtr + 0xe0#64) ((rb0.sp - 0xcf0#64) + 0x3f0#64)
        prev (some sd) sd'' pa1 sa1))
    have hcs3 := ‹CalleeSavedPreserved _ _›; sym_steps 2; sym_bind_regs r34ac
    refine reaches_exit_sub pl ctx 0x34ac#64 ?_
    sep_rw [reloc_vecU8 m.Block .full pt ((rb0.sp - 0xcf0#64) + 0x288#64) (a.futPtr + 0x280#64) (by bv_omega),
      ← uninit_merge_off a.futPtr 0x250 0x30 24 0x280 0x48,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0xc8 0x198 0x20 0x260 0x1b8,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x260 16 16 0x270 0x20,
      ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x270 4 12 0x274 16]
    sym_open_inv as ⟨vecBs24, hvec24⟩
    sep_rw [split_vec24_4_16_4 ((rb0.sp - 0xcf0#64) + 0x288#64) hvec24]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin34a4Atom 0x34a4 0x8 hpl hctx mdpWin34a4Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub3 _ => ?_
    have _ := hsub3
    sym_steps 12; sym_bind_regs r3508; refine reaches_exit_sub pl ctx 0x3508#64 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x280#64) 8 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x288#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x28c#64) 16 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x29c#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e0#64) 8 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3e8#64) 8 ?_
    sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x2a0#64) tail16Ok 16 htail16Ok,
      forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0xaa0#64) ssBs344 344 hss344,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x274 12 8 0x280 20,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x274 20 4 0x288 24,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x274 24 16 0x28c 40,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x274 40 4 0x29c 44,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x274 44 16 0x2a0 60,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x274 60 0x100 0x2b0 0x13c,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3d8 8 8 0x3e0 16,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3d8 16 8 0x3e8 24,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3d8 24 344 0x3f0 0x170,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3d8 0x170 0x558 0x548 0x6c8,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3d8 0x6c8 344 0xaa0 0x820,
      uninit_merge_off (rb0.sp - 0xcf0#64) 0x3d8 0x820 0x88 0xbf8 0x8a8]
    have hw22_ok : r3508.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
      dsimp only [r3508]; simp
    have h3508 := hok pt sd'' pa1 sa1 np' tp' vecBs24 r3508 hres hpa1 hsa1 hvec24
      rfl rfl rfl hw22_ok rfl rfl rfl rfl
      (simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_step
        (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1)) hcs2) hcs3)))
    refine Reaches.mono_pre ?_ h3508
    dsimp only [ptsToU8, ptsToU32, ptsToU64, ptsToU128]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a
