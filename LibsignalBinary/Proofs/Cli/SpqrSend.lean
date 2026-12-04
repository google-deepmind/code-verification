/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPanic -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints
import LibsignalBinary.Proofs.Cli.SpqrSendPrologue
import LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple2
import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled
import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived
import LibsignalBinary.Proofs.Cli.SpqrSendChain
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode
import LibsignalBinary.Proofs.Cli.SpqrSendStateDrop
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1
import LibsignalBinary.Proofs.Cli.SpqrSendEncrypt
import LibsignalBinary.Proofs.Cli.SpqrSend1
import LibsignalBinary.Proofs.Cli.SpqrSend1k
import LibsignalBinary.Proofs.Cli.SpqrSend1b2
import LibsignalBinary.Proofs.Cli.SpqrSend1c2
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge

/-!
# Top-Level `spqr::send::<Coins>` & `<OutgoingTripleRatchet>::encrypt::<Coins>` Contracts (`Cli.SpqrSend`)
Assembles `0-sorry` terminating `AbiCallOk`, `SampleNTT` divergence (`SampleNttStuckPost`), and
panic (`⌜False⌝`) contracts for `spqrSendCoinsAtom` and `otrEncryptCoinsAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved StackBelow CodeAtomLoaded emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit Reaches sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress ChainKey SignalMessage OutgoingTripleRatchet aesCbcEncrypt)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem Send V1Send V1State PqRatchetState States spqrPolyApi spqrAuthApi spqrDeps spqrDecodeState spqrHkdfWith spqrV1 send sendAfterStates pqRatchetStateToPb sendPanicsB sendPanicsPureB)
open CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total BOkTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own PublicKeyAt KeyPairAt IdentityKeyAt ChainKeyAt OutgoingTripleRatchetOwn SignalMessageOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttStuckPost sampleNttStuckPost_absorb)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom otrEncryptCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SendResultOwn SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad step_atom_call26_enter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendCoinsSpec otrEncryptCoinsSpec OtrValidAddrs CliSpqrSendBudgets CliSpqrSendExtDeps signalMessageNewCallSpec_frameX16 signalMessageNewCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (stackBelow_sp_bound)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SendExitPost SendExitPostOnce SendChainAt0c00 armEntryOffset SendArmEntry)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (topStateTight_st0_tight)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologue (send_prologue_dispatch_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple2 (send_nonKem_arm_to_0c00_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled (send_arm_keys_unsampled_cps)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedStuckPhys headerReceivedStuckSlots headerReceivedArmPhys headerReceivedArmSlots headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived (send_arm_header_received_cps)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainPhysNeed sendChainSlotsNeed sendChainCalleeStack)
open LibsignalBinary.Proofs.Cli.SpqrSendChain (send_chain_0c00_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode (encode_state_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDrop (send_drop_chain_1204_deps_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (sendPanicsPureB_of_sendPanicsB spqrSend_dichotomy maxOverSpqrMsgLen le_maxOverSpqrMsgLen otrEncryptPhysNeed otrEncryptSlotsNeed otrEncryptStackNeed otrEncrypt_outLen_bounds cmn1_ne_zero_of_lt_pow63 keyToBytes32_len blockToBytesLE_len ctext_length_eq_outLen)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (reaches_forget_ptsTo reaches_merge_uninit SignalMessageBackings signalMessageOwn_to_chunks)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1 (reaches_trans_ctx_frame leBytes128_readSlice_pair_32 merge_u32_pair otr_encrypt_ok_partA1)
open LibsignalBinary.Proofs.Cli.SpqrSendEncrypt (otr_encrypt_coins_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (sendPanicsB_eq_sendPanicsPureB spqrDecodeState_chain_max_malloc spqrSend_fst_ok_state_le_1360000 spqrChainIntoPbMaxPhys sendChainPhysNeed_le_uniform sendChainSlotsNeed_le_uniform keysUnsampled_send_ok_of_lt topStateTight_send_panics_c4)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (WeakChainAt0c00 chainSendKeyPanicSpec chainKeyNextChainKeyPanicSpec chainKeyNextChainKeyPanicSpec_frameX16 chainKeyNextChainKeyPanicSpec_frameX30 CliSpqrSendPanicExtDeps reaches_false_drop reaches_false_elim send_prologue_valid_0000_to_0174 spqr_send_coins_stuck)
open LibsignalBinary.Proofs.Cli.SpqrSend1 (send_nonKem_arm_weak_ok)
open LibsignalBinary.Proofs.Cli.SpqrSend1k (send_keysUnsampled_weak_ok)
open LibsignalBinary.Proofs.Cli.SpqrSend1b2 (send_headerReceived_weak_ok)
open LibsignalBinary.Proofs.Cli.SpqrSend1c2 (send_chain_0c00_panic)
attribute [local simp]
  signalMessageNewCallSpec_frameX16 signalMessageNewCallSpec_frameX30
  chainKeyNextChainKeyPanicSpec_frameX16 chainKeyNextChainKeyPanicSpec_frameX30
attribute [local irreducible]
  CliSpqrSendLoadedCtx maxOverSpqrMsgLen mallocPhysCost mallocSlotsCost
  spqrChainIntoPbMaxPhys spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
  ChainKey.messageKeys aesCbcEncrypt SignalMessage.new
  TopStateTight SpqrSendSampleNttTerminates Encaps1Total OtrValidAddrs SpqrOnceStorageInv
  LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure.SimdCalleeSavedPreserved
  CryptoGames.LibsignalSession.MessageKeyGenerator.generateKeys
set_option maxRecDepth 100000

/-! ## 1. Uniform Heap & Stack Budgets for `spqr::send::<Coins>` -/

/-- Uniform physical-page upper bound on `0x0c00..0x123c` chain + serialize + encode steps. -/
@[expose] def spqrSendChainMaxPhys (B : CliSpqrSendBudgets) (addEpochMaxPhys : Nat) : Nat :=
  B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
/-- Uniform heap-slot upper bound on `0x0c00..0x123c` chain + serialize + encode steps. -/
@[expose] def spqrSendChainMaxSlots (B : CliSpqrSendBudgets) (addEpochMaxSlots : Nat) : Nat :=
  B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
/-- Maximum physical-page arm budget across all 11 `States::send` variants. -/
@[expose] def spqrSendArmMaxPhys (B : CliSpqrSendBudgets) : Nat := Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B)
/-- Maximum heap-slot arm budget across all 11 `States::send` variants. -/
@[expose] def spqrSendArmMaxSlots (B : CliSpqrSendBudgets) : Nat := Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B)
/-- Uniform physical-page budget for `spqr::send::<Coins>` on `< 2 ^ 30`-byte states. -/
@[expose] def spqrSendPhysNeed (B : CliSpqrSendBudgets) (decodeMaxPhys addEpochMaxPhys : Nat) : Nat :=
  decodeMaxPhys + B.statesFromPbPhys + spqrSendArmMaxPhys B + spqrSendChainMaxPhys B addEpochMaxPhys
/-- Uniform heap-slot budget for `spqr::send::<Coins>` on `< 2 ^ 30`-byte states. -/
@[expose] def spqrSendSlotsNeed (B : CliSpqrSendBudgets) (decodeMaxSlots addEpochMaxSlots : Nat) : Nat :=
  decodeMaxSlots + B.statesFromPbSlots + spqrSendArmMaxSlots B + spqrSendChainMaxSlots B addEpochMaxSlots
/-- Uniform callee stack headroom below `rb.sp - 0x1f80` for `spqr::send::<Coins>`. -/
@[expose] def spqrSendCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) : Nat :=
  Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
    (Nat.max (headerReceivedArmStack m B callocStack) (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176)))))))
/-- Total downward stack budget (`0x1f80`-byte frame + callee headroom) for `spqr::send::<Coins>`. -/
@[expose] def spqrSendStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) : Nat :=
  0x1f80 + spqrSendCalleeStack m B callocStack hookStack
private theorem spqrSendCalleeStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets} {callocStack hookStack calleeStack : Nat}
    (h : spqrSendCalleeStack m B callocStack hookStack ≤ calleeStack) :
    B.decodeStateStack ≤ calleeStack ∧ B.statesFromPbStack ≤ calleeStack ∧ 64 + B.nextChunkStack ≤ calleeStack ∧
    keysUnsampledArmStack m B ≤ calleeStack ∧ headerReceivedArmStack m B callocStack ≤ calleeStack ∧
    272 + hookStack ≤ calleeStack ∧ sendChainCalleeStack m B ≤ calleeStack ∧ m.mallocStackNeed ≤ calleeStack ∧
    176 ≤ calleeStack ∧ 256 + m.freeStackNeed ≤ calleeStack ∧ B.chainFromVnStack ≤ calleeStack ∧
    B.chainAddEpochStack ≤ calleeStack ∧ B.chainSendKeyStack ≤ calleeStack ∧ 80 ≤ calleeStack ∧
    Nat.max 48 callocStack ≤ calleeStack ∧ B.mlkemFromSeedStack ≤ calleeStack ∧ B.mlkemEncaps1Stack ≤ calleeStack := by
  unfold spqrSendCalleeStack at h
  simp only [Nat.max_le] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hch := h7; unfold sendChainCalleeStack at hch; simp only [Nat.max_le] at hch
  have hku := h4; unfold keysUnsampledArmStack at hku; simp only [Nat.max_le] at hku
  have hhr := h5; unfold headerReceivedArmStack at hhr; simp only [Nat.max_le] at hhr
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hch.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hhr.1,
    Nat.max_le.mpr ⟨hhr.2.1.1, hhr.2.1.2⟩, hku.2.1, hhr.2.2.1⟩
private theorem sendArmEntry_shrink {pl : LinkPlacement} {F : ShaCompress} {K : MlKem} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed p1 s1 p2 s2 calleeStack : Nat}
    {rb0 rb : MachineRegs} {stPb : PqRatchetState} {v1Pb : V1State} {st0 : States spqrPolyApi (spqrAuthApi F)}
    (htight : TopStateTight F K stateBs) (hp : p2 ≤ p1) (hs : s2 ≤ s1) : (ctx ∗ SendArmEntry pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed p1 s1 calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) ⊢
    ⌜spqrDecodeState stateBs = .ok stPb ∧ BOkTight st0⌝ ∗
      (ctx ∗ SendArmEntry pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed p2 s2 calleeStack rb0 rb stPb v1Pb st0 ∗ SpqrOnceStorageInv pl) := by
  have h1 : SendArmEntry pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed p1 s1 calleeStack rb0 rb stPb v1Pb st0 ⊢
      ⌜spqrDecodeState stateBs = .ok stPb ∧ BOkTight st0⌝ ∗
      SendArmEntry pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed p2 s2 calleeStack rb0 rb stPb v1Pb st0 := by
    unfold SendArmEntry; dsimp only; apply sepExists_elim; intro pm; apply sepExists_elim; intro sm; apply pure_sepConj_elim_left
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hdec, h15, h16, h17, h18, hp1, hs1, hpa, hsa⟩
    refine pure_sepConj_intro_left ⟨hdec, topStateTight_st0_tight htight hdec h15 h16⟩ (Entails.trans ?_ (sepExists_intro _ pm))
    refine Entails.trans ?_ (sepExists_intro _ sm)
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hdec, h15, h16, h17, h18,
      by omega, by omega, by omega, by omega⟩ Entails.rfl
  exact Entails.trans (sepConj_mono_right ctx (sepConj_mono_left _ h1)) (by sep_perm)
private theorem sendChainAt0c00_shrink {pl : LinkPlacement} {F : ShaCompress} {K : MlKem} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed p1 s1 p2 s2 calleeStack : Nat}
    {rb0 rb : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} (hp : p2 ≤ p1) (hs : s2 ≤ s1) :
    (ctx ∗ SendChainAt0c00 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed p1 s1 calleeStack rb0 rb stPb sOut ∗ SpqrOnceStorageInv pl) ⊢
    ⌜(send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state⌝ ∗
      (ctx ∗ SendChainAt0c00 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed p2 s2 calleeStack rb0 rb stPb sOut ∗ SpqrOnceStorageInv pl) := by
  have h1 : SendChainAt0c00 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed p1 s1 calleeStack rb0 rb stPb sOut ⊢
      ⌜(send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state⌝ ∗
      SendChainAt0c00 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed p2 s2 calleeStack rb0 rb stPb sOut := by
    unfold SendChainAt0c00; dsimp only; apply sepExists_elim; intro pm; apply sepExists_elim; intro sm; apply pure_sepConj_elim_left
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, heq, h14, hp1, hs1, hpa, hsa⟩
    refine pure_sepConj_intro_left heq (Entails.trans ?_ (sepExists_intro _ pm))
    refine Entails.trans ?_ (sepExists_intro _ sm)
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, heq, h14, by omega, by omega, by omega, by omega⟩ Entails.rfl
  exact Entails.trans (sepConj_mono_right ctx (sepConj_mono_left _ h1)) (by sep_perm)
private theorem sendExitPostOnce_to_exitPost {pl : LinkPlacement} {F : ShaCompress} {K : MlKem}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed calleeStack : Nat} {rb0 : MachineRegs} (pc' : BitVec 64) :
    SendExitPostOnce pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 pc' ⊢
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (0x1f80 + calleeStack) ∗
      (spqrSendCoinsSpec pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack)).post rb0 rb' := by
  unfold SendExitPostOnce SendExitPost spqrSendCoinsSpec; dsimp only; rw [sepConj_assoc]; refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb'; refine Entails.trans ?_ (sepExists_intro _ rb')
  iterate 3 (rw [sepConj_assoc]; refine sepConj_mono_right _ ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa; refine Entails.trans ?_ (sepExists_intro _ pa)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa; exact Entails.trans (by sep_perm) (sepExists_intro _ sa)

/-! ## 2. Terminating `AbiCallOk` & Panic Contracts for `spqr::send::<Coins>` -/

set_option maxHeartbeats 350000 in
/-- Headline `AbiCallOk` contract for `spqr::send::<Coins>` (`spqrSendCoinsAtom`). -/
theorem spqr_send_coins_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys)
        (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) (spqrSendStackNeed m B callocStack hookStack)) := by
  let calleeStack := spqrSendCalleeStack m B callocStack hookStack; let physNeed := spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys
  let slotsNeed := spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots; let chainMaxP := spqrSendChainMaxPhys B addEpochMaxPhys
  let chainMaxS := spqrSendChainMaxSlots B addEpochMaxSlots
  obtain ⟨hs_dec, hs_fpb, hs_nc, hs_ku, hs_hr, _, hs_ch, hs_mal, hs_176, hs_fr256, _⟩ := spqrSendCalleeStack_bounds (Nat.le_refl calleeStack)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; have hpull_len : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (0x1f80 + calleeStack) ∗
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack)).pre rb0) ⊢
        ⌜stateBs.length ≤ 300000 ∧ TopStateTight F K stateBs⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (0x1f80 + calleeStack) ∗
          (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape physAvail slotsAvail physNeed slotsNeed (0x1f80 + calleeStack)).pre rb0) := by
    dsimp only [spqrSendCoinsSpec]
    have hcomm : ∀ (φ : Prop) (A B C D : SepProp), (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ D) = (⌜φ⌝ ∗ A ∗ B ∗ C ∗ D) := fun _ _ _ _ _ => by sep_perm
    rw [hcomm]; apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩ (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm))
  refine Reaches.mono_pre hpull_len (Reaches.pure_left fun ⟨hbs_len, htight⟩ => Reaches.mono_post sendExitPostOnce_to_exitPost ?_)
  refine send_prologue_dispatch_ok m F K B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack
    hpl hctx hrt_ctx hm_ctx deps (spqrSendArmMaxPhys B + chainMaxP) (spqrSendArmMaxSlots B + chainMaxS) rb0 hsp0
    (by have := hdec_p stateBs.length hbs_len; dsimp [physNeed, spqrSendPhysNeed, chainMaxP]; omega)
    (by have := hdec_s stateBs.length hbs_len; dsimp [slotsNeed, spqrSendSlotsNeed, chainMaxS]; omega) hs_dec hs_fpb (by omega)
    (fun rb optChain => send_drop_chain_1204_deps_ok m deps sretPtr stateHdrPtr nextPtr
      dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb optChain hpl hctx hrt_ctx hm_ctx (by omega))
    fun rb stPb v1Pb st0 => ?_
  have hchain : ∀ (hdec : spqrDecodeState stateBs = .ok stPb) (rbOut : MachineRegs) (sOut : V1Send spqrPolyApi (spqrAuthApi F)), BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainMaxP chainMaxS calleeStack rb0 rbOut stPb sOut ∗ SpqrOnceStorageInv pl)
        (SendExitPostOnce pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
    intro hdec rbOut sOut hbok_out
    have hcp := sendChainPhysNeed_le_uniform B (encodePhysNeed := spqrEncodeMaxPhysNeed) sOut hbs_len hdec hadd_p
    have hcs := sendChainSlotsNeed_le_uniform B (encodeSlotsNeed := spqrEncodeMaxSlotsNeed) sOut hbs_len hdec hadd_s
    refine Reaches.mono_pre (sendChainAt0c00_shrink (ctx := ctx) hcp hcs) (Reaches.pure_left fun heq_send => ?_)
    rw [← sepConj_assoc]
    exact Reaches.frame (SpqrOnceStorageInv pl) (send_chain_0c00_ok deps hpl hctx hrt_ctx hm_ctx hbok_out hs_ch
      (fun cPb ch0 hch hfp => (spqrDecodeState_chain_max_malloc hbs_len hdec cPb ch0 hch hfp).2)
      (fun _ hok => by have := spqrSend_fst_ok_state_le_1360000 hbs_len (heq_send.trans hok); omega)
      (encode_state_ok deps hpl hctx hrt_ctx hm_ctx (fun _ hok => spqrSend_fst_ok_state_le_1360000 hbs_len hok) (Nat.le_refl _) (Nat.le_refl _) (by simp only [Nat.max_le]; omega)))
  cases st0 with
  | keysUnsampled s =>
    have hp_le : keysUnsampledArmPhys B + chainMaxP ≤ spqrSendArmMaxPhys B + chainMaxP := by unfold spqrSendArmMaxPhys; simp only [Nat.max_eq_max]; omega
    have hs_le : keysUnsampledArmSlots B + chainMaxS ≤ spqrSendArmMaxSlots B + chainMaxS := by unfold spqrSendArmMaxSlots; simp only [Nat.max_eq_max]; omega
    refine Reaches.mono_pre (sendArmEntry_shrink (ctx := ctx) htight hp_le hs_le) (Reaches.pure_left fun ⟨hdec, hbok0⟩ => ?_)
    exact send_arm_keys_unsampled_cps F K m B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed chainMaxP chainMaxS calleeStack rb0 rb stPb v1Pb s hpl hctx hrt_ctx hm_ctx deps pdeps.arms_extra hlog_align hs_ku hbok0 (hchain hdec)
  | headerReceived s =>
    have hp_le : headerReceivedArmPhys B + chainMaxP ≤ spqrSendArmMaxPhys B + chainMaxP := by unfold spqrSendArmMaxPhys; simp only [Nat.max_eq_max]; omega
    have hs_le : headerReceivedArmSlots B + chainMaxS ≤ spqrSendArmMaxSlots B + chainMaxS := by unfold spqrSendArmMaxSlots; simp only [Nat.max_eq_max]; omega
    refine Reaches.mono_pre (sendArmEntry_shrink (ctx := ctx) htight hp_le hs_le) (Reaches.pure_left fun ⟨hdec, hbok0⟩ => ?_)
    exact send_arm_header_received_cps F K m B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed chainMaxP chainMaxS calleeStack CALLOC_ALLZEROP_ZERO_MAX callocStack rb0 rb stPb v1Pb s hpl hctx hrt_ctx hm_ctx deps pdeps.arms_extra (by omega) (by decide) pdeps.calloc_ok hlog_align hs_hr hbok0 (hchain hdec)
  | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _ | noHeaderReceived _
  | ct1Sampled _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
    have hp_nk : B.nextChunkPhys + chainMaxP ≤ spqrSendArmMaxPhys B + chainMaxP := by unfold spqrSendArmMaxPhys keysUnsampledArmPhys; simp only [Nat.max_eq_max]; omega
    have hs_nk : B.nextChunkSlots + chainMaxS ≤ spqrSendArmMaxSlots B + chainMaxS := by unfold spqrSendArmMaxSlots keysUnsampledArmSlots; simp only [Nat.max_eq_max]; omega
    refine Reaches.mono_pre (sendArmEntry_shrink (ctx := ctx) htight hp_nk hs_nk) (Reaches.pure_left fun ⟨hdec, hbok0⟩ => ?_)
    exact send_nonKem_arm_to_0c00_ok m F K B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed chainMaxP chainMaxS calleeStack
      hpl hctx deps pdeps.arms_extra hs_nc rb0 rb stPb v1Pb _ hbok0 (by intro _ h; cases h) (by intro _ h; cases h) (hchain hdec)
private theorem abiCallOk_frame_false {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {s1 s2 : AbiSpec} (Extra : SepProp) (hok : AbiCallOk onExit entry ctx s1) (hsn : s1.stackNeed ≤ s2.stackNeed)
    (hpre : ∀ rb, s2.pre rb ⊢ s1.pre rb ∗ Extra) (hpost : ∀ rb rb', s1.post rb rb' ∗ Extra ⊢ ⌜False⌝ ∗ emp) : AbiCallOk onExit entry ctx s2 :=
  AbiCallOk.conseq (spec := s1.frame Extra) (spec' := s2) hsn hpre
    (fun rb rb' => Entails.trans (hpost rb rb') (pure_sepConj_elim_left False.elim)) (AbiCallOk.frame Extra hok)
private theorem pdeps_frame_abort {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {B : CliSpqrSendBudgets}
    {callocStack hookStack : Nat} {abortPre : SepProp} (Extra : SepProp)
    (p : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre) :
    CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack (Extra ∗ abortPre) where
  arms_extra := p.arms_extra
  calloc_ok := p.calloc_ok
  chain_send_key_panic s r c ep pa sa := abiCallOk_frame_false Extra (p.chain_send_key_panic s r c ep pa sa) (Nat.le_refl _) (fun _ => by dsimp [chainSendKeyPanicSpec]; sep_perm) (fun _ _ => by dsimp [chainSendKeyPanicSpec]; sep_frame)
  ck_next_chain_key_panic ck sr dq k pa sa := abiCallOk_frame_false Extra (p.ck_next_chain_key_panic ck sr dq k pa sa) (Nat.le_refl _) (fun _ => by dsimp [chainKeyNextChainKeyPanicSpec]; sep_perm) (fun _ _ => by dsimp [chainKeyNextChainKeyPanicSpec]; sep_frame)
set_option maxHeartbeats 350000 in
/-- `spqr::send::<Coins>` (`spqrSendCoinsAtom`) panics into `⌜False⌝` whenever `TopStateTight F K stateBs`, `SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape)`, and `sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true` hold. -/
theorem spqr_send_coins_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (hK : Encaps1Total K) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (rb : MachineRegs) (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 cap : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spqrSendStackNeed m B callocStack hookStack ≤ cap) (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs) (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpan : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true)
    (hpa : spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys ≤ pa0) (hsa : spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots ≤ sa0) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre)
      (fun _ => ⌜False⌝) := by
  have hlen30 : stateBs.length < 2 ^ 30 := by omega
  obtain ⟨stPb, v1Pb, st0', sOut, tape', ch0, ch1, hdec, hinner, hfpb', hst, hc0, hadd_ok, hep_ne, hsk_err⟩ :=
    topStateTight_send_panics_c4 hK htight hpan
  let calleeStack := spqrSendCalleeStack m B callocStack hookStack; let chainPanP := B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys
  let chainPanS := B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots; let remPhys := spqrSendArmMaxPhys B + chainPanP
  let remSlots := spqrSendArmMaxSlots B + chainPanS
  obtain ⟨hs_dec, hs_fpb, hs_nc, hs_ku, hs_hr, _, _, _, _, hs_fr256, hs_vn, hs_ae, hs_sk, _, _, _, _⟩ :=
    spqrSendCalleeStack_bounds (Nat.le_refl calleeStack)
  refine send_prologue_valid_0000_to_0174 m F K B sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape pa0 sa0 remPhys remSlots calleeStack cap
    rb stPb v1Pb (SpqrOnceStorageInv pl ∗ abortPre) hpl hctx deps hsp hcap hx0 hx1 hsret_al hsret_bnd hhdr_al hhdr_bnd hlen htight hdec hinner
    (fun err0 herr => by rw [hfpb'] at herr; nomatch herr)
    (by have := hdec_p stateBs.length hlen; unfold spqrSendPhysNeed spqrSendChainMaxPhys at hpa; dsimp [remPhys, chainPanP]; omega)
    (by have := hdec_s stateBs.length hlen; unfold spqrSendSlotsNeed spqrSendChainMaxSlots at hsa; dsimp [remSlots, chainPanS]; omega)
    hs_dec hs_fpb fun rbArm st0 pa2 sa2 hfpb hsp_bnd hsp_eq _hsimd _hx19 hx20 hx24 hx25 hx26 hx28 hx29 hpa2 hsa2 => ?_
  rw [hfpb'] at hfpb; injection hfpb with hst0; subst st0'
  have hbok0 : BOkTight st0 := topStateTight_st0_tight htight hdec hinner hfpb'
  have hchain0c00 : ∀ rbOut, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ WeakChainAt0c00 m chainPanP chainPanS calleeStack rb rbOut stPb sOut.msg.epoch sOut.key (ptsToUninit (rb.sp - 0x1f80#64) 0x30 ∗ abortPre))
        (fun _ => ⌜False⌝) := fun _ => send_chain_0c00_panic deps hpl hctx hrt_ctx pdeps hs_fr256
      hs_vn hs_ae hs_sk hadd_p hadd_s (spqrDecodeState_chain_max_malloc hlen hdec) hc0 hadd_ok hep_ne hsk_err
  cases st0 with
  | keysUnsampled s =>
    obtain ⟨_, _, _, _, _, _, _, _, hok⟩ := keysUnsampled_send_ok_of_lt (K := K) (tape := tape) hlen30 hdec hinner hfpb'
    rw [hok] at hst; simp only [Except.ok.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨hsOut, _⟩; subst hsOut; dsimp only [armEntryOffset]
    have hpa_ku : keysUnsampledArmPhys B + chainPanP ≤ pa2 := by
      dsimp [remPhys, spqrSendArmMaxPhys] at hpa2; simp only [Nat.max_eq_max] at hpa2; omega
    have hsa_ku : keysUnsampledArmSlots B + chainPanS ≤ sa2 := by
      dsimp [remSlots, spqrSendArmMaxSlots] at hsa2; simp only [Nat.max_eq_max] at hsa2; omega
    exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (send_keysUnsampled_weak_ok F K m B callocStack hookStack chainPanP chainPanS
        pa2 sa2 calleeStack (ptsToUninit (rb.sp - 0x1f80#64) 0x30 ∗ abortPre) _ nextPtr dqTape stateBs tape rb rbArm stPb v1Pb s
        hpl hctx hrt_ctx hm_ctx deps (pdeps_frame_abort (ptsToUninit (rb.sp - 0x1f80#64) 0x30) pdeps) hsp hsp_bnd hs_ku hpa_ku hsa_ku
        hsp_eq hx24 hx25 hx26 hx28 hx29 hlen30 hdec hinner hfpb' hterm hchain0c00)
  | headerReceived s =>
    dsimp only [armEntryOffset]
    have hpa_hr : headerReceivedArmPhys B + chainPanP ≤ pa2 := by
      dsimp [remPhys, spqrSendArmMaxPhys] at hpa2; simp only [Nat.max_eq_max] at hpa2; omega
    have hsa_hr : headerReceivedArmSlots B + chainPanS ≤ sa2 := by
      dsimp [remSlots, spqrSendArmMaxSlots] at hsa2; simp only [Nat.max_eq_max] at hsa2; omega
    exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (send_headerReceived_weak_ok F K m B callocStack hookStack chainPanP chainPanS
        pa2 sa2 calleeStack abortPre _ nextPtr dqTape stateBs tape tape' rb rbArm stPb v1Pb s sOut
        hpl hctx hrt_ctx hm_ctx deps pdeps hsp hsp_bnd hs_hr hpa_hr hsa_hr hsp_eq hx24 hx26 hx29 hlen30 hdec hinner hfpb' hterm hbok0 hst hchain0c00)
  | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _ | noHeaderReceived _
  | ct1Sampled _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
    have hpa_nk : B.nextChunkPhys + chainPanP ≤ pa2 := by
      dsimp [remPhys, spqrSendArmMaxPhys, keysUnsampledArmPhys] at hpa2; simp only [Nat.max_eq_max] at hpa2; omega
    have hsa_nk : B.nextChunkSlots + chainPanS ≤ sa2 := by
      dsimp [remSlots, spqrSendArmMaxSlots, keysUnsampledArmSlots] at hsa2; simp only [Nat.max_eq_max] at hsa2; omega
    exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
      (send_nonKem_arm_weak_ok m F K B callocStack hookStack chainPanP chainPanS calleeStack
        pa2 sa2 (ptsToUninit (rb.sp - 0x1f80#64) 0x30 ∗ abortPre) _ hpl hctx deps (pdeps_frame_abort (ptsToUninit (rb.sp - 0x1f80#64) 0x30) pdeps) rb rbArm stPb _ sOut tape tape'
        hbok0 hsp hsp_bnd hs_nc hpa_nk hsa_nk hsp_eq hx20 hx24 hx25 hx26 hx28 hx29 (by intro _ h; cases h) (by intro _ h; cases h) hst
        (fun hkey rbOut => hkey ▸ hchain0c00 rbOut))

/-! ## 3. Top-Level `<OutgoingTripleRatchet>::encrypt::<Coins>` Contracts -/
private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
private theorem reaches_frame_absorb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Keep Frame : SepProp} {post : BitVec 64 → SepProp}
    (habsorb : ∀ (F : SepProp) (pc' : BitVec 64), (post pc' ∗ F) ⊢ post pc') (hcall : Reaches onExit pc Keep post) (hsplit : P ⊢ Keep ∗ Frame) : Reaches onExit pc P post :=
  Reaches.mono_post (habsorb Frame) (Reaches.mono_pre hsplit (Reaches.frame Frame hcall))
private theorem otr_encrypt_enter_spqr_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn R_extra : SepProp) (tape : List (BitVec 8)) (physAvail slotsAvail sendStack cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 640 + sendStack ≤ cap)
    (hx1 : rb.x1 = selfPtr) (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (habsorb : ∀ (Frame : SepProp) (pc' : BitVec 64), (post pc' ∗ Frame) ⊢ post pc') (hsend : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = selfPtr → sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id) (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStack ∗ ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail ∗ R_extra) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ AesHwStorageInv pl ∗ m.Heap physAvail slotsAvail ∗ R_extra) post := by
  have hcode := ctx_otr_encrypt_code hctx; sym_open_inv [OutgoingTripleRatchetOwn]; sym_stack_alloc 640; sym_steps to 0x044; sym_bind_regs rbCall
  let sp := rb.sp - 640#64; let sretS := sp + 0xe8#64
  have hsp_sub : sp.toNat = rb.sp.toNat - 640 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 640 ≤ rb.sp.toNat; omega)]
    rfl
  have hspS_al : rbCall.sp.toNat % 16 = 0 := by
    have hspEq : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
    rw [hspEq, hsp_sub]; omega
  refine step_atom_call26_enter (atom := otrEncryptCoinsAtom) (off := 0x44)
    (r := { offset := 0x44, kind := .call26, target := .atom spqrSendCoinsAtom.id 0, addend := 0 })
    hcode (by decide) rfl rfl rfl (hpl.no_veneers otrEncryptCoinsAtom.id 0x44) (by decide) (by decide) ?_
  have htb : pl.targetBase (.atom spqrSendCoinsAtom.id 0) = pl.atomAddr spqrSendCoinsAtom.id := by
    simp [Carbon.ObjLink.LinkPlacement.targetBase]
  dsimp only; rw [htb]; let rbS : MachineRegs := { rbCall with x30 := (pl.atomAddr otrEncryptCoinsAtom.id + BitVec.ofNat 64 0x44) + 4#64 }
  have hcall := hsend rbS sretS hspS_al (by dsimp [rbS, rbCall, sretS, sp]; bv_omega)
    (by dsimp [rbS, rbCall]; exact hx1) (by dsimp [sretS, sp]; bv_omega) (by dsimp [sretS, sp]; bv_omega)
  have hspCall : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
  have hsret_carve : ptsToUninit (rb.sp - 640#64 + 88#64) 456 ⊢ ptsToUninit sretS 72 ∗ emp := by
    have h1 := Carbon.ptsToUninit_add (addr := rb.sp - 640#64 + 88#64) (m := 144) (n := 312) (by decide)
    have h2 := Carbon.ptsToUninit_add (addr := sretS) (m := 72) (n := 240) (by decide)
    have ha : (rb.sp - 640#64 + 88#64) + 144#64 = sretS := by dsimp [sretS, sp]; bv_omega
    rw [show (456 : Nat) = 144 + 312 from rfl, h1, ha, show (312 : Nat) = 72 + 240 from rfl, h2, sepConj_emp]
    sep_cancel
  exact reaches_frame_absorb habsorb hcall (by
    dsimp only [rbS]; rw [hspCall]; sep_rw [Entails.trans hsret_carve (by rw [sepConj_emp]; exact Entails.rfl), Carbon.stackBelow_shrink (sp := sp) (need := sendStack) (cap := cap - 640) (by omega)]; sep_cancel; exact Entails.rfl)
private theorem reaches_open_single_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hpull : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ R) (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 → Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) ∗ R) post) : Reaches onExit pc P post := by
  have hopen : RustVecU8Own block hdrPtr .full bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) := by
    unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hopen)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap; rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => Reaches.mono_pre (by sep_perm) (hk cap bufPtr h1 h2 h3 h4 h5)
private theorem reaches_unpack_sm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (src : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (hpull : P ⊢ SignalMessageOwn block src .full sm addrs ∗ R) (hk : ∀ (smCap : Nat) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)),
      smCap < 2 ^ 63 → c0.length = 16 → c1.length = 16 → c2.length = 16 → c3.length = 16 → c4.length = 16 → c5.length = 16 → c6.length = 16 →
      Reaches onExit pc (ptsToU64 src .full (BitVec.ofNat 64 smCap) ∗ ptsTo (src + 0x08#64) .full c0 ∗ ptsTo (src + 0x18#64) .full c1 ∗
          ptsTo (src + 0x28#64) .full c2 ∗ ptsTo (src + 0x38#64) .full c3 ∗ ptsTo (src + 0x48#64) .full c4 ∗ ptsTo (src + 0x58#64) .full c5 ∗
          ptsTo (src + 0x68#64) .full c6 ∗ SignalMessageBackings block sm addrs smCap c0 c1 c2 c3 c4 c5 c6 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (signalMessageOwn_to_chunks block src sm addrs))) ?_
  iterate 8 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  iterate 9 rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨hlt, h0, h1, h2, h3, h4, h5, h6⟩ => hk _ _ _ _ _ _ _ _ hlt h0 h1 h2 h3 h4 h5 h6

/-- Headline terminating `AbiCallOk` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>` (`otrEncryptCoinsAtom`). -/
theorem otr_encrypt_coins_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) : AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
        (otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length)
        (otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length)
        (otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack))) :=
  otr_encrypt_coins_atom_ok hpl hctx hm_ctx hrt_ctx deps sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape
    otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
    (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots)
    (spqrSendStackNeed m B callocStack hookStack) haddr (spqr_send_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
      callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align)

/-- `<OutgoingTripleRatchet>::encrypt::<Coins>` (`otrEncryptCoinsAtom`) reaches `SampleNttStuckPost pl` whenever `¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape)`. -/
theorem otr_encrypt_coins_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn : SepProp) (tape : List (BitVec 8)) (physAvail slotsAvail cap : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap) (_hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr)
    (_hx2 : rb.x2 = ptPtr) (_hx3 : rb.x3 = BitVec.ofNat 64 ptext.length) (_hx4 : rb.x4 = localAddrOptPtr) (_hx5 : rb.x5 = remoteAddrPtr)
    (_hsret_al : sretPtr.toNat % 8 = 0) (_hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (_hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (_hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000) (htight : TopStateTight F K otr.pqrState)
    (hdiv : ¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hpa : otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap physAvail slotsAvail) (SampleNttStuckPost pl) := by
  let sendStack := spqrSendStackNeed m B callocStack hookStack
  have hcap640 : 640 + sendStack ≤ cap := by unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
  obtain ⟨hs_dec, hs_fpb, _, _, _, _, _, _, _, _, _, _, _, hs_80, hs_cz, hs_fs, hs_ec⟩ :=
    spqrSendCalleeStack_bounds (Nat.le_refl (spqrSendCalleeStack m B callocStack hookStack))
  have hsn_stuck : 0x1f80 + Nat.max (Nat.max B.decodeStateStack B.statesFromPbStack)
      (Nat.max (Nat.max 80 callocStack) (Nat.max B.mlkemFromSeedStack B.mlkemEncaps1Stack)) ≤ sendStack := by
    dsimp only [sendStack]; unfold spqrSendStackNeed; simp only [Nat.max_eq_max] at *; omega
  have hpa_stuck : B.decodeStatePhys otr.pqrState.length + B.statesFromPbPhys + headerReceivedStuckPhys ≤ physAvail := by
    have := hdec_p otr.pqrState.length hpqr_len
    unfold otrEncryptPhysNeed spqrSendPhysNeed spqrSendArmMaxPhys headerReceivedArmPhys at hpa; unfold headerReceivedStuckPhys
    simp only [Nat.max_eq_max] at hpa; omega
  have hsa_stuck : B.decodeStateSlots otr.pqrState.length + B.statesFromPbSlots + headerReceivedStuckSlots ≤ slotsAvail := by
    have := hdec_s otr.pqrState.length hpqr_len
    unfold otrEncryptSlotsNeed spqrSendSlotsNeed spqrSendArmMaxSlots headerReceivedArmSlots at hsa; unfold headerReceivedStuckSlots
    simp only [Nat.max_eq_max] at hsa; omega
  refine Reaches.mono_pre (by sep_perm)
    (otr_encrypt_enter_spqr_send (m := m) hpl hctx rb sretPtr selfPtr ptPtr nextPtr dqPt dqTape
      otr ptext addrOwn (SpqrOnceStorageInv pl) tape physAvail slotsAvail sendStack cap hsp hcap640 hx1 hself_al hself_bnd
      (fun Frame pc' => sampleNttStuckPost_absorb pl pc' Frame)
      fun rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd =>
        Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' (SpqrOnceStorageInv pl))
          (Reaches.mono_pre (by sep_perm) (Reaches.frame (SpqrOnceStorageInv pl)
            (spqr_send_coins_stuck m F K B callocStack hookStack abortPre hpl hctx hrt_ctx deps pdeps
              rbS sretS selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail sendStack
              hspS hsn_stuck hx0S hx1S hsretS_al hsretS_bnd hself_al (by omega) hpqr_len htight hdiv hpa_stuck hsa_stuck))))
private theorem otr_panic_stackArgs (sp0 outPtr selfPtr msgPtr : BitVec 64) (outLen msgLen ctLen : Nat) (hct : ctLen = outLen) :
    (ptsTo sp0 .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ∗
      ptsTo (sp0 + 0x10#64) .full (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)) ∗
      ptsTo (sp0 + 0x20#64) .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgLen))) = ptsTo sp0 .full
      (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64) ++
        leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgLen)) := by
  rw [hct]
  have h1 := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) (bs2 := leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)) (by simp)
  rw [show (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)).length = 16 by simp] at h1
  have h2 := ptsTo_append (addr := sp0) (dq := .full) (bs1 := (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ++ (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64))) (bs2 := leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgLen)) (by simp)
  rw [show ((leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ++ (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64))).length = 32 by simp] at h2
  simp only [List.append_assoc] at h1 h2 ⊢; rw [← sepConj_assoc, ← h1, ← h2]
set_option maxHeartbeats 400000 in
private theorem otr_panic_0c4_to_false {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    {callocStack hookStack : Nat} {abortPre R_tail : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (rbM : MachineRegs) (sp1 sretPtr selfPtr localAddrOptPtr remoteAddrPtr outPtr msgPtr stPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (s : Send) (pqrKey : Option (List.Vector (BitVec 8) 32)) (stCap msgCap pa3 sa3 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0) (hsp544 : 544 ≤ sp1.toNat) (hrem_sm : B.signalMsgNewStack ≤ remStack) (hrem_nextck : B.ckNextChainKeyStack ≤ remStack)
    (hrb_sp : rbM.sp = sp1 - 544#64) (hrb_x29 : rbM.x29 = sp1) (hrb_x19 : rbM.x19 = sretPtr) (hrb_x20 : rbM.x20 = (sp1 - 544#64) + 0x58#64)
    (hrb_x21 : rbM.x21 = msgPtr) (hrb_x22 : rbM.x22 = BitVec.ofNat 64 s.msg.length) (hrb_x23 : rbM.x23 = (sp1 - 544#64) + 0xe8#64)
    (hrb_x24 : rbM.x24 = selfPtr) (hrb_x25 : rbM.x25 = BitVec.ofNat 64 ((ptext.length / 16 + 1) * 16))
    (hrb_x27 : rbM.x27 = remoteAddrPtr) (hrb_x28 : rbM.x28 = localAddrOptPtr)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30) (hidx_max : otr.senderChainKey.index = BitVec.allOnes 32)
    (hmsg_len : s.msg.length ≤ 64) (hout_ne : outPtr ≠ 0#64)
    (hout_bnd : outPtr.toNat + (aesCbcEncrypt aes256Enc (((otr.senderChainKey.messageKeys F).generateKeys F pqrKey).cipherKey) (((otr.senderChainKey.messageKeys F).generateKeys F pqrKey).iv) ptext).length ≤ 2 ^ 64)
    (hmsg_ne : msgPtr ≠ 0#64) (hmsg_le : s.msg.length ≤ msgCap) (hmsg_bnd : msgPtr.toNat + msgCap ≤ 2 ^ 64)
    (hpa3 : mallocPhysCost ((ptext.length / 16 + 1) * 16) + maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa3)
    (hsa3 : mallocSlotsCost ((ptext.length / 16 + 1) * 16) + maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa3)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) :
    let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey; let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow (sp1 - 544#64) remStack ∗ ptsToUninit (sp1 - 544#64) 0x30 ∗
        ptsTo ((sp1 - 544#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 s.state.length) ++ leBytes64 stPtr) ∗
        ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗ ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
        ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗ ptsToU64 ((sp1 - 544#64) + 0xb0#64) .full (BitVec.ofNat 64 outLen) ∗
        ptsTo ((sp1 - 544#64) + 0xb8#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsToUninit ((sp1 - 544#64) + 0xc8#64) 344 ∗
        ptsTo outPtr .full ctext ∗ ptsTo msgPtr .full s.msg ∗ KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗ IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗ ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗ addrOwn ∗
        m.Heap (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost outLen) ∗ abortPre ∗ R_tail) (fun _ => ⌜False⌝) := by
  dsimp only; have hcode := ctx_otr_encrypt_code hctx
  have hven108 := hpl.no_veneers otrEncryptCoinsAtom.id 0x108; have hven15c := hpl.no_veneers otrEncryptCoinsAtom.id 0x15c
  let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey; let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext otr.localIdentityKey otr.remoteIdentityKey s.msg
  obtain ⟨_, _, _, hsmMaxReqFn⟩ := otrEncrypt_outLen_bounds hpt_len
  have hctLenEq : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
  have hsmMaxReq : ctext.length + s.msg.length + 256 ≤ MAX_MALLOC_REQ := by rw [hctLenEq]; exact hsmMaxReqFn hmsg_len
  have hsmPhysLe := le_maxOverSpqrMsgLen (B.signalMsgNewPhys outLen) hmsg_len; have hsmSlotsLe := le_maxOverSpqrMsgLen (B.signalMsgNewSlots outLen) hmsg_len
  have hsmPhysOk : B.signalMsgNewPhys ctext.length s.msg.length ≤ pa3 - mallocPhysCost outLen := by rw [hctLenEq]; dsimp only [outLen] at hpa3 hsmPhysLe ⊢; omega
  have hsmSlotsOk : B.signalMsgNewSlots ctext.length s.msg.length ≤ sa3 - mallocSlotsCost outLen := by rw [hctLenEq]; dsimp only [outLen] at hsa3 hsmSlotsLe ⊢; omega
  have hmsgSliceBnd : msgPtr.toNat + s.msg.length ≤ 2 ^ 64 := by omega
  have hsmSpBnds : (sp1 - 544#64).toNat + 0x30 ≤ 2 ^ 64 ∧ ((sp1 - 544#64) + 0x78#64).toNat + 32 ≤ 2 ^ 64 ∧ ((sp1 - 544#64) + 0xe8#64).toNat % 8 = 0 ∧ ((sp1 - 544#64) + 0xe8#64).toNat + 120 ≤ 2 ^ 64 := ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrbM_eq : rbM = { rbM with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x20 := (sp1 - 544#64) + 0x58#64, x21 := msgPtr, x22 := BitVec.ofNat 64 s.msg.length,
      x23 := (sp1 - 544#64) + 0xe8#64, x24 := selfPtr, x25 := BitVec.ofNat 64 outLen, x27 := remoteAddrPtr, x28 := localAddrOptPtr } := by
    cases rbM; dsimp only [outLen] at hrb_sp hrb_x29 hrb_x19 hrb_x20 hrb_x21 hrb_x22 hrb_x23 hrb_x24 hrb_x25 hrb_x27 hrb_x28 ⊢; subst_vars; rfl
  rw [hrbM_eq]; sym_open_inv [KeyPairAt, PublicKeyAt, ChainKeyAt]
  have hb8_u32 := merge_u32_pair (selfPtr + 0xb8#64) otr.senderChainKey.index otr.previousCounter
  refine Reaches.mono_pre (by
    rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by rw [BitVec.add_assoc]; rfl]
    rw [show (selfPtr + 0xb8#64) + 4#64 = selfPtr + 0xbc#64 by rw [BitVec.add_assoc]; rfl] at hb8_u32
    sep_rw [hb8_u32]; exact Entails.rfl) ?_
  sym_steps to 0x108; have hsrk_pack : ptsTo ((sp1 - 544#64) + 0x160#64) .full otr.senderRatchetKey.publicKey.bytes.toList ⊢
      PublicKeyAt ((sp1 - 544#64) + 0x160#64) .full otr.senderRatchetKey.publicKey := pure_sepConj_intro_left (by bv_omega) Entails.rfl
  have hck_repack : (ptsTo (selfPtr + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) ∗ ptsTo (selfPtr + 0xb8#64) .full
          (leBytes32 otr.senderChainKey.index ++ leBytes32 otr.previousCounter)) ⊢
      (ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗ ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter) := by
    have hs := hb8_u32.symm; rw [show (selfPtr + 0xb8#64) + 4#64 = selfPtr + 0xbc#64 by rw [BitVec.add_assoc]; rfl] at hs
    rw [hs]; unfold ChainKeyAt; rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
    exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl)
  have hstackArgs := otr_panic_stackArgs (sp1 - 544#64) outPtr selfPtr msgPtr outLen s.msg.length ctext.length hctLenEq
  refine Reaches.mono_pre (by
    rw [leBytes128_readSlice_pair_32 (List.Vector.toList_length otr.senderRatchetKey.publicKey.bytes),
      show sp1 - 0xc0#64 = (sp1 - 544#64) + 0x160#64 by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
      show (sp1 - 544#64) + BitVec.ofNat 64 (88 + 32) = (sp1 - 544#64) + 0x78#64 from rfl]
    sep_rw [hsrk_pack, hck_repack, hstackArgs]; exact Entails.rfl) ?_
  sym_call (deps.signal_message_new_ok ((sp1 - 544#64) + 0x78#64) localAddrOptPtr remoteAddrPtr ((sp1 - 544#64) + 0x160#64)
    outPtr (selfPtr + 0x58#64) (selfPtr + 0x78#64) msgPtr ((sp1 - 544#64) + 0xe8#64)
    .full .full .full .full .full .full otr.sessionVersion mks.macKey addrOwn serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext s.msg otr.localIdentityKey otr.remoteIdentityKey
    (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost outLen) haddr)
  sym_open_inv as ⟨pa4, sa4⟩; dsimp only [SignalMessageResultOwn]
  refine reaches_unpack_sm m.Block ((sp1 - 544#64) + 0xe8#64) sm serializedAddrs (by sep_frame; exact Entails.rfl) ?_
  intro smCap c0 c1 c2 c3 c4 c5 c6 hsmCapLt hc0 hc1 _ _ _ _ _
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0xb0#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0xb8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit ((sp1 - 544#64) + 0xb0#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((sp1 - 544#64) + 0xb0#64) 24 32 (by decide)
    (by rw [show ((sp1 - 544#64) + 0xb0#64) + 24#64 = (sp1 - 544#64) + 0xc8#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x128; sym_branch hbr2
  · rw [cmn1_ne_zero_of_lt_pow63 hsmCapLt] at hbr2; cases hbr2
  sym_steps to 0x15c
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0xe8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (((sp1 - 544#64) + 0xe8#64) + 0x08#64) 16 (by sep_frame; exact Entails.rfl) hc0 ?_
  refine reaches_merge_uninit ((sp1 - 544#64) + 0xe8#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (((sp1 - 544#64) + 0xe8#64) + 0x18#64) 16 (by sep_frame; exact Entails.rfl) hc1 ?_
  refine reaches_merge_uninit ((sp1 - 544#64) + 0xe8#64) 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by rw [ptsToUninit_add (addr := (sp1 - 544#64) + 0xe8#64) (m := 36) (n := 4) (by decide)]; exact Entails.rfl) ?_
  sym_call (pdeps.ck_next_chain_key_panic (selfPtr + 0x98#64) ((sp1 - 544#64) + 0xe8#64) .full otr.senderChainKey pa4 sa4); exact reaches_false_elim
set_option maxHeartbeats 400000 in
/-- `<OutgoingTripleRatchet>::encrypt::<Coins>` (`otrEncryptCoinsAtom`) panics into `⌜False⌝` whenever either `spqr::send` panics (`sendPanicsB = true`) or `spqr::send` returns `Some` at `senderChainKey.index = 0xffff_ffff`. -/
theorem otr_encrypt_coins_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (hK : Encaps1Total K) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (tape : List (BitVec 8)) (physAvail slotsAvail cap : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr) (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length)
    (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000) (htight : TopStateTight F K otr.pqrState)
    (hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hpan : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32))
    (hpa : otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap physAvail slotsAvail ∗ abortPre) (fun _ => ⌜False⌝) := by
  let sendPhys := spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys; let sendSlots := spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots
  let sendStack := spqrSendStackNeed m B callocStack hookStack
  have hsendPhysOk : sendPhys ≤ physAvail := by unfold otrEncryptPhysNeed at hpa; simp only [Nat.max_eq_max] at hpa; omega
  have hsendSlotsOk : sendSlots ≤ slotsAvail := by unfold otrEncryptSlotsNeed at hsa; simp only [Nat.max_eq_max] at hsa; omega
  by_cases hpan_b : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true
  · have hpan_pure : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true := by rwa [← sendPanicsB_eq_sendPanicsPureB]
    have hcap640 : 640 + sendStack ≤ cap := by unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
    exact Reaches.mono_pre (by sep_perm) (otr_encrypt_enter_spqr_send hpl hctx rb sretPtr selfPtr ptPtr nextPtr dqPt dqTape
      otr ptext addrOwn (SpqrOnceStorageInv pl ∗ abortPre) tape physAvail slotsAvail sendStack cap hsp hcap640 hx1 hself_al hself_bnd
      (fun _ _ => pure_sepConj_elim_left False.elim) fun rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd =>
        spqr_send_coins_panic m F K hK B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
          callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s rbS sretS selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendStack hspS (Nat.le_refl _) hx0S hx1S hsretS_al hsretS_bnd hself_al (by omega)
          hpqr_len htight hterm hpan_pure hsendPhysOk hsendSlotsOk)
  · simp only [sepConj_assoc]
    have hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false := Bool.eq_false_iff.mpr hpan_b
    obtain ⟨hsome, hidx_max⟩ := hpan.resolve_left hpan_b; have hnp_pure := sendPanicsPureB_of_sendPanicsB hnp
    have hcode := ctx_otr_encrypt_code hctx; have hven44 := hpl.no_veneers otrEncryptCoinsAtom.id 0x44
    have hrb_eq : rb = { rb with x0 := sretPtr, x1 := selfPtr, x2 := ptPtr, x3 := BitVec.ofNat 64 ptext.length, x4 := localAddrOptPtr, x5 := remoteAddrPtr } := by
      cases rb; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 ⊢; subst_vars; rfl
    conv in regsOwn rb => rw [hrb_eq]
    have hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64 := (by omega); have hsn640 : 640 ≤ cap := by unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
    refine Reaches.mono_pre ((by sep_rw [stackBelow_sp_bound rb.sp cap]; sep_frame; exact Entails.rfl) : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ _) (Reaches.pure_left fun hsp_cap => ?_)
    sym_open_inv [OutgoingTripleRatchetOwn] as ⟨pad7_otr⟩; sym_stack_alloc 96; sym_steps to 0x01c; sym_stack_alloc 544
    have hsp544 : 544 ≤ (rb.sp - 96#64).toNat := (by bv_omega); have hsp1_al : (rb.sp - 96#64).toNat % 16 = 0 := (by bv_omega); sym_steps to 0x044
    have hsretS_al : (((rb.sp - 96#64) - 544#64) + 0xe8#64).toNat % 8 = 0 := (by bv_omega); have hsretS_bnd : (((rb.sp - 96#64) - 544#64) + 0xe8#64).toNat + 0x48 ≤ 2 ^ 64 := (by bv_omega)
    have hsendStackOk : sendStack ≤ cap - 96 - 544 := by unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
    sym_call (spqr_send_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align (((rb.sp - 96#64) - 544#64) + 0xe8#64) selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail)
    sym_open_inv as ⟨pa1, sa1⟩; have hpa1_sub : physAvail - sendPhys ≤ pa1 := (by omega); have hsa1_sub : slotsAvail - sendSlots ≤ sa1 := (by omega)
    let sp1 := rb.sp - 96#64; let remStack := cap - 96 - 544
    rcases spqrSend_dichotomy hnp with ⟨_, _, hspqr_none⟩ | ⟨s, pqrKey, hsend_ok_eq, _, hskey, _, hmsg_len⟩
    · rw [hspqr_none] at hsome; cases hsome
    · clear hK htight hterm hdec_p hdec_s hadd_p hadd_s hpqr_len hpan hpan_b hnp hnp_pure
      refine Reaches.mono_pre (by rw [hsend_ok_eq]; dsimp only [SendResultOwn, LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn, LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrOptByteVecOwn]; exact Entails.rfl) ?_
      refine reaches_open_single_vec m.Block (((rb.sp - 96#64) - 544#64) + 0xe8#64) s.state (by sep_frame; exact Entails.rfl) ?_
      intro stCap stPtr _ _hst_le hst_lt63 _hst_ne _hst_bnd
      refine Reaches.mono_pre (by
        rw [show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 8#64 = ((rb.sp - 96#64) - 544#64) + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
          show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 16#64 = ((rb.sp - 96#64) - 544#64) + 0xf8#64 by rw [BitVec.add_assoc]; rfl,
          show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 0x18#64 = ((rb.sp - 96#64) - 544#64) + 0x100#64 by rw [BitVec.add_assoc]; rfl,
          show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 0x30#64 = ((rb.sp - 96#64) - 544#64) + 0x118#64 by rw [BitVec.add_assoc]; rfl]
        exact Entails.rfl) ?_
      sym_steps to 0x050; sym_branch hbr
      · rw [cmn1_ne_zero_of_lt_pow63 hst_lt63] at hbr; cases hbr
      · sym_bind_regs rbOk
        have hrem_ckmk : B.ckMessageKeysStack ≤ remStack := by dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
        have hrem_mkg : B.mkgGenerateKeysStack ≤ remStack := by dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
        have hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤ remStack := by dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap ⊢; omega
        have hrem_sm : B.signalMsgNewStack ≤ remStack := by dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
        have hrem_nextck : B.ckNextChainKeyStack ≤ remStack := by dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
        have hpa1_ok : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) + maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa1 := by unfold otrEncryptPhysNeed at hpa; simp only [Nat.max_eq_max] at hpa; omega
        have hsa1_ok : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) + maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa1 := by unfold otrEncryptSlotsNeed at hsa; simp only [Nat.max_eq_max] at hsa; omega
        clear hpa hsa hpa1_sub hsa1_sub hsendPhysOk hsendSlotsOk hcap
        refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
          (otr_encrypt_ok_partA1 hpl hctx deps rbOk sp1 sretPtr selfPtr ptPtr localAddrOptPtr
            remoteAddrPtr stPtr dqPt otr ptext s pqrKey stCap pa1 sa1 remStack hsp1_al hsp544 hrem_ckmk hrem_mkg hrem_aes
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpt_bnd hpt_len hskey (by omega) (by omega)) fun pc1 => ?_
        sym_open_inv as ⟨rbM, outPtr, msgPtr, msgCap, pa3, sa3⟩; subst ‹pc1 = _›
        sep_rw [(rfl : ctx = ctx)]
        exact Reaches.mono_pre (sepConj_mono_right ctx (by sep_cancel; exact Entails.rfl))
          (otr_panic_0c4_to_false hpl hctx deps pdeps rbM sp1 sretPtr selfPtr localAddrOptPtr remoteAddrPtr outPtr msgPtr stPtr
            otr ptext addrOwn serializedAddrs s pqrKey stCap msgCap pa3 sa3 remStack hsp1_al hsp544 hrem_sm hrem_nextck
            ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› hself_bnd hpt_len hidx_max hmsg_len ‹_› ‹_› ‹_› ‹_› ‹_› (by omega) (by omega) haddr)

/-! ## 4. Bundled `CliSpqrSendContracts` Record -/

/-- Bundled machine-level contracts for `spqr::send::<Coins>` and `<OutgoingTripleRatchet>::encrypt::<Coins>` matching `CliExtStoresSpqr` (`ExtDepsStoresSpqr`). -/
structure CliSpqrSendContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp) : Prop where
  spqr_send_ok : ∀ (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape pa sa (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) (spqrSendStackNeed m B callocStack hookStack))
  otr_encrypt_coins_ok : ∀ (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
      (pt : List (BitVec 8)) (ao : SepProp) (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8)) (pa sa : Nat),
      OtrValidAddrs m.Block lap rap sa_opt ao →
      AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx (otrEncryptCoinsSpec pl F K m.Heap m.Block sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa
          (otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) pt.length)
          (otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) pt.length) (otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack)))
  otr_encrypt_coins_stuck : ∀ (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
      (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8)) (ao : SepProp) (tape : List (BitVec 8)) (pa sa cap : Nat),
      rb.sp.toNat % 16 = 0 → otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap →
      rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp → rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
      sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 → sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
      ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 → otr.pqrState.length ≤ 300000 → TopStateTight F K otr.pqrState →
      ¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape) →
      otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) pt.length ≤ pa →
      otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) pt.length ≤ sa →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
          OutgoingTripleRatchetOwn m.Block sfp .full otr ∗ ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap pa sa) (SampleNttStuckPost pl)
  otr_encrypt_coins_panic : ∀ (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
      (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8)) (ao : SepProp) (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8)) (pa sa cap : Nat),
      OtrValidAddrs m.Block lap rap sa_opt ao →
      rb.sp.toNat % 16 = 0 → otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap →
      rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp → rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
      sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 → sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
      ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 → otr.pqrState.length ≤ 300000 → TopStateTight F K otr.pqrState →
      SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape) →
      (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32)) →
      otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) pt.length ≤ pa →
      otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) pt.length ≤ sa →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
          OutgoingTripleRatchetOwn m.Block sfp .full otr ∗ ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝)
/-- Constructs `CliSpqrSendContracts` from `CliSpqrSendExtDeps` and `CliSpqrSendPanicExtDeps`. -/
theorem cliSpqrSendContracts_mk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (hK : Encaps1Total K) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) :
    CliSpqrSendContracts onExit pl ctx m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre :=
  { spqr_send_ok := spqr_send_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align
    otr_encrypt_coins_ok := otr_encrypt_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align
    otr_encrypt_coins_stuck := otr_encrypt_coins_stuck m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx deps pdeps hdec_p hdec_s
    otr_encrypt_coins_panic := otr_encrypt_coins_panic m F K hK B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align }

end LibsignalBinary.Proofs.Cli.SpqrSend
