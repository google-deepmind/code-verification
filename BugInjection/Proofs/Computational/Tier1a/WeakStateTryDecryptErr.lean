/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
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
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp

/-!
# MAC-Failure `try_decrypt_with_state<Coins>` V2 Contract (`WeakStateTryDecryptErr`)

Proves `try_decrypt_with_state_mac_fail_ok`: on the `Historical/WeakState`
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
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  Reaches regsOwn StackBelow
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_left_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers
  pers_dup pers_dup_box pers_eq_self affine_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.IPM (
  ptsToUninit_merge ptsToUninit_merge_at ptsToUninit_slice0 ptsToUninit_slice
  ptsTo_reclaim ptsTo_reclaim_len ptsToU8_to_uninit ptsToU16_to_uninit ptsToU32_to_uninit
  ptsToU64_to_uninit ptsToU128_to_uninit
)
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
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator SignalProtocolError
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv Error spqrDeps spqrHkdfWith recv recvKeyToSalt? recv_key_valid
)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
  lanon_f338034f43cf1bed19add95adef97012_115Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte speTagBaseWord vecNoneNicheWord
  ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  ProtoMessageKeyData ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn VecProtoMessageKeyOwn
  RatchetStateOwn TripleRatchetOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn SignalProtocolErrorValOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsFillUninitSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses BoxSliceRegsOwn
  CreateChainResultOwn MessageKeysAt MessageKeyGenValOwn ConsumeMessageKeyResultOwn
  SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec privateKeyDerivePubBytesSpec signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetConsumeMessageKeySpec rawVecGrowOneSpec x25519Drop32CallSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed TryDecryptWithStateBounded
  serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_code leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp (
  cliHandshakeTryDecryptIR cliHandshakeTryDecryptHints
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1

set_option hygiene false in
local macro "td_call" sym:num "," nArgs:num "," nRets:num "," abi:term : tactic => do
  match nRets.getNat with
  | 0 => `(tactic| (
      iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch)
        (v1CallSpec $nArgs 0 (tdMcs m pops) $abi)
        (td_checkCall pl m pops $sym $nArgs 0 $abi (by decide +kernel)))
      iSplit; · iAssumption))
  | 1 => `(tactic| (
      iApply (VDec.V2.wpOpsG_call_1 (A := VDec.V2.arm64V2Arch)
        (v1CallSpec $nArgs 1 (tdMcs m pops) $abi)
        (td_checkCall pl m pops $sym $nArgs 1 $abi (by decide +kernel)))
      iSplit; · iAssumption))
  | 2 => `(tactic| (
      iApply (VDec.V2.wpOpsG_call_2 (A := VDec.V2.arm64V2Arch)
        (v1CallSpec $nArgs 2 (tdMcs m pops) $abi)
        (td_checkCall pl m pops $sym $nArgs 2 $abi (by decide +kernel)))
      iSplit; · iAssumption))
  | _ => Lean.Macro.throwUnsupported

set_option hygiene false in
local macro "td_call_sret" sym:num "," nArgs:num "," nRets:num "," abi:term : tactic =>
  `(tactic| (
    iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch)
      (v1CallSpecSret $nArgs $nRets (tdMcs m pops) $abi)
      (td_checkCallSret pl m pops $sym $nArgs $nRets $abi (by decide +kernel)))
    iSplit; · iAssumption))

local macro "td_call_dsimp" spec:ident : tactic =>
  `(tactic| dsimp only [v1CallSpec, v1CallSpecSret, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128, List.getD,
    List.map, Option.getD, CallSig.regsOfVals, cLocs, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64, $spec:ident])

local macro "td_jump" irBlk:ident : tactic =>
  `(tactic| (unfold $irBlk; wp_jump))

local macro "td_ret" irBlk:ident : tactic =>
  `(tactic| (unfold $irBlk; wp_ret))


local macro "u_split_l" p:term "," off:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat)
  let rec build (cur : Nat) (rem : List Nat) : Lean.MacroM Lean.Term :=
    match rem with
    | [] | [_] => `(Entails.rfl)
    | n :: rest => do
      let total := n + rest.foldl (· + ·) 0
      let next := cur + n
      let sub ← build next rest
      let curLit := Lean.Syntax.mkNumLit (toString cur)
      let totLit := Lean.Syntax.mkNumLit (toString total)
      let nLit := Lean.Syntax.mkNumLit (toString n)
      let restLit := Lean.Syntax.mkNumLit (toString (total - n))
      let nextLit := Lean.Syntax.mkNumLit (toString next)
      `(Entails.trans
          (u_split_ab (p := $p) (off := $curLit) (k := $totLit) (m := $nLit) (n := $restLit) (off2 := $nextLit) rfl rfl)
          (sepConj_mono_right _ $sub))
  build off.getNat nums.toList

local macro "u_merge_l" p:term "," off:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  match nums with
  | [] | [_] => `(Entails.rfl)
  | n0 :: rest => do
    let base := off.getNat
    let baseLit := Lean.Syntax.mkNumLit (toString base)
    let rec go (accLen : Nat) (accTerm : Lean.Term) (rem : List Nat) : Lean.MacroM Lean.Term :=
      match rem with
      | [] => return accTerm
      | n :: rs => do
        let nextOff := base + accLen
        let newLen := accLen + n
        let mLit := Lean.Syntax.mkNumLit (toString accLen)
        let nLit := Lean.Syntax.mkNumLit (toString n)
        let kLit := Lean.Syntax.mkNumLit (toString newLen)
        let off2Lit := Lean.Syntax.mkNumLit (toString nextOff)
        let step ← `(Entails.trans (sepConj_mono_left _ $accTerm)
          (u_merge_ab (p := $p) (off := $baseLit) (m := $mLit) (n := $nLit) (k := $kLit) (off2 := $off2Lit) rfl rfl))
        go newLen step rs
    go n0 (← `(Entails.rfl)) rest

local macro "u_merge_l0" p:term "," n0:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  let rec go (accLen : Nat) (accTerm : Lean.Term) (rem : List Nat) : Lean.MacroM Lean.Term :=
    match rem with
    | [] => return accTerm
    | n :: rs => do
      let newLen := accLen + n
      let mLit := Lean.Syntax.mkNumLit (toString accLen)
      let nLit := Lean.Syntax.mkNumLit (toString n)
      let kLit := Lean.Syntax.mkNumLit (toString newLen)
      let step ← `(Entails.trans (sepConj_mono_left _ $accTerm)
        (u_merge_ab0 (p := $p) (m := $mLit) (n := $nLit) (k := $kLit) rfl))
      go newLen step rs
  go n0.getNat (← `(Entails.rfl)) nums


/-! ## Stage 2b: DH Ratchet (`rcs.length < 5`, `create_chain` succeeds) -/

private theorem td_blk79_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (_E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr : BitVec 64) (msgType32 : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk recvCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (hrk2 : rk2Bs.length = 32) :
    (ctx ∗ ptsToU32 (ab 0) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
      ptsToUninit (ab 0 + 52#64) 104 ∗
      ptsTo (ab 0 + 156#64) .full rk2Bs ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 704 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsToUninit (ab 0 + 1060#64) 128 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
      ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1252#64) 128 ∗
      ((ptsToUninit (ab 0) 4 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full
          { tr with ratchet :=
            { tr.ratchet with
              rootKey := bytesToKey32 rk2Bs
              senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
              receiverChains := newRcs
              previousCounter := prevCtr } } ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688) -∗
       VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
         [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
          .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 79
      [.i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hmt [hrcs [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hnp [hns [hu1060 [hrck0 [hrck1 [hsck0 [hsck1 [hu1252 hk24]]]]]]]]]]]]]]]]]]]]
  let npb := newPub.bytes.toList
  let nsb := newPriv.bytes.toList
  let sckb := keyToBytes32 sendCk.key
  let rckb := keyToBytes32 recvCk.key
  have hnp32 : npb.length = 32 := newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hnp_t : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d : (nsb.drop 16).length = 16 := by simp [hns32]
  have hs0l : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  have hs1l : (sckb.take 16).length = 16 := by simp [hsck32]
  have hr0l : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  have hr1l : (rckb.take 16).length = 16 := by simp [hrck32]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := npb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl])) with [hnp] as [hnp0 hnp1]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1028#64) (bs := nsb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl])) with [hns] as [hns0 hns1]
  iDestruct (u_split_ab (p := ab 0) (off := 52) (k := 104) (m := 4) (n := 100) (off2 := 56) rfl rfl) with [hu52] as [hu52a hr56]
  iDestruct (u_split_ab (p := ab 0) (off := 56) (k := 100) (m := 16) (n := 84) (off2 := 72) rfl rfl) with [hr56] as [hu56 hr72]
  iDestruct (u_split_ab (p := ab 0) (off := 72) (k := 84) (m := 16) (n := 68) (off2 := 88) rfl rfl) with [hr72] as [hu72 hr88]
  iDestruct (u_split_ab (p := ab 0) (off := 88) (k := 68) (m := 16) (n := 52) (off2 := 104) rfl rfl) with [hr88] as [hu88 hr104]
  iDestruct (u_split_ab (p := ab 0) (off := 104) (k := 52) (m := 16) (n := 36) (off2 := 120) rfl rfl) with [hr104] as [hu104 hr120]
  iDestruct (u_split_ab (p := ab 0) (off := 120) (k := 36) (m := 16) (n := 20) (off2 := 136) rfl rfl) with [hr120] as [hu120 hr136]
  iDestruct (u_split_ab (p := ab 0) (off := 136) (k := 20) (m := 4) (n := 16) (off2 := 140) rfl rfl) with [hr136] as [hu136 hu140]
  iDestruct (u_split_ab (p := ab 0) (off := 292) (k := 704) (m := 368) (n := 336) (off2 := 660) rfl rfl) with [hu292] as [hu292a hr660]
  iDestruct (u_split_ab (p := ab 0) (off := 660) (k := 336) (m := 16) (n := 320) (off2 := 676) rfl rfl) with [hr660] as [hu660 hr676]
  iDestruct (u_split_ab (p := ab 0) (off := 676) (k := 320) (m := 16) (n := 304) (off2 := 692) rfl rfl) with [hr676] as [hu676 hu692a]
  iDestruct (u_split_ab (p := ab 0) (off := 1060) (k := 128) (m := 16) (n := 112) (off2 := 1076) rfl rfl) with [hu1060] as [hu1060a hr1076]
  iDestruct (u_split_ab (p := ab 0) (off := 1076) (k := 112) (m := 16) (n := 96) (off2 := 1092) rfl rfl) with [hr1076] as [hu1076 hr1092]
  iDestruct (u_split_ab (p := ab 0) (off := 1092) (k := 96) (m := 16) (n := 80) (off2 := 1108) rfl rfl) with [hr1092] as [hu1092 hr1108]
  iDestruct (u_split_ab (p := ab 0) (off := 1108) (k := 80) (m := 16) (n := 64) (off2 := 1124) rfl rfl) with [hr1108] as [hu1108 hr1124]
  iDestruct (u_split_ab (p := ab 0) (off := 1124) (k := 64) (m := 16) (n := 48) (off2 := 1140) rfl rfl) with [hr1124] as [hu1124 hr1140]
  iDestruct (u_split_ab (p := ab 0) (off := 1140) (k := 48) (m := 16) (n := 32) (off2 := 1156) rfl rfl) with [hr1140] as [hu1140 hu1156]
  iCombine hrcs hrk2p hmfj hpc hu200 hpqr hlik hrik hu292a hu692a hu1060a hu1156 hu1252 hk24 as hSave79
  iDestruct (hide_hyp) with [hSave79] as ⟨%S79, [%hS79 hSave79]⟩
  dsimp only [ptsToU32]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1220#64) (ab 0 + 1236#64) (by rfl) (ab_add (ab 0) (a := 1220) (b := 16) (c := 1236) rfl).symm hs0l hs1l)
  iFrame [hsck0 hsck1]; iIntros [hsck0 hsck1]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 996#64) (ab 0 + 1012#64) (by rfl) (ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl).symm hnp_t hnp_d)
  iFrame [hnp0 hnp1]; iIntros [hnp0 hnp1]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1028#64) (ab 0 + 1044#64) (by rfl) (ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl).symm hns_t hns_d)
  iFrame [hns0 hns1]; iIntros [hns0 hns1]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm)
  iFrame [hu1076 hu1092]; iIntros [hu1076 hu1092]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1188#64) (ab 0 + 1204#64) (by rfl) (ab_add (ab 0) (a := 1188) (b := 16) (c := 1204) rfl).symm hr0l hr1l)
  iFrame [hrck0 hrck1]; iIntros [hrck0 hrck1]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm)
  iFrame [hu1108 hu1124]; iIntros [hu1108 hu1124]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_79
  iDestruct (hS79) with [hSave79] as [[[[[[[[[[[[[hrcs hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292a] hu692a] hu1060a] hu1156] hu1252] hk24]
  iDestruct (ptsTo_of_w128 hnp_t) with [hu56] as hu56
  iDestruct (ptsTo_of_w128 hnp_d) with [hu72] as hu72
  iDestruct (ptsTo_of_w128 hns_t) with [hu88] as hu88
  iDestruct (ptsTo_of_w128 hns_d) with [hu104] as hu104
  iDestruct (ptsTo_of_w128 hs1l) with [hu120] as hu120
  iDestruct (ptsTo_of_w128 hs0l) with [hu140] as hu140
  iDestruct (ptsTo_of_w128 hr0l) with [hu660] as hu660
  iDestruct (ptsTo_of_w128 hr1l) with [hu676] as hu676
  iMod (u_reclaim4 _ _) with [hmt] as hu0_4
  iMod (ptsTo_reclaim_len 16 hnp_t) with [hnp0] as r996
  iMod (ptsTo_reclaim_len 16 hnp_d) with [hnp1] as r1012
  iMod (ptsTo_reclaim_len 16 hns_t) with [hns0] as r1028
  iMod (ptsTo_reclaim_len 16 hns_d) with [hns1] as r1044
  iMod (u_reclaim16 _ _) with [hu1076] as r1076
  iMod (u_reclaim16 _ _) with [hu1092] as r1092
  iMod (u_reclaim16 _ _) with [hu1108] as r1108
  iMod (u_reclaim16 _ _) with [hu1124] as r1124
  iMod (u_reclaim16 _ _) with [hu1140] as r1140
  iMod (ptsTo_reclaim_len 16 hr0l) with [hrck0] as r1188
  iMod (ptsTo_reclaim_len 16 hr1l) with [hrck1] as r1204
  iMod (ptsTo_reclaim_len 16 hs0l) with [hsck0] as r1220
  iMod (ptsTo_reclaim_len 16 hs1l) with [hsck1] as r1236
  iDestruct (u_merge_ab (k := 320) rfl rfl) with [hu692a r996] as hm1
  iDestruct (u_merge_ab (k := 336) rfl rfl) with [hm1 r1012] as hm2
  iDestruct (u_merge_ab (k := 352) rfl rfl) with [hm2 r1028] as hm3
  iDestruct (u_merge_ab (k := 368) rfl rfl) with [hm3 r1044] as hm4
  iDestruct (u_merge_ab (k := 384) rfl rfl) with [hm4 hu1060a] as hm5
  iDestruct (u_merge_ab (k := 400) rfl rfl) with [hm5 r1076] as hm6
  iDestruct (u_merge_ab (k := 416) rfl rfl) with [hm6 r1092] as hm7
  iDestruct (u_merge_ab (k := 432) rfl rfl) with [hm7 r1108] as hm8
  iDestruct (u_merge_ab (k := 448) rfl rfl) with [hm8 r1124] as hm9
  iDestruct (u_merge_ab (k := 464) rfl rfl) with [hm9 r1140] as hm10
  iDestruct (u_merge_ab (k := 496) rfl rfl) with [hm10 hu1156] as hm11
  iDestruct (u_merge_ab (k := 512) rfl rfl) with [hm11 r1188] as hm12
  iDestruct (u_merge_ab (k := 528) rfl rfl) with [hm12 r1204] as hm13
  iDestruct (u_merge_ab (k := 544) rfl rfl) with [hm13 r1220] as hm14
  iDestruct (u_merge_ab (k := 560) rfl rfl) with [hm14 r1236] as hm15
  iDestruct (u_merge_ab (k := 688) rfl rfl) with [hm15 hu1252] as hu692_688
  iMaterialize hu200 as ⟨%pad4, %hpad4, hpad4p⟩
  have hpack_tr :
      (((((((((((((VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
        ptsTo (ab 0 + 52#64) .full (leBytes32 1#32)) ∗
        ptsTo (ab 0 + 56#64) .full (npb.take 16)) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ∗
        ptsTo (ab 0 + 88#64) .full (nsb.take 16)) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16)) ∗
        ptsTo (ab 0 + 120#64) .full (sckb.take 16)) ∗
        ptsTo (ab 0 + 136#64) .full (leBytes32 (word32OfBytesLE ((sckb.drop 16).take 4) 0))) ∗
        ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) ∗
        ptsTo (ab 0 + 156#64) .full rk2Bs) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
        ptsTo (ab 0 + 196#64) .full (leBytes32 prevCtr)) ∗ ptsTo (ab 0 + 200#64) .full pad4) ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full
        { tr with ratchet :=
          { tr.ratchet with
            rootKey := bytesToKey32 rk2Bs
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := newRcs
            previousCounter := prevCtr } } := by
    iStart as [[[[[[[[[[[[[hrcs h52] h56] h72] h88] h104] h120] h136] h140] hrk2] hmfj] hpc] hpad] [hpqr [hlik hrik]]]
    dsimp only [TripleRatchetOwn, RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU32]
    rw [keyToBytes32_bytesToKey32 hrk2,
        ab_add (ab 0) (a := 28) (b := 24) (c := 52) rfl, ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl,
        ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl, ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl,
        ab_add (ab 0) (a := 28) (b := 128) (c := 156) rfl, ab_add (ab 0) (a := 28) (b := 160) (c := 188) rfl,
        ab_add (ab 0) (a := 28) (b := 168) (c := 196) rfl, ab_add (ab 0) (a := 28) (b := 172) (c := 200) rfl,
        ab_add (ab 0) (a := 28) (b := 176) (c := 204) rfl, ab_add (ab 0) (a := 28) (b := 200) (c := 228) rfl,
        ab_add (ab 0) (a := 28) (b := 232) (c := 260) rfl]
    iCombine h56 h72 as hpkAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hnp_t]; bv_omega) (by omega), List.take_append_drop])) with [hpkAll] as hpkAll
    iCombine h88 h104 as hskAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hns_t]; bv_omega) (by omega), List.take_append_drop])) with [hskAll] as hskAll
    iCombine h120 h136 h140 as hckIn
    iDestruct (Entails.of_eq (by
      rw [← ab_add (ab 0) (a := 120) (b := 16) (c := 136) rfl, ← ab_add (ab 0) (a := 120) (b := 20) (c := 140) rfl])) with [hckIn] as hckIn
    iDestruct (pack_ck36_at (ab 0 + 120#64) sendCk (ab0_off_bound hab (off := 120) (len := 36) (by omega))) with [hckIn] as hckAll
    iSplit; · exact ab0_off_bound hab (off := 28) (len := 264) (by omega)
    iSplitR [hpqr hlik hrik]
    · iExists pad4
      iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 176) (by omega), hpad4⟩
      iSplitL [hrcs]; · iExact hrcs
      iSplitR [hrk2 hmfj hpc hpad]
      · iSplit; · exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
        iSplitL [h52]; · iExact h52
        iSplitR [hckAll]
        · iSplit; · exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
          iSplitL [hpkAll]
          · iSplit; · exact ab0_off_bound hab (off := 56) (len := 32) (by omega)
            iExact hpkAll
          · iSplit; · exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
            iExact hskAll
        · iExact hckAll
      · iFrame
    · iFrame
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (npb.take 16)) (show BitVec.ofNat 64 (28 + 28) = 56#64 from rfl))) with [hu56] as hu56
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (npb.drop 16)) (show BitVec.ofNat 64 (28 + 44) = 72#64 from rfl))) with [hu72] as hu72
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (nsb.take 16)) (show BitVec.ofNat 64 (28 + 60) = 88#64 from rfl))) with [hu88] as hu88
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (nsb.drop 16)) (show BitVec.ofNat 64 (28 + 76) = 104#64 from rfl))) with [hu104] as hu104
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (sckb.take 16)) (show BitVec.ofNat 64 (28 + 92) = 120#64 from rfl))) with [hu120] as hu120
  dsimp only [ptsToU32]
  iCombine hrcs hu52a hu56 hu72 hu88 hu104 hu120 hu136 hu140 hrk2p hmfj hpc hpad4p as htrLeft
  iCombine hlik hrik as hlr; iCombine hpqr hlr as htrRight
  iCombine htrLeft htrRight as htrAll
  iDestruct (hpack_tr) with [htrAll] as htrOut
  iApply hk24
  iFrame


private theorem td_blk73_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr newBuf serPtr rcBuf : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (prevCtr : BitVec 32)
    (rcCap pa4 sa4 : Nat)
    (hrk2 : rk2.length = 32) (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hlt_cap : tr.ratchet.receiverChains.length < rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (hrcs_lt5 : tr.ratchet.receiverChains.length < 5) :
    let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
        previousCounter := prevCtr }
    (ctx ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 oldChs.length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
      m.Block rcBuf (104 * rcCap) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey recvCk)) ∗
      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      ptsToU32 (ab 0) .full msgType32 ∗
      ptsToUninit (ab 0 + 52#64) 104 ∗ ptsTo (ab 0 + 156#64) .full rk2 ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 592 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsToUninit (ab 0 + 1060#64) 128 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
      ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1252#64) 128 ∗ m.Heap pa4 sa4 ∗
      ((ptsToUninit (ab 0) 4 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688 ∗ m.Heap pa4 sa4) -∗
       VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
         [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
          .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 73
      [.i64 (BitVec.ofNat 64 oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
       .i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro oldChs newRc appendedRcs rs'
  iStart as [#hctx [hcap [hbuf [hlen [hsl [hun [hblk [hckPb [hnbBs [hnbBlk [hserBs [hserBlk [hmt [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu404 [hnp [hns [hu1060 [hrck0 [hrck1 [hsck0 [hsck1 [hu1252 [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * oldChs.length)
  have hmadd_eq : rcBuf + BitVec.ofNat 64 oldChs.length * BitVec.zeroExtend 64 104#32 = elemPtr := by
    dsimp only [elemPtr]; congr 1; exact mul_104_bv (n := oldChs.length) (by omega)
  have hmadd_eq' : rcBuf + BitVec.ofNat 64 oldChs.length * 104#64 = elemPtr := hmadd_eq
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h1 : 104 * oldChs.length < 2 ^ 64 := by omega
    have h2 : elemPtr.toNat = rcBuf.toNat + 104 * oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat h1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsplit_un : ptsToUninit elemPtr (104 * (rcCap - oldChs.length)) =
      (ptsToUninit elemPtr 16 ∗ ptsToUninit (elemPtr + 16#64) 16 ∗
        ptsToUninit (elemPtr + 32#64) 16 ∗ ptsToUninit (elemPtr + 48#64) 16 ∗
        ptsToUninit (elemPtr + 64#64) 8 ∗ ptsToUninit (elemPtr + 72#64) 16 ∗
        ptsToUninit (elemPtr + 88#64) 16 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap - (oldChs.length + 1)))) := by
    have hrem : 104 * (rcCap - oldChs.length) = 104 + 104 * (rcCap - (oldChs.length + 1)) := by omega
    have ha104 : elemPtr + BitVec.ofNat 64 104 = rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1)) := by
      dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hrem, ptsToUninit_add (by omega), ha104]
    rw [show (104 : Nat) = 16 + (16 + (16 + (16 + (8 + (16 + 16))))) by decide]
    repeat rw [ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  iDestruct (Entails.of_eq hsplit_un) with [hun] as [he0 [he16 [he32 [he48 [he64 [he72 [he88 hunRem]]]]]]]
  iDestruct (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (ab 0 + 372#64) (elemPtr + 72#64) (by bv_omega)) with [hckPb] as
    ⟨%ckBs, [%hckBs [hckBsP hwandCk]]⟩
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := ckBs) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl])) with [hckBsP] as [hck0 hck1]
  have hck0l : (ckBs.take 16).length = 16 := by simp [hckBs]
  have hck1l : (ckBs.drop 16).length = 16 := by simp [hckBs]
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 64#64) 8) hmadd_eq.symm)) with [he64] as he64
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 72#64) 16) hmadd_eq.symm)) with [he72] as he72
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 88#64) 16) hmadd_eq.symm)) with [he88] as he88
  iCombine hcap hsl hunRem hblk hwandCk hnbBs hnbBlk hserBs hserBlk hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik hu292 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hheap hk24 as hSave73
  iDestruct (hide_hyp) with [hSave73] as ⟨%S73, [%hS73 hSave73]⟩
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_storePair64_uninit elemPtr (elemPtr + 8#64) hmadd_eq.symm rfl)
  iFrame [he0]; iIntros [he0a he0b]
  wp_steps
  iApply (td_storePair64_uninit (elemPtr + 32#64) (elemPtr + 40#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hmadd_eq']) (by bv_omega))
  iFrame [he32]; iIntros [he32a he32b]
  wp_steps
  iApply (td_storePair64_uninit (elemPtr + 16#64) (elemPtr + 24#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hmadd_eq']) (by bv_omega))
  iFrame [he16]; iIntros [he16a he16b]
  wp_steps
  iApply (td_storePair64_uninit (elemPtr + 48#64) (elemPtr + 56#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hmadd_eq']) (by bv_omega))
  iFrame [he48]; iIntros [he48a he48b]
  wp_steps
  wp_branch hz33
  · exfalso; revert hz33; decide
  · iDestruct (hS73) with [hSave73] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hcap hsl] hunRem] hblk] hwandCk] hnbBs] hnbBlk] hserBs] hserBlk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hheap] hk24]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 64#64) .full (leBytes64 0#64)) hmadd_eq)) with [he64] as he64
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 72#64) .full _) hmadd_eq)) with [he72] as he72
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 88#64) .full _) hmadd_eq)) with [he88] as he88
    iDestruct (ptsTo_of_w128 hck0l) with [he72] as he72
    iDestruct (ptsTo_of_w128 hck1l) with [he88] as he88
    iCombine he72 he88 as he72All
    iDestruct (Entails.of_eq (by
      rw [ptsTo_join_step (by rw [hck0l]; bv_omega) (by omega), List.take_append_drop])) with [he72All] as he72All
    iApplyWand hwandCk he72All as hckAtElem
    let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
    have hpack_ch :
        (((((((((((ptsTo elemPtr .full (leBytes64 33#64) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 newBuf)) ∗
          ptsTo (elemPtr + 16#64) .full (leBytes64 33#64)) ∗
          ptsTo newBuf .full sm.senderRatchetKey.serialize) ∗ m.Block newBuf 33) ∗
          ptsTo (elemPtr + 24#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 32#64) .full (leBytes64 1#64)) ∗
          ptsTo (elemPtr + 40#64) .full (leBytes64 0#64)) ∗
          ptsTo (elemPtr + 48#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 56#64) .full (leBytes64 8#64)) ∗
          ptsTo (elemPtr + 64#64) .full (leBytes64 0#64)) ∗
          OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ⊢
        ProtoChainOwn m.Block elemPtr .full newCh := by
      iStart as [[[[[[[[[[[he0a he0b] he16a] hnbBs] hnbBlk] he16b] he32a] he32b] he48a] he48b] he64] hckE]
      dsimp only [ProtoChainOwn, newCh, ProtoChainData.ofReceiverChain, newRc]
      iSplit; · exact helem_bnd
      iSplitL [he0a he0b he16a hnbBs hnbBlk]
      · dsimp only [RustVecU8Own, ptsToU64]
        iExists 33, newBuf
        iSplit; · exact ⟨by omega, by omega, by decide, hnb_nz, by omega⟩
        rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]
        iFrame
      · iSplitL [he16b he32a he32b]
        · dsimp only [RustVecU8Own, ptsToU64]
          iExists 0, 1#64
          iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide⟩
          simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
          iFrame
        · iSplitL [he48a he48b he64]
          · dsimp only [VecProtoMessageKeyOwn, ptsToU64]
            iExists 0, 8#64
            iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩
            simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
            iFrame
          · dsimp only [Option.map]; iExact hckE
    iCombine he0a he0b he16a hnbBs hnbBlk he16b he32a he32b he48a he48b he64 hckAtElem as hchIn
    iDestruct (hpack_ch) with [hchIn] as hchOut
    iCombine hsl hchOut as hslIn
    iDestruct (protoChainSlice_append_singleton m.Block oldChs rcBuf newCh (by omega)) with [hslIn] as hslApp
    iMod (ptsTo_reclaim_len 16 hck0l) with [hck0] as r372
    iMod (ptsTo_reclaim_len 16 hck1l) with [hck1] as r388
    iDestruct (u_merge_ab (k := 32) rfl rfl) with [r372 r388] as hu372_32
    iMod (ptsTo_reclaim_len 33 hser33) with [hserBs] as hserUn
    iCombine hcap hbuf hlen hslApp hunRem hblk hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hk24 as hFrm74
    iDestruct (hide_hyp) with [hFrm74] as ⟨%F74, [%hF74 hFrm74]⟩
    wp_steps
    iDestruct (E.deallocFn serPtr 33 pa4 sa4) with [#hctx] as #hde74
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block serPtr 33 pa4 sa4 m.freeStackNeed)
    iSplitL [hserUn hserBlk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplit; · exact ⟨rfl, hserNz⟩
      iFrame
    · iClear hde74; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      iDestruct (hF74) with [hFrm74] as [[[[[[[[[[[[[[[[[[[[[[[[[[hcap hbuf] hlen] hslApp] hunRem] hblk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hk24]
      let appendedChs := oldChs ++ [newCh]
      have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by
        simp [appendedRcs, appendedChs, oldChs, newCh]
      have happ_len : appendedChs.length = oldChs.length + 1 := by simp [appendedChs]
      have hlen1 : BitVec.ofNat 64 oldChs.length + 1#64 = BitVec.ofNat 64 appendedChs.length := by
        rw [happ_len]; bv_omega
      have hdrop_map : (appendedRcs.drop (appendedRcs.length - 5)).map ProtoChainData.ofReceiverChain =
          appendedChs.drop (appendedChs.length - 5) := by
        rw [List.map_drop, happ_map, show appendedChs.length = appendedRcs.length by simp [appendedChs, appendedRcs, oldChs]]
      iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 44#64) .full (leBytes64 w)) hlen1)) with [hlen] as hlen
      iCombine hcap hbuf hslApp hunRem hblk hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hheap hk24 as hS75
      iDestruct (hide_hyp) with [hS75] as ⟨%S75, [%hS75 hS75]⟩
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_74
      wp_steps; wp_branch hlt6
      · iDestruct (hS75) with [hS75] as [[[[[[[[[[[[[[[[[[[[[[[[[[hcap hbuf] hslApp] hunRem] hblk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hheap] hk24]
        have hle5 : appendedChs.length ≤ 5 := by
          rw [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq, BitVec.lt_def,
              ofNat64_toNat (by omega)] at hlt6
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega
        have hdrop0 : appendedChs.drop (appendedChs.length - 5) = appendedChs := by
          rw [Nat.sub_eq_zero_of_le hle5, List.drop_zero]
        have hpack_v : (((((ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
            ptsTo (ab 0 + 36#64) .full (leBytes64 rcBuf)) ∗
            ptsTo (ab 0 + 44#64) .full (leBytes64 (BitVec.ofNat 64 appendedChs.length))) ∗
            ProtoChainSliceOwn m.Block rcBuf .full appendedChs) ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap - (oldChs.length + 1)))) ∗
            m.Block rcBuf (104 * rcCap)) ⊢
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full ((appendedRcs.drop (appendedRcs.length - 5)).map .ofReceiverChain) := by
          iStart as [[[[[hcap hbuf] hlen] hsl] hun] hblk]
          rw [hdrop_map, hdrop0, ← happ_len]; dsimp only [VecProtoChainOwn, ptsToU64]
          iExists rcCap, rcBuf
          iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega), by omega, hc63, h104, hbnz, hbal, hbbnd⟩
          have hcne : rcCap ≠ 0 := by omega
          simp only [hcne, ↓reduceIte, happ_len, ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl,
            ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl]
          iFrame
        iCombine hcap hbuf hlen hslApp hunRem hblk as hvIn
        iDestruct (hpack_v) with [hvIn] as hvecOut
        iDestruct (u_merge_ab (k := 112) rfl rfl) with [hu292 hu372_32] as hm1
        iDestruct (u_merge_ab (k := 704) rfl rfl) with [hm1 hu404] as hu292_704
        iApply (td_blk79_ok E ab retPost tailPost hab smPtr sretPtr statePtr msgType32 tr newPub newPriv
          rk2 sendCk recvCk (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2)
        dsimp only [ptsToU64]; iFrame
        iIntros [hu0 [htr [hu292 [h660 [h676 hu692]]]]]
        iApply hk24; iFrame
      · iDestruct (hS75) with [hS75] as [[[[[[[[[[[[[[[[[[[[[[[[[[hcap hbuf] hslApp] hunRem] hblk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hheap] hk24]
        have hge6 : 6 ≤ appendedChs.length := by
          rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def,
              ofNat64_toNat (by omega)] at hlt6
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega
        exfalso; omega


set_option maxHeartbeats 800000 in
private theorem td_blk53_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (pa1 sa1 : Nat)
    (hrk2 : rk2.length = 32) (hrcs_lt5 : tr.ratchet.receiverChains.length < 5)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1) :
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
        previousCounter := prevCtr }
    (ctx ∗ ptsToU32 (ab 0) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk2, sendCk)) ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 964#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 968#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsTo (ab 0 + 1060#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗
      ptsToUninit (ab 0 + 1156#64) 32 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1220#64) 160 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      m.Heap pa1 sa1 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
         sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (ptsToUninit (ab 0) 4 ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 688 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          m.Heap pa4 sa4) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
          [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
           .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 53
      [.i64 smPtr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 sretPtr, .i64 statePtr] tailPost := by
  intro newRc appendedRcs prevCtr rs'
  iStart as [#hctx [hmt [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc2 [hu444 [h948 [h964 [h968 [hu984 [hnp [hns [h1060 [hu1076 [h1156 [h1188 [h1204 [hu1220 [hsmPk [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk24] as ⟨%K53, [%hK53 hk24]⟩
  let sckb := keyToBytes32 sendCk.key
  let rckb := keyToBytes32 recvCk.key
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iDestruct hcc2 as [%_hcc2P [hcct [hrk2 [%_hckB [hsckK hsckI]]]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [hrk2] as hrk2
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl) with [hsckK] as hsckK
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes32 sendCk.index))
    (by rw [ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl, ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl]))) with [hsckI] as hsckI
  iDestruct (split_rk32_at (ab 0 + 376#64) rk2 hrk2) with [hrk2] as [hrk2a [hrk2b [hrk2c hrk2d]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 4) (c := 380) rfl) with [hrk2b] as hrk2b
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 12) (c := 388) rfl) with [hrk2c] as hrk2c
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 28) (c := 404) rfl) with [hrk2d] as hrk2d
  iCombine hsckK hsckI as hsckIn
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 408#64) .full sckb ∗ ptsTo p .full (leBytes32 sendCk.index))
    (ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl).symm)) with [hsckIn] as hsckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) sendCk) with [hsckIn] as [hsckT [hsckM hsckD]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl) with [hsckM] as hsckM
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 20) (c := 428) rfl) with [hsckD] as hsckD
  have hunf_old : OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ⊢
      ptsTo (ab 0 + 52#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
      ptsTo (ab 0 + 88#64) .full oldSc.ratchetKey.privateKey.bytes.toList ∗
      ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
      ptsTo (ab 0 + 152#64) .full (leBytes32 oldSc.chainKey.index) := by
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32]
    iStart as [%_h1 [ht [[%_h2 [[%_h3 hpk] [%_h4 hsk]]] [%_h5 [hckK hckI]]]]]
    rw [ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl, ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl,
        ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl, ab_add (ab 0) (a := 120) (b := 32) (c := 152) rfl]
    iFrame
  iDestruct (hunf_old) with [hosc] as [ho52 [ho56 [ho88 [ho120 ho152]]]]
  iMod (ptsTo_reclaim_len 32 (by decide : (List.replicate 32 0#8).length = 32)) with [hz32] as hu156
  iDestruct (u_split_ab (p := ab 0) (off := 156) (k := 32) (m := 4) (n := 28) (off2 := 160) rfl rfl) with [hu156] as [hu156a hr160]
  iDestruct (u_split_ab (p := ab 0) (off := 160) (k := 28) (m := 8) (n := 20) (off2 := 168) rfl rfl) with [hr160] as [hu160 hr168]
  iDestruct (u_split_ab (p := ab 0) (off := 168) (k := 20) (m := 16) (n := 4) (off2 := 184) rfl rfl) with [hr168] as [hu168 hu184]
  iDestruct (u_split_ab (p := ab 0) (off := 1220) (k := 160) (m := 16) (n := 144) (off2 := 1236) rfl rfl) with [hu1220] as [hu1220a hr1236]
  iDestruct (u_split_ab (p := ab 0) (off := 1236) (k := 144) (m := 16) (n := 128) (off2 := 1252) rfl rfl) with [hr1236] as [hu1236 hu1252]
  have hrk2cl : ((rk2.drop 12).take 16).length = 16 := by simp [hrk2]
  have hsckTl : (sckb.take 16).length = 16 := by simp [hsck32]
  have hsckDl : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  iCombine hmt hrcs ho52 ho56 ho88 ho120 hmfj hu200 hpqr hlik hrik hu292 hcct hu444 h948 h964 h968 hu984 hnp hns h1060 hu1076 h1156 h1188 h1204 hu1252 hsmPk hheap hk24 as hS53
  iDestruct (hide_hyp) with [hS53] as ⟨%S53, [%hS53 hS53]⟩
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1220#64) (ab 0 + 1236#64) (by rfl) (ab_add (ab 0) (a := 1220) (b := 16) (c := 1236) rfl).symm)
  iFrame [hu1220a hu1236]; iIntros [hu1220a hu1236]
  wp_steps
  iDestruct (hS53) with [hS53] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hmt hrcs] ho52] ho56] ho88] ho120] hmfj] hu200] hpqr] hlik] hrik] hu292] hcct] hu444] h948] h964] h968] hu984] hnp] hns] h1060] hu1076] h1156] h1188] h1204] hu1252] hsmPk] hheap] hk24]
  iDestruct (ptsTo_of_w128 hrk2cl) with [hu168] as hu168
  iDestruct (ptsTo_of_w128 hsckDl) with [hu1220a] as hu1220a
  iDestruct (ptsTo_of_w128 hsckTl) with [hu1236] as hu1236
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 196#64) .full (leBytes32 w)) (prevCtr_csinc_eq oldSc.chainKey.index))) with [hpc] as hpc
  iCombine hu156a hu160 hu168 hu184 as h156In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 156) (b := 4) (c := 160) rfl, ← ab_add (ab 0) (a := 156) (b := 12) (c := 168) rfl,
        ← ab_add (ab 0) (a := 156) (b := 28) (c := 184) rfl])) with [h156In] as h156In
  iDestruct (join_rk32_at (ab 0 + 156#64) rk2 hrk2) with [h156In] as hrk2At156
  iMod (u_reclaim4 _ _) with [hcct] as r372
  iMod (u_reclaim4 _ _) with [hrk2a] as r376
  iMod (u_reclaim8 _ _) with [hrk2b] as r380
  iMod (ptsTo_reclaim_len 16 hrk2cl) with [hrk2c] as r388
  iMod (u_reclaim4 _ _) with [hrk2d] as r404
  iMod (ptsTo_reclaim_len 16 hsckTl) with [hsckT] as r408
  iMod (u_reclaim4 _ _) with [hsckM] as r424
  iMod (ptsTo_reclaim_len 16 hsckDl) with [hsckD] as r428
  iDestruct (u_merge_ab (k := 8) rfl rfl) with [r372 r376] as ha1
  iDestruct (u_merge_ab (k := 16) rfl rfl) with [ha1 r380] as ha2
  iDestruct (u_merge_ab (k := 32) rfl rfl) with [ha2 r388] as hu372_32
  iDestruct (u_merge_ab (k := 20) rfl rfl) with [r404 r408] as hb1
  iDestruct (u_merge_ab (k := 24) rfl rfl) with [hb1 r424] as hb2
  iDestruct (u_merge_ab (k := 40) rfl rfl) with [hb2 r428] as hu404_40
  iCombine h948 h964 h968 as h948In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl, ← ab_add (ab 0) (a := 948) (b := 20) (c := 968) rfl])) with [h948In] as h948In
  iDestruct (pack_ck36_at (ab 0 + 948#64) recvCk (ab0_off_bound hab (off := 948) (len := 36) (by omega))) with [h948In] as hck948
  iMod (u_reclaim4 _ _) with [ho52] as r52
  iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length) with [ho56] as r56
  iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.privateKey.bytes.toList_length) with [ho88] as r88
  have hock32 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hrck_d16 : ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [keyToBytes32, leBytes32]
  iMod (ptsTo_reclaim_len 32 hock32) with [ho120] as r120
  iMod (u_reclaim4 _ _) with [ho152] as r152
  iDestruct (u_merge_ab (k := 36) rfl rfl) with [r52 r56] as hc1
  iDestruct (u_merge_ab (k := 68) rfl rfl) with [hc1 r88] as hc2
  iDestruct (u_merge_ab (k := 100) rfl rfl) with [hc2 r120] as hc3
  iDestruct (u_merge_ab (k := 104) rfl rfl) with [hc3 r152] as hu52_104
  iMod (ptsTo_reclaim_len 16 hrck_d16) with [h1060] as r1060
  iDestruct (u_merge_ab (k := 96) rfl rfl) with [r1060 hu1076] as hd1
  iDestruct (u_merge_ab (k := 128) rfl rfl) with [hd1 h1156] as hu1060_128
  iCombine hmt hrcs hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404_40 hu444 hck948 hu984 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hk24 as hFrmPk
  iDestruct (hide_hyp) with [hFrmPk] as ⟨%FPk, [%hFPk hFrmPk]⟩
  iDestruct (E.pkSerFn (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1) with [#hctx] as #hpkFn
  td_call 13, 1, 2, (publicKeySerializeSpec m (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1)
  iSplitL [hsmPk hheap]
  · td_call_dsimp publicKeySerializeSpec
    iSplit; · exact ⟨rfl, by omega, by omega⟩
    iFrame
  · iClear hpkFn; td_call_dsimp publicKeySerializeSpec
    iIntros %serPtr %serLen [hsmPk [hbox hheap]]
    iDestruct (Entails.of_eq (by rfl : BoxSliceRegsOwn m.Block _ _ _ = BoxSliceRegsOwn m.Block serPtr serLen sm.senderRatchetKey.serialize)) with [hbox] as hbox
    dsimp only [BoxSliceRegsOwn]
    iDestruct hbox as [%hserP hserBack]
    rcases hserP with ⟨_, hserNz, hserBnd, hserLen⟩
    rw [hser33] at hserLen hserBnd
    subst hserLen
    wp_steps; wp_branch hbit
    · wp_steps; wp_branch hz33
      · exfalso; revert hz33; decide
      · wp_steps
        iDestruct (E.noAllocShimFn) with [#hctx] as #hshimFn
        td_call 2, 0, 0, rustNoAllocShimSpec
        iSplitL []; · td_call_dsimp rustNoAllocShimSpec; iPureIntro
        iClear hshimFn; td_call_dsimp rustNoAllocShimSpec; iIntros _
        wp_steps
        iCombine hFrmPk hsmPk hserBack as hFrmAl
        iDestruct (hide_hyp) with [hFrmAl] as ⟨%FAl, [%hFAl hFrmAl]⟩
        iDestruct (E.allocFn 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)) with [#hctx] as #halFn
        td_call 0, 2, 1, (tdAllocSpec m.Heap m.Block 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) m.mallocStackNeed)
        iSplitL [hheap]
        · td_call_dsimp tdAllocSpec
          iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
          iExact hheap
        · iClear halFn; td_call_dsimp tdAllocSpec
          iIntros %newBuf [%hnbP [hnbUn [hnbBlk hheap]]]
          rcases hnbP with ⟨hnb_nz, _, hnb_bnd⟩
          wp_steps; wp_branch hnz_b
          · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
          · iDestruct (hFAl) with [hFrmAl] as [[hFrmPk hsmPk] hserBack]
            iDestruct (Entails.of_eq (by rw [hser33]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte] :
              (if sm.senderRatchetKey.serialize.length = 0 then emp
                else ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr sm.senderRatchetKey.serialize.length) =
              (ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33))) with [hserBack] as [hserBs hserBlk]
            iCombine hFrmPk hsmPk hnbBlk hserBlk hheap as hFrmMc
            iDestruct (hide_hyp) with [hFrmMc] as ⟨%FMc, [%hFMc hFrmMc]⟩
            wp_steps
            iDestruct (E.memcpyFn .full sm.senderRatchetKey.serialize) with [#hctx] as #hmcFn
            td_call 24, 3, 1, (memcpyUninitSpec .full sm.senderRatchetKey.serialize)
            iSplitL [hnbUn hserBs]
            · td_call_dsimp memcpyUninitSpec
              iSplit; · exact ⟨by rw [hser33]; rfl, by simpa using hnb_bnd, by simpa [hser33] using hserBnd⟩
              iFrame
            · iClear hmcFn; td_call_dsimp memcpyUninitSpec
              iIntros %_mc [hnbBs [hserBs %_h]]
              wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_66
              iDestruct (hFMc) with [hFrmMc] as [[[[hFrmPk hsmPk] hnbBlk] hserBlk] hheap]
              iDestruct (hFPk) with [hFrmPk] as [[[[[[[[[[[[[[[[[[[[[[[[hmt hrcs] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404_40] hu444] hck948] hu984] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hk24]
              iCombine hmt hrcs hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_40 hu444 hu984 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hk24 as hFrmCk
              iDestruct (hide_hyp) with [hFrmCk] as ⟨%FCk, [%hFCk hFrmCk]⟩
              wp_steps
              iDestruct (E.ckToPbFn (ab 0 + 372#64) (ab 0 + 948#64) .full recvCk
                (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)) with [#hctx] as #hckFn
              td_call_sret 6, 1, 0, (chainKeyToPbSpec m.Heap m.Block (ab 0 + 372#64) (ab 0 + 948#64) .full recvCk
                (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33) m.mallocStackNeed)
              iSplitL [hu372_32 hck948 hheap]
              · td_call_dsimp chainKeyToPbSpec
                iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega), by omega, by omega⟩
                iFrame
              · iClear hckFn; td_call_dsimp chainKeyToPbSpec
                iIntros [hckPb [hck948 hheap]]
                iDestruct (hFCk) with [hFrmCk] as [[[[[[[[[[[[[[[[[[[[[[[[[[[hmt hrcs] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_40] hu444] hu984] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hk24]
                have hrecl_948 : ChainKeyAt (ab 0 + 948#64) .full recvCk ⊢ |==> ptsToUninit (ab 0 + 948#64) 36 := by
                  dsimp only [ChainKeyAt, ptsToU32]; iStart as [%_h [hk hi]]
                  have h36 : (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).length = 36 := by simp [keyToBytes32, leBytes32]
                  iCombine hk hi as hin
                  iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])])) with [hin] as hin
                  iMod (ptsTo_reclaim_len 36 h36) with [hin] as hu; iModIntro; iExact hu
                iMod (hrecl_948) with [hck948] as r948
                iDestruct (u_merge_ab (k := 544) rfl rfl) with [hu404_40 hu444] as hm1
                iDestruct (u_merge_ab (k := 580) rfl rfl) with [hm1 r948] as hm2
                iDestruct (u_merge_ab (k := 592) rfl rfl) with [hm2 hu984] as hu404_592
                dsimp only [VecProtoChainOwn]
                iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hrcP [hrcCap [hrcBuf [hrcLen hrcBack]]]]⟩
                rcases hrcP with ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
                iDestruct (ptsToU64_ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl) with [hrcBuf] as hrcBuf
                iDestruct (ptsToU64_ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl) with [hrcLen] as hrcLen
                let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
                have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
                let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
                let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
                iCombine hrcBuf hrcBack hckPb hmt hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_592 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hheap hk24 as hS71
                iDestruct (hide_hyp) with [hS71] as ⟨%S71, [%hS71 hS71]⟩
                dsimp only [ptsToU64]
                wp_steps; wp_branch hne_cap
                · iDestruct (hS71) with [hS71] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hrcBuf hrcBack] hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hheap] hk24]
                  have hlt_c : tr.ratchet.receiverChains.length < rcCap := by
                    rw [AtomSep.conditionHolds_NE_subPState] at hne_cap
                    have hne' : (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length ≠ rcCap := by
                      intro heq; rw [heq] at hne_cap; simp at hne_cap
                    rw [List.length_map] at hne' hle_rc; omega
                  have hcnz : rcCap ≠ 0 := by omega
                  simp only [hcnz, ↓reduceIte]
                  iDestruct hrcBack as [hsl [hun hblk]]
                  rw [zext64_trunc32]
                  iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr rcBuf
                    tr sm newPub newPriv rk2 sendCk recvCk prevCtr rcCap pa3 sa3 hrk2 hserNz hnb_nz (by omega)
                    hlt_c hcap63 h104 hbnz hbal hbbnd hrcs_lt5)
                  dsimp only [ptsToU32, ptsToU64]; iFrame
                  iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
                  iDestruct (hK53) with [hk24] as hk24
                  iSpecialize hk24 with pa3; iSpecialize hk24 with sa3
                  iApply hk24
                  iSplit; · exact ⟨by omega, by omega⟩
                  iFrame
                · iDestruct (hS71) with [hS71] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hrcBuf hrcBack] hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hheap] hk24]
                  have heq_c : oldChs.length = rcCap := by
                    simp only [AtomSep.conditionHolds_NE_subPState, bne, Bool.not_eq_false', beq_iff_eq] at hne_cap
                    have ht := congrArg BitVec.toNat hne_cap
                    have h1 : (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length).toNat =
                        tr.ratchet.receiverChains.length := by
                      rw [ofNat64_toNat (by rw [List.length_map]; omega), List.length_map]
                    have h2 : (BitVec.ofNat 64 rcCap).toNat = rcCap := ofNat64_toNat (by omega)
                    rw [h1, h2] at ht; omega
                  have hrcCap_le : rcCap ≤ 1000 := by omega
                  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 rcBuf))
                    (ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl).symm)) with [hrcBuf] as hrcBuf
                  by_cases hcz : rcCap = 0
                  · have hold_nil : oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
                    subst hcz
                    iCombine hrcLen hckPb hmt hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_592 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hk24 as hFrmG0
                    iDestruct (hide_hyp) with [hFrmG0] as ⟨%FG0, [%hFG0 hFrmG0]⟩
                    wp_steps
                    iDestruct (E.growChainFn (ab 0 + 28#64) rcBuf 0 [] pa3 sa3 (by omega)) with [#hctx] as #hgrFn
                    td_call 14, 1, 0, (rawVecGrowOneSpec 104 m.Heap m.Block (ab 0 + 28#64) rcBuf 0 [] pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
                    iSplitL [hrcCap hrcBuf hrcBack hheap]
                    · td_call_dsimp rawVecGrowOneSpec
                      iSplit; · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
                          by decide, by decide, by decide, by omega, by omega⟩
                      simp only [↓reduceIte]; dsimp only [ptsToU64]
                      rw [show ab 0 + 28#64 + 8#64 = ab 0 + BitVec.ofNat 64 (28 + 8) by bv_omega]
                      iFrame
                    · iClear hgrFn; td_call_dsimp rawVecGrowOneSpec
                      iIntros ⟨%newCap, %newBufG, %pa4, %sa4, [%hgp [hcapG [hbufG [hptsNil [hunG [hblkG hheap]]]]]]⟩
                      rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                      wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_72
                      iDestruct (hFG0) with [hFrmG0] as [[[[[[[[[[[[[[[[[[[[[[[[[[hrcLen hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hk24]
                      iDestruct (Entails.of_eq (congrArg (fun off => ptsToU64 (ab 0 + off) .full newBufG)
                        (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl))) with [hbufG] as hbufG
                      iDestruct (Entails.of_eq (by rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil] :
                        ptsTo newBufG .full [] = ProtoChainSliceOwn m.Block newBufG .full oldChs)) with [hptsNil] as hslG
                      iDestruct (Entails.of_eq (by
                        rw [show ([] : List (BitVec 8)).length = 104 * oldChs.length by simp [hold_nil],
                            show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega] :
                        ptsToUninit (newBufG + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (104 * newCap - ([] : List (BitVec 8)).length) = _)) with [hunG] as hunG
                      rw [zext64_trunc32]
                      iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr newBufG
                        tr sm newPub newPriv rk2 sendCk recvCk prevCtr newCap pa4 sa4 hrk2 hserNz hnb_nz (by omega)
                        (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' hrcs_lt5)
                      dsimp only [ptsToU32, ptsToU64]; iFrame
                      iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
                      iDestruct (hK53) with [hk24] as hk24
                      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
                      iApply hk24
                      iSplit; · exact ⟨by omega, by omega⟩
                      iFrame
                  · simp only [hcz, ↓reduceIte]
                    iDestruct hrcBack as [hsl [hun hblk]]
                    iDestruct (ireloc_protoChainSlice m.Block oldChs (by omega) rcBuf) with [hsl] as
                      ⟨%usedBs, %B_used, [%huP [husedBs hB_used]]⟩
                    rcases huP with ⟨husedLen, hpack_used⟩
                    iDestruct (Entails.of_eq (by
                      rw [← husedLen, show 104 * (rcCap - oldChs.length) = 104 * rcCap - usedBs.length by omega] :
                      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) = _)) with [hun] as hun
                    iCombine hrcLen hckPb hmt hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_592 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hB_used hk24 as hFrmG1
                    iDestruct (hide_hyp) with [hFrmG1] as ⟨%FG1, [%hFG1 hFrmG1]⟩
                    wp_steps
                    iDestruct (E.growChainFn (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 hrcCap_le) with [#hctx] as #hgrFn
                    td_call 14, 1, 0, (rawVecGrowOneSpec 104 m.Heap m.Block (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
                    iSplitL [hrcCap hrcBuf husedBs hun hblk hheap]
                    · td_call_dsimp rawVecGrowOneSpec
                      iSplit; · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
                          by decide, by omega, by omega, by omega, by omega⟩
                      simp only [hcz, ↓reduceIte]; dsimp only [ptsToU64]
                      rw [show ab 0 + 28#64 + 8#64 = ab 0 + BitVec.ofNat 64 (28 + 8) by bv_omega]
                      iFrame
                    · iClear hgrFn; td_call_dsimp rawVecGrowOneSpec
                      iIntros ⟨%newCap, %newBufG, %pa4, %sa4, [%hgp [hcapG [hbufG [husedG [hunG [hblkG hheap]]]]]]⟩
                      rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                      wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_72
                      iDestruct (hFG1) with [hFrmG1] as [[[[[[[[[[[[[[[[[[[[[[[[[[[hrcLen hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hB_used] hk24]
                      iDestruct (Entails.of_eq (congrArg (fun off => ptsToU64 (ab 0 + off) .full newBufG)
                        (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl))) with [hbufG] as hbufG
                      iCombine husedG hB_used as hslIn
                      iDestruct (hpack_used newBufG (by omega)) with [hslIn] as hslG
                      iDestruct (Entails.of_eq (by
                        rw [husedLen, show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega] :
                        ptsToUninit (newBufG + BitVec.ofNat 64 usedBs.length) (104 * newCap - usedBs.length) = _)) with [hunG] as hunG
                      rw [zext64_trunc32]
                      iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr newBufG
                        tr sm newPub newPriv rk2 sendCk recvCk prevCtr newCap pa4 sa4 hrk2 hserNz hnb_nz (by omega)
                        (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' hrcs_lt5)
                      dsimp only [ptsToU32, ptsToU64]; iFrame
                      iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
                      iDestruct (hK53) with [hk24] as hk24
                      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
                      iApply hk24
                      iSplit; · exact ⟨by omega, by omega⟩
                      iFrame
    · exfalso; revert hbit; decide


private theorem td_blk46_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage)
    (raw32 : List (BitVec 8)) (pa sa : Nat)
    (hrk1 : rk1.length = 32) (hraw32 : raw32.length = 32)
    (hrcs_lt5 : tr.ratchet.receiverChains.length < 5) (_hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hcc2_ok : ∃ p, pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨raw32, hraw32⟩⟩ = .ok p) :
    let newPriv : PrivateKey := ⟨clampScalar ⟨raw32, hraw32⟩⟩
    let cl := newPriv.bytes.toList
    let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToUninit (ab 0 + 372#64) 72 ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 964#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 968#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsToUninit (ab 0 + 996#64) 64 ∗
      ptsTo (ab 0 + 1060#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗
      ptsTo (ab 0 + 1156#64) .full rk1 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1220#64) 32 ∗
      ptsTo (ab 0 + 1252#64) .full cl ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      m.Heap pa sa ∗
      ((∀ₛ (err : SignalProtocolError) (pa1 sa1 : Nat),
          ⌜pops.createChainEval rk1 sm.senderRatchetKey newPriv = .error err ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa1 sa1 ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rk2 : List (BitVec 8)) (sendCk : ChainKey) (pa4 sa4 : Nat),
          ⌜pops.createChainEval rk1 sm.senderRatchetKey newPriv = .ok (rk2, sendCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full
              { tr with ratchet :=
                { tr.ratchet with
                  rootKey := bytesToKey32 rk2
                  senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                  receiverChains := appendedRcs.drop (appendedRcs.length - 5)
                  previousCounter := prevCtr } } ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa4 sa4) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 46
      [.i64 smPtr, .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 statePtr] tailPost := by
  intro newPriv cl newPub newRc appendedRcs prevCtr
  iStart as [#hctx [hsret [hmt [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu372 [hu444 [h948 [h964 [h968 [hu984 [hu996 [h1060 [hu1076 [h1156 [h1188 [h1204 [hu1220 [hcl [hu1284 [hsmPk [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K46, [%hK46 hk]⟩
  have hcl32 : cl.length = 32 := (clampScalar ⟨raw32, hraw32⟩).toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  have hrck32 : (keyToBytes32 recvCk.key).length = 32 := by simp [keyToBytes32]
  iDestruct (u_split_ab (p := ab 0) (off := 996) (k := 64) (m := 32) (n := 32) (off2 := 1028) rfl rfl) with [hu996] as [hu996_32 hu1028_32]
  iDestruct (u_split_ab (p := ab 0) (off := 1028) (k := 32) (m := 16) (n := 16) (off2 := 1044) rfl rfl) with [hu1028_32] as [hu1028a hu1044]
  iCombine hsret hmt hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu372 hu444 h948 h964 h968 hu984 h1060 hu1076 h1156 h1188 h1204 hu1220 hu1284 hsmPk hheap hk as hFrm46a
  iDestruct (hide_hyp) with [hFrm46a] as ⟨%F46a, [%hF46a hFrm46a]⟩
  wp_steps
  iDestruct (E.derivePubFn (ab 0 + 996#64) (ab 0 + 1252#64) .full cl) with [#hctx] as #hdpFn
  td_call_sret 5, 1, 0, (privateKeyDerivePubBytesSpec (ab 0 + 996#64) (ab 0 + 1252#64) .full cl pops.callStack)
  iSplitL [hu996_32 hcl]
  · td_call_dsimp privateKeyDerivePubBytesSpec
    iSplit; · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 996) (len := 32) (by omega),
        ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
    iFrame
  · iClear hdpFn; td_call_dsimp privateKeyDerivePubBytesSpec
    iIntros [hpub996 hcl]
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split2 (p := ab 0 + 1252#64) (bs := cl) (n := 16) (by omega) (by omega),
          ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl])) with [hcl] as [hcl0 hcl1]
    wp_steps
    iApply (td_loadPairQ .full (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm hcl_t hcl_d)
    iFrame [hcl0 hcl1]; iIntros [hcl0 hcl1]
    wp_steps
    iApply (td_storePairQ_split (ab 0 + 1028#64) (ab 0 + 1044#64) (by rfl) (ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl).symm)
    iFrame [hu1028a hu1044]; iIntros [hu1028a hu1044]
    wp_steps
    iDestruct (ptsTo_of_w128 hcl_t) with [hu1028a] as hu1028a
    iDestruct (ptsTo_of_w128 hcl_d) with [hu1044] as hu1044
    iCombine hu1028a hu1044 as h1028All
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by omega), List.take_append_drop])) with [h1028All] as h1028All
    iCombine hcl0 hcl1 as hclAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by omega), List.take_append_drop])) with [hclAll] as hclAll
    iDestruct (E.x25519DropFn (ab 0 + 1252#64) cl) with [#hctx] as #hxdrFn
    td_call 22, 1, 0, (x25519Drop32CallSpec pops.callStack (ab 0 + 1252#64) cl)
    iSplitL [hclAll]
    · td_call_dsimp x25519Drop32CallSpec
      iSplit; · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
      iExact hclAll
    · iClear hxdrFn; td_call_dsimp x25519Drop32CallSpec
      iIntros hu1252_32
      iDestruct (hF46a) with [hFrm46a] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372] hu444] h948] h964] h968] hu984] h1060] hu1076] h1156] h1188] h1204] hu1220] hu1284] hsmPk] hheap] hk]
      have h1028_priv : ptsTo (ab 0 + 1028#64) .full cl ⊢ PrivateKeyAt (ab 0 + 1028#64) .full newPriv := by
        dsimp only [PrivateKeyAt, newPriv]
        exact pure_sepConj_intro_left (ab0_off_bound hab (off := 1028) (len := 32) (by omega)) Entails.rfl
      iDestruct (h1028_priv) with [h1028All] as hpriv1028
      iCombine hsret hmt hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu444 h948 h964 h968 hu984 hpub996 h1060 hu1076 h1188 h1204 hu1220 hu1252_32 hu1284 hk as hFrmCc
      iDestruct (hide_hyp) with [hFrmCc] as ⟨%FCc, [%hFCc hFrmCc]⟩
      wp_steps
      iDestruct (E.createChainFn (ab 0 + 372#64) (ab 0 + 1156#64) (smPtr + 0x38#64) (ab 0 + 1028#64)
        .full dqSm .full rk1 sm.senderRatchetKey newPriv pa sa) with [#hctx] as #hccFn
      td_call_sret 12, 3, 0, (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval (ab 0 + 372#64)
        (ab 0 + 1156#64) (smPtr + 0x38#64) (ab 0 + 1028#64) .full dqSm .full rk1 sm.senderRatchetKey newPriv
        pa sa pops.callPhys pops.callSlots pops.callStack)
      iSplitL [hu372 h1156 hsmPk hpriv1028 hheap]
      · td_call_dsimp rootKeyCreateChainSpec
        iSplit
        · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1156) (by omega), hrk1,
            ab0_off_bound hab (off := 1156) (len := 32) (by omega),
            by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
            ab0_off_bound hab (off := 372) (len := 72) (by omega), by omega, by omega⟩
        · iFrame
      · iClear hccFn; td_call_dsimp rootKeyCreateChainSpec
        iIntros ⟨%pa1, %sa1, [%hp1 [hcc2 [h1156 [hsmPk [hpriv1028 hheap]]]]]⟩
        rcases hp1 with ⟨hpa1, hsa1⟩
        dsimp only [PrivateKeyAt]; iDestruct hpriv1028 as [%_h h1028]
        cases hcc2_eq : pops.createChainEval rk1 sm.senderRatchetKey newPriv with
        | error err =>
          rcases hcc2_ok with ⟨_, hok⟩; rw [hcc2_eq] at hok; cases hok
        | ok pair2 =>
          rcases pair2 with ⟨rk2, sendCk⟩
          dsimp only [CreateChainResultOwn, ptsToU32]
          iDestruct hcc2 as [%hcc2P [hcct [hrk2 hsendCk]]]
          rcases hcc2P with ⟨hcc2B, hrk2⟩
          wp_steps; wp_branch hne
          · iDestruct (hFCc) with [hFrmCc] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu444] h948] h964] h968] hu984] hpub996] h1060] hu1076] h1188] h1204] hu1220] hu1252_32] hu1284] hk]
            iDestruct (u_merge_ab (k := 64) rfl rfl) with [hu1220 hu1252_32] as hm1
            iDestruct (u_merge_ab (k := 160) rfl rfl) with [hm1 hu1284] as hu1220_160
            have hrepack_cc2 : ((ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (372 + 4)) .full rk2) ∗
                ChainKeyAt (ab 0 + BitVec.ofNat 64 (372 + 36)) .full sendCk) ⊢
                CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk2, sendCk)) := by
              dsimp only [CreateChainResultOwn, ptsToU32]
              rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl,
                  show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl,
                  show BitVec.ofNat 64 (372 + 36) = 408#64 from rfl]
              iStart as [[ht hrk] hck]; iSplit; · exact ⟨hcc2B, hrk2⟩
              iFrame
            iCombine hcct hrk2 hsendCk as hcc2In
            iDestruct (hrepack_cc2) with [hcc2In] as hcc2Out
            iMod (ptsTo_reclaim_len 32 hrk1) with [h1156] as r1156
            iDestruct (Entails.of_eq (show ptsTo (ab 0 + 996#64) .full (x25519Pubkey cl) =
              ptsTo (ab 0 + 996#64) .full newPub.bytes.toList from rfl)) with [hpub996] as hpub996
            iApply (td_blk53_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr dqSm tr oldSc sm
              newPub newPriv rk2 sendCk recvCk pa1 sa1 hrk2 hrcs_lt5 (by omega) (by omega))
            iFrame
            iIntros %pa4 %sa4 %hp4 [hu0 [htr [hu292 [h660 [h676 [hu692 [hsmPk hheap]]]]]]]
            iDestruct (Entails.trans hK46 sepAnd_snd) with [hk] as hk24
            iSpecialize hk24 with rk2; iSpecialize hk24 with sendCk
            iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
            iApply hk24
            iSplit; · exact ⟨hcc2_eq, by omega, by omega⟩
            iFrame
          · exfalso; revert hne; decide


private theorem td_blk45_to_24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (htape32 : 32 ≤ tape.length) (hrcs_lt5 : tr.ratchet.receiverChains.length < 5)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcc2_ok : ∀ h32 : (tape.take 32).length = 32,
      ∃ p, pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok p) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
      ptsToUninit (ab 0 + 444#64) 936 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rs' : RatchetState) (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa'⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
            m.Heap pa' sa') -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
      [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc1 [hu444 [hsmPk [hcoins [hheap hk]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K45, [%hK45 hk]⟩
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iDestruct hcc1 as [%hcc1P [hcct [hrk1 [%_hckB [hrckK hrckI]]]]]
  rcases hcc1P with ⟨_, hrk1⟩
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [hrk1] as hrk1
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl) with [hrckK] as hrckK
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes32 recvCk.index))
    (by rw [ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl, ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl]))) with [hrckI] as hrckI
  iDestruct (split_rk32_at (ab 0 + 376#64) rk1 hrk1) with [hrk1] as [hrk1a [hrk1b [hrk1c hrk1d]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 4) (c := 380) rfl) with [hrk1b] as hrk1b
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 12) (c := 388) rfl) with [hrk1c] as hrk1c
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 28) (c := 404) rfl) with [hrk1d] as hrk1d
  iCombine hrckK hrckI as hrckIn
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 408#64) .full rckb ∗ ptsTo p .full (leBytes32 recvCk.index))
    (ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl).symm)) with [hrckIn] as hrckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) recvCk) with [hrckIn] as [hrckT [hrckM hrckD]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl) with [hrckM] as hrckM
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 20) (c := 428) rfl) with [hrckD] as hrckD
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrckTl : (rckb.take 16).length = 16 := by simp [hrck32]
  have hrckDl : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  iDestruct (u_split_ab (p := ab 0) (off := 444) (k := 936) (m := 504) (n := 432) (off2 := 948) rfl rfl) with [hu444] as [hu444_504 hr948]
  iDestruct (u_split_ab (p := ab 0) (off := 948) (k := 432) (m := 16) (n := 416) (off2 := 964) rfl rfl) with [hr948] as [hu948 hr964]
  iDestruct (u_split_ab (p := ab 0) (off := 964) (k := 416) (m := 4) (n := 412) (off2 := 968) rfl rfl) with [hr964] as [hu964 hr968]
  iDestruct (u_split_ab (p := ab 0) (off := 968) (k := 412) (m := 16) (n := 396) (off2 := 984) rfl rfl) with [hr968] as [hu968 hr984]
  iDestruct (u_split_ab (p := ab 0) (off := 984) (k := 396) (m := 12) (n := 384) (off2 := 996) rfl rfl) with [hr984] as [hu984 hr996]
  iDestruct (u_split_ab (p := ab 0) (off := 996) (k := 384) (m := 16) (n := 368) (off2 := 1012) rfl rfl) with [hr996] as [hu996 hr1012]
  iDestruct (u_split_ab (p := ab 0) (off := 1012) (k := 368) (m := 48) (n := 320) (off2 := 1060) rfl rfl) with [hr1012] as [hu1012 hr1060]
  iDestruct (u_split_ab (p := ab 0) (off := 1060) (k := 320) (m := 16) (n := 304) (off2 := 1076) rfl rfl) with [hr1060] as [hu1060 hr1076]
  iDestruct (u_split_ab (p := ab 0) (off := 1076) (k := 304) (m := 80) (n := 224) (off2 := 1156) rfl rfl) with [hr1076] as [hu1076 hr1156]
  iDestruct (u_split_ab (p := ab 0) (off := 1156) (k := 224) (m := 4) (n := 220) (off2 := 1160) rfl rfl) with [hr1156] as [hu1156 hr1160]
  iDestruct (u_split_ab (p := ab 0) (off := 1160) (k := 220) (m := 8) (n := 212) (off2 := 1168) rfl rfl) with [hr1160] as [hu1160 hr1168]
  iDestruct (u_split_ab (p := ab 0) (off := 1168) (k := 212) (m := 16) (n := 196) (off2 := 1184) rfl rfl) with [hr1168] as [hu1168 hr1184]
  iDestruct (u_split_ab (p := ab 0) (off := 1184) (k := 196) (m := 4) (n := 192) (off2 := 1188) rfl rfl) with [hr1184] as [hu1184 hr1188]
  iDestruct (u_split_ab (p := ab 0) (off := 1188) (k := 192) (m := 16) (n := 176) (off2 := 1204) rfl rfl) with [hr1188] as [hu1188 hr1204]
  iDestruct (u_split_ab (p := ab 0) (off := 1204) (k := 176) (m := 16) (n := 160) (off2 := 1220) rfl rfl) with [hr1204] as [hu1204 hr1220]
  iDestruct (u_split_ab (p := ab 0) (off := 1220) (k := 160) (m := 32) (n := 128) (off2 := 1252) rfl rfl) with [hr1220] as [hu1220 hr1252]
  iDestruct (u_split_ab (p := ab 0) (off := 1252) (k := 128) (m := 16) (n := 112) (off2 := 1268) rfl rfl) with [hr1252] as [hu1252a hr1268]
  iDestruct (u_split_ab (p := ab 0) (off := 1268) (k := 112) (m := 16) (n := 96) (off2 := 1284) rfl rfl) with [hr1268] as [hu1268 hu1284]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsToUninit (ab 0 + off) 4)
    (by decide : 1184#64 = BitVec.ofNat 64 (1380 + 18446744073709551420)))) with [hu1184] as hu1184
  iDestruct (Entails.of_eq (congrArg (fun off => ptsToUninit (ab 0 + off) 4)
    (by decide : 1156#64 = BitVec.ofNat 64 (1380 + 18446744073709551392)))) with [hu1156] as hu1156
  iCombine hsret hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hcct hu444_504 hu984 hu1012 hu1076 hu1220 hu1268 hu1284 hsmPk hcoins hheap hk as hS45
  iDestruct (hide_hyp) with [hS45] as ⟨%S45, [%hS45 hS45]⟩
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1188#64) (ab 0 + 1204#64) (by rfl) (ab_add (ab 0) (a := 1188) (b := 16) (c := 1204) rfl).symm)
  iFrame [hu1188 hu1204]; iIntros [hu1188 hu1204]
  wp_steps
  iDestruct (hS45) with [hS45] as [[[[[[[[[[[[[[[[[[[[[[[[[[hsret hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hcct] hu444_504] hu984] hu1012] hu1076] hu1220] hu1268] hu1284] hsmPk] hcoins] hheap] hk]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _)
    (by decide : BitVec.ofNat 64 (1380 + 18446744073709551420) = 1184#64))) with [hu1184] as hu1184
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _)
    (by decide : BitVec.ofNat 64 (1380 + 18446744073709551392) = 1156#64))) with [hu1156] as hu1156
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 212) = 1160#64 from rfl))) with [hu1160] as hu1160
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 220) = 1168#64 from rfl))) with [hu1168] as hu1168
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 272) = 948#64 from rfl))) with [hu948] as hu948
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 20) = 968#64 from rfl))) with [hu968] as hu968
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 48) = 996#64 from rfl))) with [hu996] as hu996
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 112) = 1060#64 from rfl))) with [hu1060] as hu1060
  iMod (u_reclaim4 _ _) with [hcct] as r372
  iMod (u_reclaim4 _ _) with [hrk1a] as r376
  iMod (u_reclaim8 _ _) with [hrk1b] as r380
  iMod (ptsTo_reclaim_len 16 hrk1cl) with [hrk1c] as r388
  iDestruct (u_merge_ab (k := 8) rfl rfl) with [r372 r376] as ha1
  iDestruct (u_merge_ab (k := 16) rfl rfl) with [ha1 r380] as hu372_16
  iDestruct (ptsTo_of_w128 hrk1cl) with [hu1168] as hu1168
  iDestruct (ptsTo_of_w128 hrckDl) with [hu968] as hu968
  iDestruct (ptsTo_of_w128 hrckDl) with [hu1060] as hu1060
  iDestruct (ptsTo_of_w128 hrckDl) with [hu1188] as hu1188
  iDestruct (ptsTo_of_w128 hrckTl) with [hu948] as hu948
  iDestruct (ptsTo_of_w128 hrckTl) with [hu1204] as hu1204
  iCombine hu1156 hu1160 hu1168 hu1184 as h1156In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 1156) (b := 4) (c := 1160) rfl, ← ab_add (ab 0) (a := 1156) (b := 12) (c := 1168) rfl,
        ← ab_add (ab 0) (a := 1156) (b := 28) (c := 1184) rfl])) with [h1156In] as h1156In
  iDestruct (join_rk32_at (ab 0 + 1156#64) rk1 hrk1) with [h1156In] as hrk1At1156
  iMod (u_reclaim4 _ _) with [hrk1d] as r404
  iMod (ptsTo_reclaim_len 16 hrckTl) with [hrckT] as r408
  iMod (u_reclaim4 _ _) with [hrckM] as r424
  iMod (ptsTo_reclaim_len 16 hrckDl) with [hrckD] as r428
  iDestruct (u_merge_ab (k := 20) rfl rfl) with [r404 r408] as hb1
  iDestruct (u_merge_ab (k := 24) rfl rfl) with [hb1 r424] as hb2
  iDestruct (u_merge_ab (k := 40) rfl rfl) with [hb2 r428] as hu404_40
  iMod (u_reclaim16 _ _) with [hu996] as r996
  iDestruct (u_merge_ab (k := 64) rfl rfl) with [r996 hu1012] as hu996_64
  iMod (u_reclaim16 _ _) with [hu1252a] as r1252
  iCombine hsret hu0 hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_40 hu444_504 hu948 hu964 hu968 hu984 hu996_64 hu1060 hu1076 hrk1At1156 hu1188 hu1204 hu1220 hu1284 hsmPk hheap hk as hS45b
  iDestruct (hide_hyp) with [hS45b] as ⟨%S45b, [%hS45b hS45b]⟩
  iApply (td_storePairQ_split (ab 0 + 372#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl).symm)
  iFrame [hu372_16 r388]; iIntros [hu372_16 r388]
  iMod (u_reclaim16 _ _) with [hu372_16] as ru372
  iMod (u_reclaim16 _ _) with [r388] as ru388
  iDestruct (u_merge_ab (k := 32) rfl rfl) with [ru372 ru388] as hu372_32
  wp_steps
  iDestruct (E.coinsFillFn dqTape (ab 0 + 372#64) nextPtr 32 tape) with [#hctx] as #hcfFn
  td_call 26, 2, 1, (coinsFillUninitSpec pl dqTape (ab 0 + 372#64) nextPtr 32 tape)
  iSplitL [hu372_32 hcoins]
  · td_call_dsimp coinsFillUninitSpec
    iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega)⟩
    iFrame
  · iClear hcfFn; td_call_dsimp coinsFillUninitSpec
    iIntros %_cf [hraw [htapeCons hcoinsNext]]
    rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
    have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
    iDestruct (Entails.of_eq (congrArg (ptsTo (ab 0 + 372#64) .full) hdraw)) with [hraw] as hraw
    iDestruct (Entails.of_eq (by
      rw [hmin] : CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) =
        CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))) with [hcoinsNext] as hcoinsNext
    iClear htapeCons
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32,
          ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl,
          ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl])) with [hraw] as [hb0 [hb1_30 hb31]]
    wp_steps
    iDestruct (Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 372#64) .full [b]) (and32_0xf8_clamp ((tape.take 32).getD 0 0#8)))) with [hb0] as hb0
    iDestruct (Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 403#64) .full [b]) (bfm32_0_5_clamp ((tape.take 32).getD 31 0#8)))) with [hb31] as hb31
    iCombine hb0 hb1_30 hb31 as hclIn
    iDestruct (Entails.of_eq (by
      rw [← ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl,
          ← ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl,
          clampScalar_merge_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32])) with [hclIn] as hcl372
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := cl) (n := 16) (by omega) (by omega),
          ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl])) with [hcl372] as [hcl372a hcl388]
    iApply (td_loadPairQ .full (ab 0 + 372#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl).symm hcl_t hcl_d)
    iFrame [hcl372a hcl388]; iIntros [hcl372a hcl388]
    wp_steps
    iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
    iFrame [r1252 hu1268]; iIntros [h1252a h1268]
    wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_45
    iDestruct (ptsTo_of_w128 hcl_t) with [h1252a] as h1252a
    iDestruct (ptsTo_of_w128 hcl_d) with [h1268] as h1268
    iCombine h1252a h1268 as hcl1252
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by omega), List.take_append_drop])) with [hcl1252] as hcl1252
    iMod (ptsTo_reclaim_len 16 hcl_t) with [hcl372a] as r372a
    iMod (ptsTo_reclaim_len 16 hcl_d) with [hcl388] as r388a
    iDestruct (u_merge_ab (k := 32) rfl rfl) with [r372a r388a] as hu372_32
    iDestruct (hS45b) with [hS45b] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_40] hu444_504] hu948] hu964] hu968] hu984] hu996_64] hu1060] hu1076] hrk1At1156] hu1188] hu1204] hu1220] hu1284] hsmPk] hheap] hk]
    iDestruct (u_merge_ab (k := 72) rfl rfl) with [hu372_32 hu404_40] as hu372_72
    iDestruct (ptsTo_of_w128 hrckTl) with [hu948] as hu948
    iDestruct (ptsTo_of_w128 hrckDl) with [hu968] as hu968
    iApply (td_blk46_ok E ab retPost tailPost hab (msgType32.truncate 32) smPtr sretPtr statePtr receiverPtr senderPtr
      dqSm tr oldSc rk1 recvCk sm (tape.take 32) pa sa hrk1 hraw32 hrcs_lt5 hsret48 hpa hsa (hcc2_ok hraw32))
    dsimp only [ptsToU32, rckb, cl]; iFrame
    iSplit
    · iIntros %err %pa1 %sa1 %herr [hpoll [hsmPk [hheap hall]]]
      iDestruct (Entails.trans hK45 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa1; iSpecialize hret_err with sa1
      iApply hret_err
      iSplit
      · refine ⟨?_, herr.2.1, herr.2.2⟩
        unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
        rw [dite_eq_left hraw32]; simp [herr.1]
      · iFrame
    · iIntros %rk2 %sendCk %pa4 %sa4 %hok
        [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk hheap]]]]]]]]]]]]
      iDestruct (Entails.trans hK45 sepAnd_snd) with [hk] as hk24
      let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
      let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
      let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
      let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
      let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
      iSpecialize hk24 with { tr.ratchet with
        rootKey := bytesToKey32 rk2
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
        previousCounter := prevCtr }
      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
      iApply hk24
      iSplit
      · refine ⟨?_, hok.2.1, hok.2.2⟩
        unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
        rw [dite_eq_left hraw32]
        have hdrop : tr.ratchet.receiverChains.length + 1 - 5 = tr.ratchet.receiverChains.length - 4 := by omega
        simp [hok.1, newPub, newPriv, prevCtr, appendedRcs, newRc, hdrop, hevict]
      · dsimp only [ptsToU32]; iFrame


/-! ## Stages 3 & 4: `consume_message_key`, `spqr::recv` (`ok`), `verifyMac = false` -/

private theorem td_blk56_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hpa5 : mallocPhysCost 23 ≤ pa5) (hsa5 : mallocSlotsCost 23 ≤ sa5) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsTo (ab 0 + 12#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 1008 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Heap pa5 sa5 ∗
      ((MacFailSpeOwn m.Block sretPtr ∗
        m.Heap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ∗
        ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 56
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr] tailPost := by
  iStart as [#hctx [hsret [hmt [r4 [h12 [r20 [hrs2 [hpqr [hlik [hrik [hu292_80 [hu372_1008 [hspBack [hheap hret]]]]]]]]]]]]]]
  have hsym42 : (tdCfg pl m pops).symAddr 42 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId := BitVec.add_zero _
  iCombine hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 hu372_1008 hspBack hret as hFrm56
  iDestruct (hide_hyp) with [hFrm56] as ⟨%F56, [%hF56 hFrm56]⟩
  wp_steps
  iDestruct (E.noAllocShimFn) with [#hctx] as #hshim
  td_call 2, 0, 0, rustNoAllocShimSpec
  iSplitL []; · td_call_dsimp rustNoAllocShimSpec; iPureIntro
  iClear hshim; td_call_dsimp rustNoAllocShimSpec; iIntros _
  wp_steps
  iDestruct (E.allocFn 23 1 pa5 sa5) with [#hctx] as #hal56
  td_call 0, 2, 1, (tdAllocSpec m.Heap m.Block 23 1 pa5 sa5 m.mallocStackNeed)
  iSplitL [hheap]
  · td_call_dsimp tdAllocSpec
    iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa5, hsa5⟩
    iExact hheap
  · iClear hal56; td_call_dsimp tdAllocSpec
    iIntros %buf23 [%hbufP [hbufUn [hbufBlk hheap]]]
    rcases hbufP with ⟨hbuf_nz, _, hbuf_bnd⟩
    wp_steps; wp_branch hbufz
    · exfalso; rw [beq_iff_eq] at hbufz; exact hbuf_nz hbufz
    · iDestruct (hF56) with [hFrm56] as [[[[[[[[[[[[hsret hmt] r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292_80] hu372_1008] hspBack] hret]
      let bs23 := lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes
      have hbs23 : bs23.length = 23 := by decide
      have h23_16 : (bs23.take 16).length = 16 := by simp [hbs23]
      have h23_8 : (bs23.drop 15).length = 8 := by simp [hbs23]
      iDestruct (E.rodata5) with [#hctx] as #hrod5
      have hrod_lo : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
          ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded (bs23.take 16) := by
        rw [ptsTo_split2 (bs := bs23) (n := 16) (by omega) (by omega)]; iStart as [h _]; iExact h
      have hrod_hi : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
          ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId + 15#64) .discarded (bs23.drop 15) := by
        rw [ptsTo_split2 (bs := bs23) (n := 15) (by omega) (by omega)]; iStart as [_ h]; iExact h
      iDestruct (hrod_lo) with [#hrod5] as #hrodLo
      iDestruct (hrod_hi) with [#hrod5] as #hrodHi
      iDestruct (u_split_l (ab 0), 292, [40, 8, 8, 8, 1, 15]) with [hu292_80] as [hu292a [hu332 [hu340 [hu348 [hu356 hu357]]]]]
      iDestruct (u_split_ab0 (p := buf23) (k := 23) (m := 16) (n := 7) rfl) with [hbufUn] as [hbuf16 hbuf7]
      iCombine hsret r4 h12 r20 hrs2 hpqr hlik hrik hu292a hu357 hu372_1008 hspBack hbufBlk hheap hret as hS57
      iDestruct (hide_hyp) with [hS57] as ⟨%S57, [%hS57 hS57]⟩
      wp_steps; rw [hsym42]; wp_steps
      iApply (td_storePair64_split (ab 0 + 332#64) (ab 0 + 340#64) (by rfl) (ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl).symm)
      iFrame [hu332 hu340]; iIntros [h332a h340a]
      wp_steps
      iDestruct (ptsTo_of_w128 h23_16) with [hbuf16] as hbuf16
      iDestruct (Entails.of_eq (ptsTo_split2 (p := buf23) (bs := bs23.take 16) (n := 15) (by omega) (by omega))) with [hbuf16] as [hbuf15 hbufB15]
      iMod (ptsTo_reclaim_len 1 (by simp [hbs23] : ((bs23.take 16).drop 15).length = 1)) with [hbufB15] as hbuf1u
      iCombine hbuf1u hbuf7 as hbuf8u
      iDestruct (u_merge_l buf23, 15, [1, 7]) with [hbuf8u] as hbuf8u
      dsimp only [ptsToU32]
      wp_steps
      iDestruct (hS57) with [hS57] as [[[[[[[[[[[[[[hsret r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292a] hu357] hu372_1008] hspBack] hbufBlk] hheap] hret]
      iCombine hbuf15 hbuf8u as hbufFull
      iDestruct (Entails.of_eq (by
        rw [leBytes64_word64_exact h23_8, List.take_take, Nat.min_eq_left (by decide),
            ptsTo_join_step (by simp [hbs23]) (by simp [hbs23]), List.take_append_drop] :
        (ptsTo buf23 .full ((bs23.take 16).take 15) ∗ ptsTo (buf23 + 15#64) .full (leBytes64 (word64OfBytesLE (bs23.drop 15) 0))) =
        ptsTo buf23 .full bs23)) with [hbufFull] as hbufFull
      have hv23 : ((((ptsTo (ab 0 + 332#64) .full (leBytes64 (BitVec.zeroExtend 64 23#32)) ∗
          ptsTo (ab 0 + 340#64) .full (leBytes64 buf23)) ∗
          ptsTo (ab 0 + 348#64) .full (leBytes64 (BitVec.zeroExtend 64 23#32))) ∗
          ptsTo buf23 .full bs23) ∗ m.Block buf23 23) ⊢ RustVecU8Own m.Block (ab 0 + 332#64) .full bs23 := by
        iStart as [[[[h0 h1] h2] hbs] hblk]
        dsimp only [RustVecU8Own, ptsToU64]
        iExists 23, buf23
        iSplit; · exact ⟨ab0_off_bound hab (off := 332) (len := 24) (by omega), by omega, by decide, hbuf_nz, hbuf_bnd⟩
        simp only [hbs23, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte,
          ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl, ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl,
          show BitVec.zeroExtend 64 23#32 = 23#64 from rfl]
        iFrame
      iCombine h332a h340a hu348 hbufFull hbufBlk as hv23In
      iDestruct (hv23) with [hv23In] as hv23Out
      iMaterialize hu357 as ⟨%pad15, %hpad15, hpad15p⟩
      iCombine hu356 hpad15p as h356_16
      iDestruct (Entails.of_eq (ptsTo_join_step (by simp) (by simp [hpad15]) :
        _ = ptsTo (ab 0 + 356#64) .full (msgType32.truncate 8 :: pad15))) with [h356_16] as h356_16
      iCombine hv23Out h356_16 as hspeIn
      have hspe24 := spe_macFail_wand m.Block (ab 0 + 332#64) sretPtr bs23 (msgType32.truncate 8 :: pad15)
        hsret48 (by simp [hpad15])
      rw [ab_add (ab 0) (a := 332) (b := 24) (c := 356) rfl] at hspe24
      iDestruct (hspe24) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand24]]⟩
      iMod (u_reclaim4 _ _) with [hmt] as r0
      iCombine r0 r4 as hu0_12
      iDestruct (u_merge_l0 (ab 0), 4, [8]) with [hu0_12] as hu0_12
      have htag24 : (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + 24#64 := by decide
      wp_branch hspz
      · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hc0, ↓reduceIte] at hf ⊢
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame
      · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hcnz, ↓reduceIte] at hf ⊢
        iDestruct hspBack as [hspBs [hspUn hspBlk]]
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame


private theorem td_blk38_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (_hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac) (_hfmt : pops.allowAllocFormat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61) (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hmac_false : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 784 ∗
      ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
      ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToU64 (ab 0 + 1252#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (ab 0 + 1260#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 1268#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      OptVecU8Own m.Block (ab 0 + 1276#64) .full spqrOut.key ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
        m.Block spqrPtr spqrCap) ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
        m.Block mkgPtr mkgCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      AesHwStorageInv pl ∗ m.Heap pa3 sa3 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (_pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (⌜False⌝ ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 38
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 mkgPtr,
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro mks serAddrs
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [h1252 [h1260 [h1268 [hpqOpt [hu1300 [hspBack [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [haesHw [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K38, [%hK38 hk]⟩
  have hsm_pack : SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢ SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    refine Entails.trans ?_ (sepExists_intro _ smPad)
    exact pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ Entails.rfl
  iDestruct (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1276#64) (ab 0 + 836#64)
    (ab0_off_bound hab (off := 836) (len := 24) (by omega))) with [hpqOpt] as ⟨%pq24, [%hpq24 [hpq24p hpqWand]]⟩
  have hpq16l : (pq24.take 16).length = 16 := by simp [hpq24]
  have hpq8l : (pq24.drop 16).length = 8 := by simp [hpq24]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1276#64) (bs := pq24) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1276) (b := 16) (c := 1292) rfl, ← leBytes64_word64_exact hpq8l])) with [hpq24p] as [hpqLo hpqHi]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)))
    (by decide : 1292#64 = BitVec.ofNat 64 (1380 + 18446744073709551528)))) with [hpqHi] as hpqHi
  iDestruct (u_split_l (ab 0), 292, [80, 4, 4, 8, 8, 16, 16, 16, 16, 376, 16, 8, 216]) with [hu292] as
    [hu292_80 [hu372 [hu376 [h380a [h388a [hu396 [hu412 [hu428 [hu444 [hu460 [hu836 [hu852 hu860]]]]]]]]]]]]
  iCombine hsret hmt hrecv hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860 hu1140 h1252 hu1300 hspBack hmkgBack hstate hsAddr hrAddr hsmUnp haesHw hheap hpqWand hk as hS38
  iDestruct (hide_hyp) with [hS38] as ⟨%S38, [%hS38 hS38]⟩
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm hq0 hq1)
  iFrame [hq0p hq1p]; iIntros [hq0p hq1p]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 1260#64) (ab 0 + 1268#64)
    (bs1 := leBytes64 spqrPtr) (bs2 := leBytes64 (BitVec.ofNat 64 spqrOut.state.length))
    (congrArg (ab 0 + ·) (by decide : 1260#64 = BitVec.ofNat 64 (1380 + 18446744073709551496)))
    (ab_add (ab 0) (a := 1260) (b := 8) (c := 1268) rfl).symm (by simp [leBytes64]) (by simp [leBytes64]))
  iFrame [h1260 h1268]; iIntros [h1260 h1268]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm hq2 hq3)
  iFrame [hq2p hq3p]; iIntros [hq2p hq3p]
  wp_steps
  iApply (td_storePair64_split (ab 0 + 380#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm)
  iFrame [h380a h388a]; iIntros [h380a h388a]
  wp_steps
  iDestruct (hS38) with [hS38] as [[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hsender] hrs2] hpqr] hlik] hrik] hu292_80] hu460] hu860] hu1140] h1252] hu1300] hspBack] hmkgBack] hstate] hsAddr] hrAddr] hsmUnp] haesHw] hheap] hpqWand] hk]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 160) = 836#64 from rfl))) with [hu836] as h836
  iDestruct (ptsTo_of_w128 hpq16l) with [h836] as h836
  iCombine h836 hu852 as hpqDst
  iDestruct (Entails.of_eq (by
    rw [leBytes64_word64_exact hpq8l, ptsTo_join_step (by rw [hpq16l]; bv_omega) (by omega), List.take_append_drop])) with [hpqDst] as hpqDst
  iApplyWand hpqWand hpqDst as hpqAt836
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 24) = 396#64 from rfl))) with [hu396] as h396
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 40) = 412#64 from rfl))) with [hu412] as h412
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 56) = 428#64 from rfl))) with [hu428] as h428
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 72) = 444#64 from rfl))) with [hu444] as h444
  iDestruct (ptsTo_of_w128 hq0) with [h396] as h396
  iDestruct (ptsTo_of_w128 hq1) with [h412] as h412
  iDestruct (ptsTo_of_w128 hq2) with [h428] as h428
  iDestruct (ptsTo_of_w128 hq3) with [h444] as h444
  have hmkgPack :
      ((((((((ptsTo (ab 0 + 372#64) .full (leBytes32 1#32) ∗
          ptsTo (ab 0 + 376#64) .full (leBytes32 (word32OfBytesLE pad4 0))) ∗
          ptsTo (ab 0 + 380#64) .full (leBytes64 (BitVec.ofNat 64 mkgCap))) ∗
          ptsTo (ab 0 + 388#64) .full (leBytes64 mkgPtr)) ∗
          ptsTo (ab 0 + 396#64) .full q0) ∗ ptsTo (ab 0 + 412#64) .full q1) ∗
          ptsTo (ab 0 + 428#64) .full q2) ∗ ptsTo (ab 0 + 444#64) .full q3) ∗
          (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
            ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap)) ⊢
      MessageKeyGenValOwn m.Block (ab 0 + 372#64) .full (.seed mkg) := by
    iStart as [[[[[[[[h372 h376] h380] h388] h396] h412] h428] h444] hback]
    iCombine h428 h444 as h428444; iCombine h412 h428444 as h412444; iCombine h396 h412444 as h396444
    iDestruct (Entails.of_eq hsp_mkg64.symm) with [h396444] as [h396L [h404C h408T]]
    iDestruct (Entails.of_eq hp4_eq.symm) with [h376] as h376
    dsimp only [MessageKeyGenValOwn, ptsToU32, ptsToU64]
    iExists pad4, tail52
    iSplit; · exact ⟨ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 88) (by omega), hp4, ht52⟩
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 mkgPtr)) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm)) with [h388] as h388
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 mkg.seed.length))) (ab_add (ab 0) (a := 380) (b := 16) (c := 396) rfl).symm)) with [h396L] as h396L
    iCombine h380 h388 h396L hback as hvIn
    iDestruct (pack_rustVecU8_at m.Block (ab 0 + 380#64) mkgPtr mkgCap mkg.seed
      (ab0_off_bound hab (off := 380) (len := 24) (by omega)) hmkg_le hmkg_63 hmkg_nz hmkg_bnd) with [hvIn] as hvOut
    rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl,
        ab_add (ab 0) (a := 372) (b := 32) (c := 404) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl]
    iFrame
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 372#64) .full (leBytes32 w)) (show (BitVec.zeroExtend 64 1#32).truncate 32 = 1#32 by decide))) with [hu372] as hu372
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 376#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE pad4 0)))) with [hu376] as hu376
  iCombine hu372 hu376 h380a h388a h396 h412 h428 h444 hmkgBack as hmkgIn
  iDestruct (hmkgPack) with [hmkgIn] as hmkgVal
  iMod (ptsTo_reclaim_len 16 hq0) with [hq0p] as r1076
  iMod (ptsTo_reclaim_len 16 hq1) with [hq1p] as r1092
  iMod (ptsTo_reclaim_len 16 hq2) with [hq2p] as r1108
  iMod (ptsTo_reclaim_len 16 hq3) with [hq3p] as r1124
  iCombine hu860 r1076 r1092 r1108 r1124 hu1140 as hu860_392
  iDestruct (u_merge_l (ab 0), 860, [216, 16, 16, 16, 16, 112]) with [hu860_392] as hu860_392
  iMod (u_reclaim8 _ _) with [h1252] as r1252
  iMod (u_reclaim8 _ _) with [h1260] as r1260
  iMod (u_reclaim8 _ _) with [h1268] as r1268
  iMod (ptsTo_reclaim_len 16 hpq16l) with [hpqLo] as r1276
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _)
    (by decide : BitVec.ofNat 64 (1380 + 18446744073709551528) = 1292#64))) with [hpqHi] as hpqHi
  iMod (u_reclaim8 _ _) with [hpqHi] as r1292
  iCombine r1252 r1260 r1268 r1276 r1292 hu1300 as hu1252_128
  iDestruct (u_merge_l (ab 0), 1252, [8, 8, 8, 16, 8, 80]) with [hu1252_128] as hu1252_128
  iDestruct (u_split_l (ab 0), 1252, [84, 44]) with [hu1252_128] as [hu1252_84 hu1336_44]
  iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860_392 hu1336_44 hspBack hstate hsAddr hrAddr hsmUnp haesHw hk as hFrm18
  iDestruct (hide_hyp) with [hFrm18] as ⟨%F18, [%hF18 hFrm18]⟩
  iDestruct (E.mkgGenFn (ab 0 + 372#64) (ab 0 + 836#64) (ab 0 + 1252#64) (.seed mkg) spqrOut.key salt pa3 sa3 hvm) with [#hctx] as #hmkgFn
  td_call_sret 18, 2, 0, (mkgGenerateKeysSpec F m.Heap m.Block (ab 0 + 372#64) (ab 0 + 836#64)
    (ab 0 + 1252#64) (.seed mkg) spqrOut.key salt pa3 sa3 pops.callStack)
  iSplitL [hu1252_84 hmkgVal hpqAt836 hheap]
  · td_call_dsimp mkgGenerateKeysSpec
    iSplit
    · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 88) (by omega),
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 836) (len := 24) (by omega),
        ab0_off_bound hab (off := 1252) (len := 84) (by omega),
        hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩
    · iFrame
  · iClear hmkgFn; td_call_dsimp mkgGenerateKeysSpec
    iIntros ⟨%pa4, %sa4, [%hp4 [hmksAt [hu372_88 [hu836_24 hheap]]]]⟩
    rcases hp4 with ⟨hpa4, hsa4⟩
    iDestruct (hF18) with [hFrm18] as [[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_80] hu460] hu860_392] hu1336_44] hspBack] hstate] hsAddr] hrAddr] hsmUnp] haesHw] hk]
    dsimp only [MessageKeysAt]
    iDestruct hmksAt as [%_hmkB [hckey [hmack [hiv hmctr]]]]
    iDestruct (ptsTo_ab_add (ab 0) (a := 1252) (b := 32) (c := 1284) rfl) with [hmack] as hmack
    iDestruct (ptsTo_ab_add (ab 0) (a := 1252) (b := 64) (c := 1316) rfl) with [hiv] as hiv
    iDestruct (ptsToU32_ab_add (ab 0) (a := 1252) (b := 80) (c := 1332) rfl) with [hmctr] as hmctr
    iDestruct (u_split_l (ab 0), 372, [48, 40]) with [hu372_88] as [hu372_48 hu420_40]
    iCombine hsret hmt h12 hrs2 hpqr hlik hrik hu292_80 hu372_48 hu420_40 hu460 hu836_24 hu860_392 hckey hmack hiv hmctr hu1336_44 hspBack hstate hsAddr hrAddr hsmUnp haesHw hheap hk as hS38b
    iDestruct (hide_hyp) with [hS38b] as ⟨%S38b, [%hS38b hS38b]⟩
    dsimp only [ptsToU64]
    wp_steps
    iDestruct (hS38b) with [hS38b] as [[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] h12] hrs2] hpqr] hlik] hrik] hu292_80] hu372_48] hu420_40] hu460] hu836_24] hu860_392] hckey] hmack] hiv] hmctr] hu1336_44] hspBack] hstate] hsAddr] hrAddr] hsmUnp] haesHw] hheap] hk]
    iDestruct (hsm_pack) with [hsmUnp] as hsmOwn
    have hser_some : serAddrs ≠ none := by
      have hs := serializeProtocolAddresses_isSome senderDev32 recipientDev32 hsnd_sid hrcp_sid
      intro hn; simp [serAddrs, hn] at hs
    iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hu292_80 hu420_40 hu460 hu836_24 hu860_392 hckey hiv hmctr hu1336_44 hspBack hstate haesHw hk as hFrm17
    iDestruct (hide_hyp) with [hFrm17] as ⟨%F17, [%hF17 hFrm17]⟩
    iDestruct (E.verifyMacFn (ab 0 + 372#64) smPtr senderPtr receiverPtr (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1284#64)
      dqSm .full .full .full sm smAddrs
      (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 hvm
      (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩)) with [#hctx] as #hvmFn
    td_call_sret 17, 7, 0, (signalMessageVerifyMacSpec F m.Heap m.Block (ab 0 + 372#64) smPtr senderPtr receiverPtr
      (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1284#64) dqSm .full .full .full sm smAddrs
      (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 pops.callPhys pops.callSlots pops.callStack
      pops.verifyMacEval)
    iSplitL [hu372_48 hsmOwn hsAddr hrAddr hrik hlik hmack hheap]
    · td_call_dsimp signalMessageVerifyMacSpec
      iSplit
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 48) (by omega),
          ab0_off_bound hab (off := 1284) (len := 32) (by omega),
          hsm_ser_lo, hsm_ser_hi, hsm_addrs,
          ⟨fun h0 => absurd h0 hsender_nz, fun hn => absurd hn hser_some⟩,
          by omega, by omega⟩
      · iFrame
    · iClear hvmFn; td_call_dsimp signalMessageVerifyMacSpec
      iIntros ⟨%pa5, %sa5, [%hp5 [hvmRes [hsmOwn [[hsAddr hrAddr] [hrik [hlik [hmack hheap]]]]]]]⟩
      rcases hp5 with ⟨hpa5, hsa5⟩
      iDestruct (hF17) with [hFrm17] as [[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hu292_80] hu420_40] hu460] hu836_24] hu860_392] hckey] hiv] hmctr] hu1336_44] hspBack] hstate] haesHw] hk]
      iMod (u_reclaim8 _ _) with [hrecv] as r4
      iMod (u_reclaim8 _ _) with [hsender] as r20
      iMod (ptsTo_reclaim_len 32 (by simp [keyToBytes32] : (keyToBytes32 mks.macKey).length = 32)) with [hmack] as r1284
      iMod (ptsToU32_to_uninit (ab 0 + 1332#64) mks.counter) with [hmctr] as r1332
      iCombine r1332 hu1336_44 as hu1332_48
      iDestruct (u_merge_l (ab 0), 1332, [4, 44]) with [hu1332_48] as hu1332_48
      cases hmac : pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
        iDestruct hvmRes as ⟨%macPad, [%hmacP [h372w [h380b h381p]]]⟩
        rcases hmacP with ⟨_, _, hmacPad⟩
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl) with [h380b] as h380b
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 9) (c := 381) rfl) with [h381p] as h381p
        iCombine hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 h381p hu420_40 hu460 hu836_24 hu860_392 hckey r1284 hiv hu1332_48 hspBack hstate hsAddr hrAddr hsmOwn haesHw hheap hk as hS38f
        iDestruct (hide_hyp) with [hS38f] as ⟨%S38f, [%hS38f hS38f]⟩
        dsimp only [ptsToU64, ptsToU8]
        wp_steps; wp_branch hne_mac
        · exfalso
          simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word] at hne_mac
          exact absurd hne_mac (by decide)
        · wp_steps; wp_branch hbit0
          · iDestruct (hS38f) with [hS38f] as [[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292_80] h381p] hu420_40] hu460] hu836_24] hu860_392] hckey] r1284] hiv] hu1332_48] hspBack] hstate] hsAddr] hrAddr] hsmOwn] haesHw] hheap] hk]
            iMod (u_reclaim8 _ _) with [h372w] as r372
            iMod (u_reclaim1 _ _) with [h380b] as r380
            iMod (ptsTo_reclaim_len 39 hmacPad) with [h381p] as r381
            iMod (ptsTo_reclaim_len 32 (by simp [keyToBytes32] : (keyToBytes32 mks.cipherKey).length = 32)) with [hckey] as r1252
            iMod (ptsTo_reclaim_len 16 (by simp [blockToBytesLE] : (blockToBytesLE mks.iv).length = 16)) with [hiv] as r1316
            iCombine r372 r380 r381 hu420_40 hu460 hu836_24 hu860_392 r1252 r1284 r1316 hu1332_48 as hu372_1008
            iDestruct (u_merge_l (ab 0), 372, [8, 1, 39, 40, 376, 24, 392, 32, 32, 16, 48]) with [hu372_1008] as hu372_1008
            iApply (td_blk56_ok E ab retPost tailPost hab msgType32 sretPtr spqrPtr tr rs2 spqrOut.state spqrCap pa5 sa5
              hsret48 hspqr_le hspqr_63 hspqr_nz hspqr_bnd (by omega) (by omega))
            iFrame
            iIntros [hpoll [hheap hall]]
            iDestruct (Entails.trans hK38 sepAnd_fst) with [hk] as hret_err
            iSpecialize hret_err with (pa5 - mallocPhysCost 23)
            iSpecialize hret_err with (sa5 - mallocSlotsCost 23); iApply hret_err
            iSplit; · exact ⟨hmac, by omega, by omega⟩
            iFrame
          · exfalso; revert hbit0; decide
      | true =>
        rw [hmac_false] at hmac; cases hmac


private theorem td_blk37_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (pa2 sa2 : Nat) (stage34Panic : Bool)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (_hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa2)
    (hspqr_path : ∃ spqrOut salt,
      recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
      pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
      recvKeyToSalt? spqrOut.key = some salt ∧
      pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 784 ∗
      ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
      ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToUninit (ab 0 + 1252#64) 48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
        m.Block mkgPtr mkgCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜(∃ spqrOut salt, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
              recvKeyToSalt? spqrOut.key = some salt ∧
              pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (_pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
            recvKeyToSalt? spqrOut.key = some salt ∧
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (⌜False⌝ ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 37
      [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
       .i64 mkgPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro serAddrs
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [hu1252 [hu1300 [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K37, [%hK37 hk]⟩
  dsimp only [CliHwStorageInv, SmUnpacked]
  iDestruct hhw as [haesHw hspqrHw]
  iDestruct hsmUnp as [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]
  iCombine hsret hmt hrecv h12 hsender hrs2 hlik hrik hu292 hq0p hq1p hq2p hq3p hu1140 hu1300 hmkgBack hstate hsAddr hrAddr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p haesHw hk as hFrm37
  iDestruct (hide_hyp) with [hFrm37] as ⟨%F37, [%hF37 hFrm37]⟩
  wp_steps
  have hterm : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet := by
    rcases hspqr_path with ⟨_, _, _, ht, _⟩; exact ht
  have hsp_npan : !(recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic = true := by
    rcases hspqr_path with ⟨_, _, hok, _⟩; rw [hok]; rfl
  iDestruct (E.spqrRecvFn (ab 0 + 204#64) smPtr (ab 0 + 1252#64) .full dqSm tr.pqrState sm.pqRatchet pa2 sa2) with [#hctx] as #hspFn
  td_call_sret 3, 2, 0, (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block
    (ab 0 + 204#64) smPtr (ab 0 + 1252#64) .full dqSm tr.pqrState sm.pqRatchet
    (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa2 sa2 pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)
  iSplitL [hu1252 hpqr hsmPqr hheap hspqrHw]
  · td_call_dsimp spqrRecvSpec
    iSplit
    · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
        hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 1252) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1252) (len := 48) (by omega),
        hpqr_len, hpqr_val, hsm_pqr, hsp_npan, hterm, by omega, by omega⟩
    · iFrame
  · iClear hspFn; td_call_dsimp spqrRecvSpec
    iIntros ⟨%pa3, %sa3, [%hp3 [hspRes [hpqr [hsmPqr [hheap hspqrHw]]]]]⟩
    rcases hp3 with ⟨hpa3, hsa3⟩
    iDestruct (hF37) with [hFrm37] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hlik] hrik] hu292] hq0p] hq1p] hq2p] hq3p] hu1140] hu1300] hmkgBack] hstate] hsAddr] hrAddr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] haesHw] hk]
    cases hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
    | error serr =>
      rcases hspqr_path with ⟨_, _, hok, _⟩; rw [hok] at hrecv; cases hrecv
    | ok spqrOut =>
      dsimp only [SpqrRecvResultOwn, RustVecU8Own]
      iDestruct hspRes as [%_hspB [⟨%spqrCap, %spqrPtr, [%hspP [h1252 [h1260 [h1268 hspBack]]]]⟩ hpqOpt]]
      rcases hspP with ⟨_, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
      iDestruct (Entails.of_eq (by simp only [↓reduceIte] :
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap
           else emp)) =
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap))) with [hspBack] as hspBack
      iDestruct (ptsToU64_ab_add (ab 0) (a := 1252) (b := 8) (c := 1260) rfl) with [h1260] as h1260
      iDestruct (ptsToU64_ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl) with [h1268] as h1268
      iDestruct (Entails.of_eq (congrArg (fun p => OptVecU8Own m.Block p .full spqrOut.key)
        (ab_add (ab 0) (a := 1252) (b := 24) (c := 1276) rfl))) with [hpqOpt] as hpqOpt
      dsimp only [ptsToU64]
      iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
        (by decide : 1252#64 = BitVec.ofNat 64 (1380 + 18446744073709551488)))) with [h1252] as h1252
      iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292 hq0p hq1p hq2p hq3p hu1140 h1260 h1268 hpqOpt hu1300 hspBack hmkgBack hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p haesHw hspqrHw hheap habort hk as hS37o
      iDestruct (hide_hyp) with [hS37o] as ⟨%S37o, [%hS37o hS37o]⟩
      wp_steps; wp_branch hneg1
      · exfalso
        have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
          simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hneg1; bv_omega
        have hne0 := ofNat64_add_one_ne_zero hspqr_63
        simp [this] at hne0
      · iDestruct (hS37o) with [hS37o] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292] hq0p] hq1p] hq2p] hq3p] hu1140] h1260] h1268] hpqOpt] hu1300] hspBack] hmkgBack] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] haesHw] hspqrHw] hheap] habort] hk]
        iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
          (by decide : BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64))) with [h1252] as h1252
        iClear habort
        rcases Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps F K) F tr.pqrState sm.pqRatchet hrecv) with ⟨salt, hsalt⟩
        iApply (td_blk38_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr receiverPtr senderPtr
          mkgPtr spqrPtr dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32 recipientName recipientDev32
          mkg mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut spqrCap salt pa3 sa3
          hsret48 hsender_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid hvm hfmt
          hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
          hspqr_le hspqr_63 hspqr_nz (fun _ => hspqr_bnd) hsalt (by omega) (by omega)
          (by rcases hspqr_path with ⟨so, sa, hok, _, hsa, hm⟩; rw [hrecv] at hok; injection hok with hok; subst hok; rw [hsalt] at hsa; injection hsa with hsa; subst hsa; exact hm))
        dsimp only [ptsToU64, SmUnpacked, RustVecU8Own]; iFrame
        iSplit
        · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [haesHw [hheap hall]]]]]]]
          iDestruct (Entails.trans hK37 sepAnd_fst) with [hk] as hret_err
          iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
          iSplit; · exact ⟨⟨spqrOut, salt, hrecv, hsalt, herrP.1⟩, by omega, by omega⟩
          dsimp only [CliHwStorageInv]; iFrame
        · iIntros %pt %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [haesHw [hheap hall]]]]]]]
          iDestruct (Entails.trans hK37 sepAnd_snd) with [hk] as hret_ok
          iSpecialize hret_ok with spqrOut; iSpecialize hret_ok with salt
          iSpecialize hret_ok with pt; iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'
          iApply hret_ok
          iSplit; · exact ⟨hrecv, hsalt, hokP.1, by omega, by omega⟩
          dsimp only [CliHwStorageInv]; iFrame


private theorem td_blk35_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr fmtPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (fmtBytes pad4 tail52 : List (BitVec 8)) (fmtCap pa2 sa2 : Nat)
    (_hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa2)
    (hspqr_path : ∃ spqrOut salt,
      recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
      pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
      recvKeyToSalt? spqrOut.key = some salt ∧
      pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    let stage34Panic : Bool := false
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsTo (ab 0) .full (leBytes32 (msgType32.truncate 32)) ∗
      ptsTo (ab 0 + 4#64) .full (leBytes64 receiverPtr) ∗
      ptsTo (ab 0 + 12#64) .full (leBytes32 sm.counter) ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 376#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 mkg.counter) ∗
      ptsTo (ab 0 + 408#64) .full tail52 ∗
      ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗
      ptsTo (ab 0 + 948#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
      ptsTo (ab 0 + 956#64) .full (leBytes64 fmtPtr) ∗
      ptsTo (ab 0 + 964#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      ptsTo fmtPtr .full fmtBytes ∗
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜True ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (_pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
          ⌜False ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (⌜False⌝ ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 35
      [.i64 (BitVec.ofNat 64 fmtCap), .i64 smPtr, .i64 fmtPtr,
       .i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 statePtr] tailPost := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrs2 [hpqr [hlik [hrik [hu292_80 [h372t [h376p [hmkgVec [h404c [h408p [hu460_232 [hu692 [hu728 [h948 [h956 [h964 [hu972 [hfmtBs [hfmtRest [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort2 hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K35, [%hK35 hk]⟩
  iDestruct (hide_hyp) with [hpqr] as ⟨%PQR, [%hPQR hpqr]⟩
  dsimp only [RustVecU8Own]
  iDestruct hmkgVec as ⟨%mkgCap, %mkgPtr, [%hmkgP [h380 [h388 [h396 hmkgBack]]]]⟩
  iDestruct (hPQR) with [hpqr] as hpqr
  rcases hmkgP with ⟨_, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  iDestruct (Entails.of_eq (by simp only [↓reduceIte] :
    (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap
       else emp)) =
    (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
      ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap))) with [hmkgBack] as hmkgBack
  iDestruct (ptsToU64_ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl) with [h388] as h388
  iDestruct (ptsToU64_ab_add (ab 0) (a := 380) (b := 16) (c := 396) rfl) with [h396] as h396
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16
  let q2 := (tail52.drop 20).take 16
  let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by
    dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
    rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
        ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
    rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
        ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
  have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
  have hsp_mkg64' : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 mkg.counter) ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := hsp_mkg64
  iCombine h404c h408p as h404_56; iCombine h396 h404_56 as h396_64
  iDestruct (Entails.of_eq hsp_mkg64') with [h396_64] as [hq0s [hq1s [hq2s hq3s]]]
  iDestruct (Entails.of_eq hp4_eq) with [h376p] as h376p
  iMod (u_reclaim4 _ _) with [hcnt] as r12
  iCombine r12 hu16 as hu12_8
  iDestruct (u_merge_l (ab 0), 12, [4, 4]) with [hu12_8] as hu12_8
  iDestruct (u_split_l (ab 0), 972, [104, 16, 16, 16, 16, 112, 16, 16, 96]) with [hu972] as
    [hu972_104 [hu1076 [hu1092 [hu1108 [hu1124 [hu1140 [hu1252 [hu1268 hu1284]]]]]]]]
  iCombine hsret hu0 hrecv hsender hrs2 hpqr hlik hrik hu292_80 h372t hu460_232 hu692 hu728 h948 h956 h964 hu972_104 hu1140 hu1284 hfmtBs hfmtRest hmkgBack hstate hsAddr hrAddr hsmUnp hhw hheap habort2 hk as hS35
  iDestruct (hide_hyp) with [hS35] as ⟨%S35, [%hS35 hS35]⟩
  dsimp only [ptsToU64, ptsToU32]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64)
    (bs1 := leBytes64 (BitVec.ofNat 64 mkgCap)) (bs2 := leBytes64 mkgPtr)
    (by rfl) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm (by simp [leBytes64]) (by simp [leBytes64]))
  iFrame [h380 h388]; iIntros [h380 h388]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
  iFrame [hu1252 hu1268]; iIntros [hu1252 hu1268]
  iDestruct (ptsTo_of_w128 hq0) with [hu1252] as hu1252
  iDestruct (ptsTo_of_w128 hq1) with [hu1268] as hu1268
  wp_step; wp_step; wp_step; wp_step; wp_step
  iApply (td_storePairQ_split (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm)
  iFrame [hu1076 hu1092]; iIntros [hq0d hq1d]
  iDestruct (ptsTo_of_w128 hq0) with [hq0d] as hq0d
  iDestruct (ptsTo_of_w128 hq1) with [hq1d] as hq1d
  wp_step; wp_step; wp_step
  iApply (td_storePairQ_split (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm)
  iFrame [hu1108 hu1124]; iIntros [hq2d hq3d]
  iDestruct (ptsTo_of_w128 hq2) with [hq2d] as hq2d
  iDestruct (ptsTo_of_w128 hq3) with [hq3d] as hq3d
  wp_steps
  iDestruct (hS35) with [hS35] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hsender] hrs2] hpqr] hlik] hrik] hu292_80] h372t] hu460_232] hu692] hu728] h948] h956] h964] hu972_104] hu1140] hu1284] hfmtBs] hfmtRest] hmkgBack] hstate] hsAddr] hrAddr] hsmUnp] hhw] hheap] habort2] hk]
  iMod (u_reclaim4 _ _) with [h372t] as r372
  iMod (u_reclaim4 _ _) with [h376p] as r376
  iMod (u_reclaim8 _ _) with [h380] as r380
  iMod (u_reclaim8 _ _) with [h388] as r388
  iMod (ptsTo_reclaim_len 16 hq0) with [hq0s] as r396
  iMod (ptsTo_reclaim_len 16 hq1) with [hq1s] as r412
  iMod (ptsTo_reclaim_len 16 hq2) with [hq2s] as r428
  iMod (ptsTo_reclaim_len 16 hq3) with [hq3s] as r444
  iMod (u_reclaim8 _ _) with [h948] as r948
  iMod (u_reclaim8 _ _) with [h956] as r956
  iMod (u_reclaim8 _ _) with [h964] as r964
  iCombine hu292_80 r372 r376 r380 r388 r396 r412 r428 r444 hu460_232 hu692 hu728 r948 r956 r964 hu972_104 as hu292_784
  iDestruct (u_merge_l (ab 0), 292, [80, 4, 4, 8, 8, 16, 16, 16, 16, 232, 36, 220, 8, 8, 8, 104]) with [hu292_784] as hu292_784
  iMod (ptsTo_reclaim_len 16 hq0) with [hu1252] as r1252
  iMod (ptsTo_reclaim_len 16 hq1) with [hu1268] as r1268
  iCombine r1252 r1268 hu1284 as hu1252_128
  iDestruct (u_merge_l (ab 0), 1252, [16, 16, 96]) with [hu1252_128] as hu1252_128
  iDestruct (u_split_l (ab 0), 1252, [48, 80]) with [hu1252_128] as [hu1252_48 hu1300_80]
  have hcall37 :
      (ctx ∗ ptsToUninit sretPtr 48 ∗
        ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 784 ∗
        ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
        ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
        ptsToUninit (ab 0 + 1140#64) 112 ∗
        ptsToUninit (ab 0 + 1252#64) 48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
        (if stage34Panic then abortPre else emp) ∗ K35) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 37
        [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
         .i64 mkgPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
    iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0d [hq1d [hq2d [hq3d [hu1140 [hu1252 [hu1300 [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]]]]]]]
    iApply (td_blk37_ok E ab retPost tailPost hab (msgType32.truncate 32) smPtr sretPtr statePtr
      receiverPtr senderPtr mkgPtr dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32
      recipientName recipientDev32 mkg mkgCap pad4 tail52 q0 q1 q2 q3 pa2 sa2 stage34Panic
      hsret48 hsender_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct
      hsnd_sid hrcp_sid hpqr_len hpqr_val hspqr_term_ok hvm hfmt hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz
      (fun _ => hmkg_bnd) hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64 hpa2 hsa2 hspqr_path)
    iFrame
    iSplit
    · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
      iDestruct (Entails.trans hK35 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
      iSplit
      · exact ⟨trivial, herrP.2.1, herrP.2.2⟩
      · iFrame
    · iIntros %spqrOut %salt %pt %pa' %sa' %hokP [hpoll _]
      iDestruct hpoll as %hf; exact False.elim hf
  wp_branch hfmtz
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0; simp only [↓reduceIte]; iClear hfmtRest; iClear hfmtBs
    iApply (hcall37); dsimp only [ptsToU32, ptsToU64]; iFrame
  · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]
    iDestruct hfmtRest as [hfmtUn hfmtBlk]
    iCombine hfmtBs hfmtUn as hfmtAll
    iMod (reclaim_vec_backing hfmt_le) with [hfmtAll] as hfmtUnAll
    iCombine hsret hu0 hrecv hu12_8 hsender hrs2 hpqr hlik hrik hu292_784 hq0d hq1d hq2d hq3d hu1140 hu1252_48 hu1300_80 hmkgBack hstate hsAddr hrAddr hsmUnp hhw habort2 hk as hFrm36
    iDestruct (hide_hyp) with [hFrm36] as ⟨%F36, [%hF36 hFrm36]⟩
    wp_steps
    iDestruct (E.deallocFn fmtPtr fmtCap pa2 sa2) with [#hctx] as #hfrFn
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block fmtPtr fmtCap pa2 sa2 m.freeStackNeed)
    iSplitL [hfmtUnAll hfmtBlk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplit; · exact ⟨rfl, hfmt_nz⟩
      iFrame
    · iClear hfrFn; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_36
      iDestruct (hF36) with [hFrm36] as [[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hu12_8] hsender] hrs2] hpqr] hlik] hrik] hu292_784] hq0d] hq1d] hq2d] hq3d] hu1140] hu1252_48] hu1300_80] hmkgBack] hstate] hsAddr] hrAddr] hsmUnp] hhw] habort2] hk]
      iApply (hcall37); dsimp only [ptsToU32, ptsToU64]; iFrame


private theorem td_blk25_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (fmtBytes : List (BitVec 8)) (pa1 sa1 : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa1 : pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa1)
    (hsa1 : pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa1)
    (hstage34_path : ∃ mkg rs2 spqrOut salt,
      pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mkg, rs2) ∧
      recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
      pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
      recvKeyToSalt? spqrOut.key = some salt ∧
      pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    let stage34Panic : Bool := false
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 400 ∗
      ChainKeyAt (ab 0 + 692#64) .full ck ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗
      RustVecU8Own m.Block (ab 0 + 948#64) .full fmtBytes ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa1 sa1 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜True ∧
            pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (_pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
          ⌜False ∧
            pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (⌜False⌝ ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 25
      [.i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hck [hu728 [hfmt [hu972 [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K25, [%hK25 hk]⟩
  dsimp only [RustVecU8Own]
  iDestruct hfmt as ⟨%fmtCap, %fmtPtr, [%hfmtP [h948 [h956 [h964 hfmtBack]]]]⟩
  rcases hfmtP with ⟨_, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
  iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl) with [h956] as h956
  iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl) with [h964] as h964
  iDestruct (Entails.of_eq (by
    simp only [↓reduceIte]
    exact vec_backing_split_ptsTo hfmt_le :
    (if fmtCap = 0 then emp else ptsTo fmtPtr .full fmtBytes ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap
       else emp)) = _)) with [hfmtBack] as [hfmtBs hfmtRest]
  iDestruct (u_split_l (ab 0), 292, [80, 88, 232]) with [hu292] as [hu292_80 [hu372_88 hu460_232]]
  dsimp only [TripleRatchetOwn, SmUnpacked]
  iDestruct htr as [%_htrB [hrs [hpqr [hlik hrik]]]]
  iDestruct (Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full tr.pqrState) (ab_add (ab 0) (a := 28) (b := 176) (c := 204) rfl))) with [hpqr] as hpqr
  iDestruct (Entails.of_eq (congrArg (fun p => IdentityKeyAt p .full tr.localIdentityKey) (ab_add (ab 0) (a := 28) (b := 200) (c := 228) rfl))) with [hlik] as hlik
  iDestruct (Entails.of_eq (congrArg (fun p => IdentityKeyAt p .full tr.remoteIdentityKey) (ab_add (ab 0) (a := 28) (b := 232) (c := 260) rfl))) with [hrik] as hrik
  iDestruct hsmUnp as [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]
  have habort_split : (if stage34Panic then abortPre else emp) =
      ((if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic then abortPre else emp) ∗
       (if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic then emp
        else if stage34Panic then abortPre else emp)) := by
    rcases hstage34_path with ⟨mkg, rs2, _, _, hmk, _⟩
    simp [stage34Panic, hmk]
  iDestruct (Entails.of_eq habort_split) with [habort] as [habort1 habort2]
  iCombine hsret hrecv hu16 hsender hpqr hlik hrik hu292_80 hu460_232 hu728 hu972 hfmtRest hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmAd hsmC hsmPc hsmVer hsmP7p hhw habort2 hk as hS25
  iDestruct (hide_hyp) with [hS25] as ⟨%S25, [%hS25 hS25]⟩
  dsimp only [ptsToU64, ptsToU32]
  wp_steps
  iDestruct (E.consumeMkFn (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr
    dqSm .full .full tr.ratchet sm.senderRatchetKey ck sm.counter msgType fmtBytes pa1 sa1 hcmk_ok) with [#hctx] as #hcmkFn
  td_call_sret 7, 7, 0, (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre (ab 0 + 372#64)
    (ab 0 + 28#64) (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey ck
    sm.counter msgType fmtBytes pa1 sa1 pops.consumeMkPhys pops.consumeMkSlots pops.callStack
    pops.consumeMkEval pops.consumeMkDom)
  iSplitL [hu372_88 hrs hsmPk hck hfmtBs hheap habort1]
  · td_call_dsimp ratchetConsumeMessageKeySpec
    iSplit
    · exact ⟨rfl, rfl, rfl, rfl, by simp,
        by rw [← hmt]; bv_omega,
        rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 88) (by omega),
        by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
    · iFrame
  · iClear hcmkFn; td_call_dsimp ratchetConsumeMessageKeySpec
    cases hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet with
    | mk mkRes rs2 =>
      simp only [hcmk]
      cases mkRes with
      | error mkErr =>
        rcases hstage34_path with ⟨_, _, _, _, hok, _⟩; rw [hcmk] at hok; cases hok
      | ok mkg =>
        have hne_pan : Except.ok mkg ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) :=
          fun h => nomatch h
        simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
        iIntros ⟨%pa2, %sa2, [%hp2 [⟨%pad4, %tail52, [%hresP [h372t [h376p [hmkgVec [h404c h408p]]]]]⟩ [hrs2 [hsmPk [hu692 [hfmtBs hheap]]]]]]⟩
        rcases hp2 with ⟨hpa2, hsa2⟩
        rcases hresP with ⟨_, _, hp4, ht52⟩
        have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk
        dsimp only [ptsToU32]
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [h376p] as h376p
        iDestruct (Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full mkg.seed) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl))) with [hmkgVec] as hmkgVec
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 32) (c := 404) rfl) with [h404c] as h404c
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl) with [h408p] as h408p
        wp_steps; wp_branch hne2
        · iDestruct (hS25) with [hS25] as [[[[[[[[[[[[[[[[[[[[[[[[[hsret hrecv] hu16] hsender] hpqr] hlik] hrik] hu292_80] hu460_232] hu728] hu972] hfmtRest] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] hhw] habort2] hk]
          have hab2_eq : (if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic then emp
              else if stage34Panic then abortPre else emp) = (if stage34Panic then abortPre else emp) := by
            rw [hcmk]; simp only [reduceCtorEq, ↓reduceIte]
          iDestruct (Entails.of_eq hab2_eq) with [habort2] as habort2
          iApply (td_blk35_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr receiverPtr senderPtr fmtPtr
            dqS dqR dqSm tr ck rs2 sd1 sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32
            mkg fmtBytes pad4 tail52 fmtCap pa2 sa2 hcmk hsret48 hsender_nz hsm_nz hsm_al hsm120 hsmPad
            hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct hsnd_sid hrcp_sid hpqr_len hpqr_val hspqr_term_ok hvm hfmt hmkg_seed_lt
            hp4 ht52 hfmt_le hfmt_63 hfmt_nz (by omega) (by omega)
            (by rcases hstage34_path with ⟨mkg', rs2', so, sa, hok, hsp, ht, hsa, hm⟩; rw [hcmk] at hok; injection hok with h1 h2; injection h1 with h1; subst h1; exact ⟨so, sa, hsp, ht, hsa, hm⟩))
          dsimp only [ptsToU64, SmUnpacked]; iFrame
          iSplit
          · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
            iDestruct (Entails.trans hK25 sepAnd_fst) with [hk] as hret_err
            iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
            iSplit; · exact ⟨herrP.1, by omega, by omega⟩
            iFrame
          · iIntros %pt %sd'' %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
            iDestruct (Entails.trans hK25 sepAnd_snd) with [hk] as hret_ok
            iSpecialize hret_ok with pt; iSpecialize hret_ok with sd''
            iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
            iSplit; · exact ⟨hokP.1, by omega, by omega⟩
            iFrame
        · exfalso; revert hne2; decide


private theorem td_blk24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa)
    (hstage34_path : ∃ mkg rs2 spqrOut salt,
      pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mkg, rs2) ∧
      recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
      pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
      recvKeyToSalt? spqrOut.key = some salt ∧
      pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    let stage34Panic : Bool := false
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 368 ∗
      ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
      ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
      ptsToUninit (ab 0 + 692#64) 688 ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa sa ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜True ∧
            pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (_pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
          ⌜False ∧
            pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (⌜False⌝ ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K24, [%hK24 hk]⟩
  have hsym37 : (tdCfg pl m pops).symAddr 37 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  iDestruct (u_split_l (ab 0), 692, [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360]) with [hu692] as
    [hu692a [hu708 [hu712 [hu728 [hu948 [hu956 [hu964 [hu972 [hu996 [hu1004 [hu1012 hu1020]]]]]]]]]]]
  iCombine hsret hu0 hrecv hcnt hu16 htr hu292 hu728 hu972 hu1020 hstate hsAddr hrAddr hsmUnp hhw hheap habort hk as hS24
  iDestruct (hide_hyp) with [hS24] as ⟨%S24, [%hS24 hS24]⟩
  dsimp only [ptsToU64]
  wp_steps
  iDestruct (hS24) with [hS24] as [[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] htr] hu292] hu728] hu972] hu1020] hstate] hsAddr] hrAddr] hsmUnp] hhw] hheap] habort] hk]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 16) = 692#64 from rfl))) with [hu692a] as h692
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 36) = 712#64 from rfl))) with [hu712] as h712
  iDestruct (ptsTo_of_w128 hck_t16) with [h692] as h692
  iDestruct (ptsTo_of_w128 hck_d20) with [h712] as h712
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 708#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE ((ckb.drop 16).take 4) 0)))) with [hu708] as h708
  have hckPack : ((ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
      ptsTo (ab 0 + 708#64) .full (leBytes32 (word32OfBytesLE ((ckb.drop 16).take 4) 0))) ∗
      ptsTo (ab 0 + 712#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) ⊢
      ChainKeyAt (ab 0 + 692#64) .full ck := by
    dsimp only [ChainKeyAt, ptsToU32]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 692) (len := 36) (by omega)) ?_
    rw [leBytes32_word32_exact hck_m4, ptsTo_append (addr := ab 0 + 712#64) (by simp [hckb32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hckb32],
        ab_add (ab 0) (a := 712) (b := 12) (c := 724) rfl,
        ab_add (ab 0) (a := 692) (b := 32) (c := 724) rfl]
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗ ptsTo (ab 0 + 708#64) .full ((ckb.drop 16).take 4)) ∗
        ptsTo (ab 0 + 712#64) .full (ckb.drop 20)) ∗ ptsTo (ab 0 + 724#64) .full (leBytes32 ck.index)) ?_
    rw [ptsTo_join_step (by rw [hck_t16]; bv_omega) (by omega),
        ptsTo_join_step (by simp [hck_t16, hck_m4]) (by simp [hck_t16, hck_m4, hckb32]),
        List.append_assoc, show ckb.drop 20 = (ckb.drop 16).drop 4 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
    exact Entails.rfl
  iCombine h692 h708 h712 as hckIn
  iDestruct (hckPack) with [hckIn] as hck692
  iMod (ptsTo_reclaim_len 16 hck_d20) with [h660] as r660
  iMod (ptsTo_reclaim_len 16 hck_t16) with [h676] as r676
  iCombine hu292 r660 r676 as hu292_400
  iDestruct (u_merge_l (ab 0), 292, [368, 16, 16]) with [hu292_400] as hu292_400
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 1004#64) .full (leBytes64 p)) hsym37)) with [hu1004] as h1004
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 1012#64) .full (leBytes64 w))
    (show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl))) with [hu1012] as h1012
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 956#64) .full (leBytes64 w))
    (show BitVec.zeroExtend 64 1#32 = 1#64 from rfl))) with [hu956] as h956
  iCombine hsret hu0 hrecv hcnt hu16 hsender htr hu292_400 hck692 hu728 hu972 hu1020 hstate hrAddr hsmUnp hhw habort hk as hFrm23
  iDestruct (hide_hyp) with [hFrm23] as ⟨%F23, [%hF23 hFrm23]⟩
  iDestruct (E.addrFmtFn senderPtr (ab 0 + 996#64) (ab 0 + 948#64)
    (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) dqS senderName senderDev32 pa sa) with [#hctx] as #hfmtFn
  td_call 23, 2, 1, (protocolAddressFmtSpec pl m.Heap m.Block senderPtr (ab 0 + 996#64) (ab 0 + 948#64)
    (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) dqS senderName senderDev32 pa sa pops.callPhys pops.callSlots pops.callStack)
  iSplitL [hsAddr hu996 h1004 h1012 hu948 h956 hu964 hheap]
  · td_call_dsimp protocolAddressFmtSpec
    iSplit
    · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 996) (len := 24) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 948) (len := 24) (by omega),
        Or.inr rfl, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩
    · dsimp only [ptsToU64]
      rw [ab_add (ab 0) (a := 996) (b := 8) (c := 1004) rfl, ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl,
          ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl, ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl]
      iFrame
  · iClear hfmtFn; td_call_dsimp protocolAddressFmtSpec
    iIntros %rfmt ⟨%pa1, %sa1, %fmtBytes, [%hfmtP [hsAddr [hu996 [hfmtVec hheap]]]]⟩
    rcases hfmtP with ⟨hfmt0, hpa1, hsa1⟩
    wp_steps; wp_branch hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · iDestruct (hF23) with [hFrm23] as [[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] hsender] htr] hu292_400] hck692] hu728] hu972] hu1020] hstate] hrAddr] hsmUnp] hhw] habort] hk]
      iCombine hu972 hu996 hu1020 as hu972_408
      iDestruct (u_merge_l (ab 0), 972, [24, 24, 360]) with [hu972_408] as hu972_408
      iApply (td_blk25_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm tr ck sd1 sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32
        fmtBytes pa1 sa1 hmt hsret48 hsender_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi
        hsm_addrs hsm_pqr hsm_ct hsnd_sid hrcp_sid hch_ok hmfj hpqr_len hpqr_val hspqr_term_ok hvm hfmt hcmk_ok hcmk_dom hseed_lt (by omega) (by omega) hstage34_path)
      dsimp only [ptsToU64]; iFrame
      iSplit
      · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
        iDestruct (Entails.trans hK24 sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
        iSplit; · exact ⟨herrP.1, by omega, by omega⟩
        iFrame
      · iIntros %pt %sd'' %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
        iDestruct (Entails.trans hK24 sepAnd_snd) with [hk] as hret_ok
        iSpecialize hret_ok with pt; iSpecialize hret_ok with sd''
        iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
        iSplit; · exact ⟨hokP.1, by omega, by omega⟩
        iFrame


/-! ### Top-Level V2 Entry Proof & Headline `AbiCallOk` Theorem -/

private theorem td_v2_mac_fail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    let abi := tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail
    ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
        cliHandshakeTryDecryptHints.layout.allocaOffs ab →
      (ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) ∗
        ptsToUninit (ab 0) 1380) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab
        (fun _ =>
          abi.post (CallSig.regsOfVals (cLocs 7)
            [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {} ∗
          ptsToUninit (ab 0) 1380)
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {}) := by
  intro abi ab a0 a1 a2 a3 a4 a5 a6 hab
  dsimp only [abi, tryDecryptMacFailSpec, CallSig.regsOfVals, cLocs, RegLoc.write,
    AtomSep.ABI.V2.writeGpr8, AbiVal.as64]
  iStart as [#hctx [[%hpre [hsret [hstate [hsAddr [hrAddr [hsmOwn [hcoins [hhw hheap]]]]]]]] huAll]]
  rcases hpre with ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
    hsm_nz, hsm_al, hsm_addrs, hbd, hpath, hpa_tot, hsa_tot⟩
  change a0 = sretPtr at h0; change a1 = statePtr at h1; change a2 = senderPtr at h2
  change a3 = receiverPtr at h3; change a4 = smPtr at h4
  change a5.truncate 8 = messageTypeByte msgType at h5; change a6 = sessType at h6
  subst a0; subst a1; subst a2; subst a3; subst a4; subst a6
  rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
  rcases hpath with ⟨localIk, remoteIk, tr0, oldSc0, rk1_0, recvCk0, h32_0, rk2_0, sendCk0,
    rs'0, mkg0, rs2_0, spqrOut0, salt0, hloc_ok, hrem_ne, hrem_ok, htr0_ok, hrcs0_lt5,
    hfind0_none, hsc0_some, hcc1_0, hcc2_0, hdh0, hcmk0, hspqr0, hterm0, hsalt0, hmac0⟩
  dsimp only [SignalMessageOwn]
  iDestruct hsmOwn as ⟨%smPad, [%hsmP [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]]⟩
  rcases hsmP with ⟨hsm120, hsmPad⟩
  have hrc_ex : (∃ tr, pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain := fun ⟨tr, htr⟩ => (htr_all _ tr htr).1
  have hmt_zext : (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = messageTypeByte msgType := by
    rw [show (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = a5.truncate 8 by bv_omega]; exact h5
  iApply (td_blk0_to_8_ok E ab _ _ hab sretPtr statePtr senderPtr receiverPtr smPtr a5 sessType
    dqS dqR sd senderName senderDev32 recipientName recipientDev32 hlik_len hrik_len
    ⟨localIk, hloc_ok⟩ hrem_ne ⟨remoteIk, hrem_ok⟩)
  iFrame
  iIntros %selfW %hself [hu0 [hsender [hu28 [hstate [hsAddr hrAddr]]]]]
  iApply (td_blk8_to_24_45_ok E ab _ _ hab statePtr selfW sretPtr smPtr
    (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr (BitVec.zeroExtend 64 (a5.truncate 32)) senderPtr
    dqSm sd (evalIsSelfSend sd recipientName senderName) sm physAvail slotsAvail
    hself hsret48
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega)
    hrc_ex ⟨tr0, oldSc0, (rk1_0, recvCk0), htr0_ok, hfind0_none, hsc0_some, hcc1_0⟩)
  iFrame
  iSplit
  · iIntros %pa' %sa' %herrP _
    exfalso
    rcases herrP.1 with htr | ⟨tr, htr, hfind | ⟨hfind, hsc | ⟨oldSc, hsc, hcc1⟩⟩⟩
    · rw [htr0_ok] at htr; cases htr
    · rw [htr0_ok] at htr; injection htr with htr; subst htr; rw [hfind0_none] at hfind; cases hfind
    · rw [htr0_ok] at htr; injection htr with htr; subst htr; rw [hsc0_some] at hsc; cases hsc
    · rw [htr0_ok] at htr; injection htr with htr; subst htr
      rw [hsc0_some] at hsc; injection hsc with hsc; subst hsc
      rw [hcc1_0] at hcc1; cases hcc1
  · iSplit
    · iIntros %tr %ck %pa1 %sa1 %hp1 _
      exfalso; rcases hp1 with ⟨htr, hfind, _⟩
      rw [htr0_ok] at htr; injection htr with htr; subst htr; rw [hfind0_none] at hfind; cases hfind
    · iIntros %tr %oldSc %rk1 %recvCk %pa2 %sa2 %hp2
        [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc1 [hu444 [hstate [hsmPk [hsmC hheap]]]]]]]]]]]]]]]]]]]]]
      rcases hp2 with ⟨htr, hfind, hsc, hcc1, hpa2, hsa2⟩
      rw [htr0_ok] at htr; injection htr with htr; subst htr
      rw [hsc0_some] at hsc; injection hsc with hsc; subst hsc
      rw [hcc1_0] at hcc1; injection hcc1 with h1; injection h1 with hrk1 hrc1; subst hrk1; subst hrc1
      rcases htr_all _ tr0 htr0_ok with ⟨_, _, hmfj, hdh_ok, hpqr_len, hpqr_val, _, hseed_lt, htape32_fn, hspqr_term_ok, hvm, hfmt, hcmk_ok, _, hcmk_dh⟩
      have htape32 : 32 ≤ tape.length := htape32_fn hfind0_none
      iApply (td_blk45_to_24_ok E ab _ _ hab (BitVec.zeroExtend 64 (a5.truncate 32)) smPtr sretPtr statePtr
        receiverPtr senderPtr nextPtr dqSm dqTape tr0 oldSc0 rk1_0 recvCk0 sm tape pa2 sa2 hsc0_some hcc1_0
        htape32 hrcs0_lt5 hsret48
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega)
        hevict (fun _ => ⟨(rk2_0, sendCk0), hcc2_0⟩))
      iFrame
      iSplit
      · iIntros %pa' %sa' %hdhN _
        exfalso; rw [hdh0] at hdhN; exact nomatch hdhN.1
      · iIntros %rs' %pa3 %sa3 %hdhP [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk [hcoins hheap]]]]]]]]]]]]]
        rcases hdhP with ⟨hdh, hpa3, hsa3⟩
        rw [hdh0] at hdh; injection hdh with hdh; injection hdh with hrs'; subst hrs'
        have hch_ok' : ChainsOk rs'0 := hdh_ok rs'0 recvCk0 hdh0
        have hseed_lt' : ∀ rc ∈ rs'0.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 :=
          dhRatchetStep_seed_len_lt hseed_lt hdh0
        have hmfj' : rs'0.maxForwardJumps ≤ 25000 := by
          have hmfj0 := hmfj rfl
          unfold evalDhRatchetStep at hdh0
          rw [hsc0_some] at hdh0; dsimp only at hdh0; rw [hcc1_0] at hdh0; dsimp only at hdh0
          rw [dite_eq_left h32_0] at hdh0
          rw [hcc2_0] at hdh0
          simp only [Option.some.injEq, Prod.mk.injEq] at hdh0
          rw [← hdh0.1]; exact hmfj0
        have hmt_zext2 : (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32)).truncate 8 =
            messageTypeByte msgType := by rw [zext64_trunc32]; exact hmt_zext
        iApply (td_blk24_ok E ab _ _ hab
          (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32))
          smPtr sretPtr statePtr receiverPtr senderPtr
          dqS dqR dqSm { tr0 with ratchet := rs'0 } recvCk0 (pops.trSessionAfter sd) sm smAddrs smPad msgType
          senderName senderDev32 recipientName recipientDev32 pa3 sa3
          hmt_zext2 hsret48 hsend_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct
          hsnd_sid hrcp_sid hch_ok' hmfj' hpqr_len hpqr_val hspqr_term_ok hvm hfmt hcmk_ok
          (hcmk_dh hfind0_none rs'0 recvCk0 msgType hdh0) hseed_lt'
          (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega)
          ⟨mkg0, rs2_0, spqrOut0, salt0, hcmk0, hspqr0, hterm0, hsalt0, hmac0⟩)
        dsimp only [SmUnpacked]; simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]; iFrame
        iSplit
        · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
          iSplitR [hall]
          · iExists pa', sa', (pops.trSessionAfter sd), (nextPtr + 32#64), (tape.drop 32)
            iSplit; · exact ⟨by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega,
              by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega⟩
            dsimp only [SignalMessageOwn]; iFrame
          · iExact hall
        · iIntros %pt %sd'' %pa' %sa' %hokP _
          exact False.elim hokP.1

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
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  let E : TdEnv (ctx := ctx) m F K pops abortPre := ⟨hpl, hndef_mc, hctx, hrt, hm, pext, hfmt_ok, hmlkem⟩
  exact td_lift_mod16 m pops
    (tryDecryptMacFailSpec m F K pops sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (td_ctx_code hctx)
    (Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers tryDecryptWithStateAtom.id)))
    (by dsimp only [tryDecryptMacFailSpec, tryDecryptStackNeed, tdMcs, cliHandshakeTryDecryptHints]; omega)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (td_v2_mac_fail_ok E sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
      tape physAvail slotsAvail hevict)

end BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr
