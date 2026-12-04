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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1

/-!
# Success Path Part A2 (`0x0c4..0x160`) & Composed Part A (`Cli.SpqrSendEncryptOkA2`)

Proves `SignalMessage::new`, stack staging, `ChainKey::next_chain_key`, and dead-interval stack
collapse (`0x0c4..0x160`), and composes it with `otr_encrypt_ok_partA1` into `otr_encrypt_ok_partA`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  CodeAtomLoaded StackBelow regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append pure_sepConj_intro_left sepConj_assoc sepConj_mono_left
  sepExists_intro sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey MessageKeyGenerator SignalMessage OutgoingTripleRatchet aesCbcEncrypt
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (Send MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own OptVecU8Own PublicKeyAt KeyPairAt IdentityKeyAt ChainKeyAt
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  otrEncryptCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  OtrValidAddrs CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  maxOverSpqrMsgLen le_maxOverSpqrMsgLen otrEncrypt_outLen_bounds cmn1_ne_zero_of_lt_pow63
  keyToBytes32_len blockToBytesLE_len ctext_length_eq_outLen
  SimdCalleeSavedPreserved simdCalleeSavedPreserved_refl simdCalleeSavedPreserved_trans
  simdCalleeSavedPreserved_step simdCalleeSavedPreserved_finish
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  reaches_forget_ptsTo reaches_merge_uninit
  VecU8TailOwn SignalMessageBackings signalMessageOwn_to_chunks
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1 (
  reaches_trans_ctx_frame leBytes128_word128_exact
  leBytes128_readSlice_pair_32 merge_u64_pair merge_u32_pair otr_encrypt_ok_partA1
)

attribute [local irreducible]
  SimdCalleeSavedPreserved maxOverSpqrMsgLen ChainKey.messageKeys
  MessageKeyGenerator.generateKeys aesCbcEncrypt SignalMessage.new

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem reaches_unpack_signalMessage {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (src : BitVec 64)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (hpull : P ⊢ SignalMessageOwn block src .full sm addrs ∗ R)
    (hk : ∀ (smCap : Nat) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)),
      smCap < 2 ^ 63 →
      c0.length = 16 → c1.length = 16 → c2.length = 16 → c3.length = 16 →
      c4.length = 16 → c5.length = 16 → c6.length = 16 →
      Reaches onExit pc
        (ptsToU64 src .full (BitVec.ofNat 64 smCap) ∗
          ptsTo (src + 0x08#64) .full c0 ∗
          ptsTo (src + 0x18#64) .full c1 ∗
          ptsTo (src + 0x28#64) .full c2 ∗
          ptsTo (src + 0x38#64) .full c3 ∗
          ptsTo (src + 0x48#64) .full c4 ∗
          ptsTo (src + 0x58#64) .full c5 ∗
          ptsTo (src + 0x68#64) .full c6 ∗
          SignalMessageBackings block sm addrs smCap c0 c1 c2 c3 c4 c5 c6 ∗ R)
        post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hpull (sepConj_mono_left R (signalMessageOwn_to_chunks block src sm addrs))) ?_
  iterate 8 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  iterate 9 rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨hlt, h0, h1, h2, h3, h4, h5, h6⟩ =>
    hk _ _ _ _ _ _ _ _ hlt h0 h1 h2 h3 h4 h5 h6

private theorem reclaim_aes_sret_56 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (w0 : BitVec 64) (b16 : List (BitVec 8)) (hb16 : b16.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full b16 ∗
      ptsToUninit (p + 24#64) 32) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 56 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 8#64) 16 (by sep_frame; exact Entails.rfl) hb16 ?_
  refine reaches_merge_uninit p 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 24 32 (by decide) (by sep_cancel) hk

private theorem reclaim_sm_sret_120 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (w0 : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 16) (h3 : c3.length = 16)
    (h4 : c4.length = 16) (h5 : c5.length = 16) (h6 : c6.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w0 ∗
      ptsTo (p + 0x08#64) .full c0 ∗ ptsTo (p + 0x18#64) .full c1 ∗
      ptsTo (p + 0x28#64) .full c2 ∗ ptsTo (p + 0x38#64) .full c3 ∗
      ptsTo (p + 0x48#64) .full c4 ∗ ptsTo (p + 0x58#64) .full c5 ∗
      ptsTo (p + 0x68#64) .full c6) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 120 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x08#64) 16 (by sep_frame; exact Entails.rfl) h0 ?_
  refine reaches_merge_uninit p 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x18#64) 16 (by sep_frame; exact Entails.rfl) h1 ?_
  refine reaches_merge_uninit p 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x28#64) 16 (by sep_frame; exact Entails.rfl) h2 ?_
  refine reaches_merge_uninit p 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x38#64) 16 (by sep_frame; exact Entails.rfl) h3 ?_
  refine reaches_merge_uninit p 56 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x48#64) 16 (by sep_frame; exact Entails.rfl) h4 ?_
  refine reaches_merge_uninit p 72 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x58#64) 16 (by sep_frame; exact Entails.rfl) h5 ?_
  refine reaches_merge_uninit p 88 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x68#64) 16 (by sep_frame; exact Entails.rfl) h6 ?_
  exact reaches_merge_uninit p 104 16 (by decide) (by sep_cancel) hk

private theorem reclaim_mid_50_e8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (w50 : BitVec 64) (b58 b78 b98 : List (BitVec 8)) (wa8 : BitVec 32)
    (bb0 bd0 : List (BitVec 8))
    (h58 : b58.length = 32) (h78 : b78.length = 32) (h98 : b98.length = 16)
    (hb0 : bb0.length = 32) (hd0 : bd0.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w50 ∗
      ptsTo (p + 0x08#64) .full b58 ∗
      ptsTo (p + 0x28#64) .full b78 ∗
      ptsTo (p + 0x48#64) .full b98 ∗
      ptsToU32 (p + 0x58#64) .full wa8 ∗
      ptsToUninit (p + 0x5c#64) 4 ∗
      ptsTo (p + 0x60#64) .full bb0 ∗
      ptsTo (p + 0x80#64) .full bd0 ∗
      ptsToUninit (p + 0x90#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x98 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x08#64) 32 (by sep_frame; exact Entails.rfl) h58 ?_
  refine reaches_merge_uninit p 8 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x28#64) 32 (by sep_frame; exact Entails.rfl) h78 ?_
  refine reaches_merge_uninit p 40 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x48#64) 16 (by sep_frame; exact Entails.rfl) h98 ?_
  refine reaches_merge_uninit p 72 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x58#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit p 88 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 92 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x60#64) 32 (by sep_frame; exact Entails.rfl) hb0 ?_
  refine reaches_merge_uninit p 96 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x80#64) 16 (by sep_frame; exact Entails.rfl) hd0 ?_
  refine reaches_merge_uninit p 128 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 144 8 (by decide) (by sep_cancel) hk

set_option maxHeartbeats 400000 in
/-- Second half (`0x0c4..0x160`): `SignalMessage::new`, stack staging, `ChainKey::next_chain_key`,
and dead-interval stack collapse. -/
private theorem otr_encrypt_ok_partA2
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (rbM : MachineRegs)
    (sp1 sretPtr selfPtr localAddrOptPtr remoteAddrPtr outPtr msgPtr stPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (s : Send) (pqrKey : Salt)
    (stCap msgCap pa3 sa3 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0)
    (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_sm : B.signalMsgNewStack ≤ remStack)
    (hrem_nextck : B.ckNextChainKeyStack ≤ remStack)
    (hrb_sp : rbM.sp = sp1 - 544#64)
    (hrb_x29 : rbM.x29 = sp1)
    (hrb_x19 : rbM.x19 = sretPtr)
    (hrb_x20 : rbM.x20 = (sp1 - 544#64) + 0x58#64)
    (hrb_x21 : rbM.x21 = msgPtr)
    (hrb_x22 : rbM.x22 = BitVec.ofNat 64 s.msg.length)
    (hrb_x23 : rbM.x23 = (sp1 - 544#64) + 0xe8#64)
    (hrb_x24 : rbM.x24 = selfPtr)
    (hrb_x25 : rbM.x25 = BitVec.ofNat 64 ((ptext.length / 16 + 1) * 16))
    (hrb_x27 : rbM.x27 = remoteAddrPtr)
    (hrb_x28 : rbM.x28 = localAddrOptPtr)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_len : ptext.length < 2 ^ 30)
    (hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hmsg_len : s.msg.length ≤ 64)
    (hout_ne : outPtr ≠ 0#64)
    (hout_bnd : outPtr.toNat +
      (aesCbcEncrypt aes256Enc
        (((otr.senderChainKey.messageKeys F).generateKeys F pqrKey).cipherKey)
        (((otr.senderChainKey.messageKeys F).generateKeys F pqrKey).iv) ptext).length ≤ 2 ^ 64)
    (hmsg_ne : msgPtr ≠ 0#64)
    (hmsg_le : s.msg.length ≤ msgCap)
    (_hmsg_lt63 : msgCap < 2 ^ 63)
    (hmsg_bnd : msgPtr.toNat + msgCap ≤ 2 ^ 64)
    (hpa3 : mallocPhysCost ((ptext.length / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa3)
    (hsa3 : mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa3)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) :
    let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
    let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
      otr.localIdentityKey otr.remoteIdentityKey s.msg
    let nextCk : ChainKey :=
      ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed),
       otr.senderChainKey.index + 1⟩
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit (sp1 - 544#64) 0x30 ∗
        ptsTo ((sp1 - 544#64) + 0x30#64) .full
          (leBytes64 (BitVec.ofNat 64 s.state.length) ++ leBytes64 stPtr) ∗
        ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0x50#64) .full remoteAddrPtr ∗
        ptsTo ((sp1 - 544#64) + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
        ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
        ptsTo ((sp1 - 544#64) + 0x98#64) .full (blockToBytesLE mks.iv) ∗
        ptsToU32 ((sp1 - 544#64) + 0xa8#64) .full mks.counter ∗
        ptsToUninit ((sp1 - 544#64) + 0xac#64) 4 ∗
        ptsToU64 ((sp1 - 544#64) + 0xb0#64) .full (BitVec.ofNat 64 outLen) ∗
        ptsTo ((sp1 - 544#64) + 0xb8#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit ((sp1 - 544#64) + 0xc8#64) 344 ∗
        ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
        ptsTo msgPtr .full s.msg ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        addrOwn ∗
        m.Heap (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost outLen))
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x160#64⌝ ∗
        ∃ₛ rbA : MachineRegs, ∃ₛ smCap pa4 sa4 : Nat,
        ∃ₛ c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8),
          ⌜rbA.sp = sp1 - 544#64 ∧ rbA.x29 = sp1 ∧
            rbA.x19 = sretPtr ∧ rbA.x21 = msgPtr ∧
            rbA.x23 = (sp1 - 544#64) + 0xe8#64 ∧ rbA.x24 = selfPtr ∧
            rbA.x25 = BitVec.ofNat 64 outLen ∧ rbA.x26 = outPtr ∧
            rbA.x27 = BitVec.ofNat 64 smCap ∧
            SimdCalleeSavedPreserved rbM rbA ∧
            c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧
            c4.length = 16 ∧ c5.length = 16 ∧ c6.length = 16 ∧
            pa3 - (mallocPhysCost outLen + maxOverSpqrMsgLen (B.signalMsgNewPhys outLen)) ≤ pa4 ∧
            sa3 - (mallocSlotsCost outLen + maxOverSpqrMsgLen (B.signalMsgNewSlots outLen)) ≤ sa4⌝ ∗
          regsOwn rbA ∗
          StackBelow (sp1 - 544#64) remStack ∗
          ptsToUninit (sp1 - 544#64) 0x30 ∗
          ptsToU64 ((sp1 - 544#64) + 0x30#64) .full (BitVec.ofNat 64 s.state.length) ∗
          ptsTo ((sp1 - 544#64) + 0x38#64) .full
            (leBytes64 stPtr ++ leBytes64 (BitVec.ofNat 64 stCap)) ∗
          ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsToUninit ((sp1 - 544#64) + 0x50#64) 0x98 ∗
          ChainKeyAt ((sp1 - 544#64) + 0xe8#64) .full nextCk ∗
          ptsToUninit ((sp1 - 544#64) + 0x10c#64) 0x74 ∗
          ptsTo ((sp1 - 544#64) + 0x180#64) .full (c3 ++ c4) ∗
          ptsTo ((sp1 - 544#64) + 0x1a0#64) .full (c5 ++ c6) ∗
          ptsTo ((sp1 - 544#64) + 0x1c0#64) .full (c0 ++ c1) ∗
          ptsTo ((sp1 - 544#64) + 0x1e0#64) .full c2 ∗
          ptsToUninit ((sp1 - 544#64) + 0x1f0#64) 0x30 ∗
          SignalMessageBackings m.Block sm serializedAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
          ptsTo msgPtr .full s.msg ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          addrOwn ∗
          m.Heap pa4 sa4) := by
  dsimp only
  let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
  let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
    otr.localIdentityKey otr.remoteIdentityKey s.msg
  have houtBnds := otrEncrypt_outLen_bounds hpt_len
  rcases houtBnds with ⟨_, _, _, hsmMaxReqFn⟩
  have hctLenEq : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
  have hsmMaxReq : ctext.length + s.msg.length + 256 ≤ MAX_MALLOC_REQ := by
    rw [hctLenEq]; exact hsmMaxReqFn hmsg_len
  have hsmPhysLe := le_maxOverSpqrMsgLen (B.signalMsgNewPhys outLen) hmsg_len
  have hsmSlotsLe := le_maxOverSpqrMsgLen (B.signalMsgNewSlots outLen) hmsg_len
  have hsmPhysOk : B.signalMsgNewPhys ctext.length s.msg.length ≤ pa3 - mallocPhysCost outLen := by
    rw [hctLenEq]; dsimp only [outLen] at *; omega
  have hsmSlotsOk : B.signalMsgNewSlots ctext.length s.msg.length ≤ sa3 - mallocSlotsCost outLen := by
    rw [hctLenEq]; dsimp only [outLen] at *; omega
  have hmsgSliceBnd : msgPtr.toNat + s.msg.length ≤ 2 ^ 64 := by omega
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rbM = { rbM with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr,
      x20 := (sp1 - 544#64) + 0x58#64, x21 := msgPtr,
      x22 := BitVec.ofNat 64 s.msg.length,
      x23 := (sp1 - 544#64) + 0xe8#64, x24 := selfPtr,
      x25 := BitVec.ofNat 64 outLen, x27 := remoteAddrPtr,
      x28 := localAddrOptPtr } := by
    cases rbM
    dsimp only [outLen] at hrb_sp hrb_x29 hrb_x19 hrb_x20 hrb_x21 hrb_x22 hrb_x23 hrb_x24 hrb_x25 hrb_x27 hrb_x28 ⊢
    subst_vars; rfl
  rw [hrb_eq]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  have hven108 := hpl.no_veneers otrEncryptCoinsAtom.id 0x108
  have hven15c := hpl.no_veneers otrEncryptCoinsAtom.id 0x15c
  sym_open_inv [KeyPairAt, PublicKeyAt, ChainKeyAt]
  have hb8_u32 := merge_u32_pair (selfPtr + 0xb8#64) otr.senderChainKey.index otr.previousCounter
  refine Reaches.mono_pre (by
    rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by rw [BitVec.add_assoc]; rfl]
    rw [show (selfPtr + 0xb8#64) + 4#64 = selfPtr + 0xbc#64 by rw [BitVec.add_assoc]; rfl] at hb8_u32
    sep_rw [hb8_u32]
    exact Entails.rfl) ?_
  sym_steps to 0x108
  have hsrk_pack : ptsTo ((sp1 - 544#64) + 0x160#64) .full otr.senderRatchetKey.publicKey.bytes.toList ⊢
      PublicKeyAt ((sp1 - 544#64) + 0x160#64) .full otr.senderRatchetKey.publicKey :=
    pure_sepConj_intro_left (by bv_omega) Entails.rfl
  have hkp_pack :
      (ptsTo (selfPtr + 0x18#64) .full otr.senderRatchetKey.publicKey.bytes.toList ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((selfPtr + 0x18#64) + 32#64) .full
          otr.senderRatchetKey.privateKey) ⊢
      KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey := by
    unfold KeyPairAt PublicKeyAt
    exact pure_sepConj_intro_left (by omega)
      (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
  have hck_repack :
      (ptsTo (selfPtr + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) ∗
        ptsTo (selfPtr + 0xb8#64) .full
          (leBytes32 otr.senderChainKey.index ++ leBytes32 otr.previousCounter)) ⊢
      (ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter) := by
    have hs := hb8_u32.symm
    rw [show (selfPtr + 0xb8#64) + 4#64 = selfPtr + 0xbc#64 by rw [BitVec.add_assoc]; rfl] at hs
    rw [hs]
    unfold ChainKeyAt
    rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
    exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl)
  have hstackArgs :
      (ptsTo (sp1 - 544#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsTo ((sp1 - 544#64) + 0x10#64) .full
          (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)) ∗
        ptsTo ((sp1 - 544#64) + 0x20#64) .full
          (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length))) =
      ptsTo (sp1 - 544#64) .full
        (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 ctext.length) ++
          leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64) ++
          leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) := by
    rw [hctLenEq]
    have h1 := ptsTo_append (addr := sp1 - 544#64) (dq := .full)
      (bs1 := leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen))
      (bs2 := leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)) (by simp)
    rw [show (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)).length = 16 by simp] at h1
    have h2 := ptsTo_append (addr := sp1 - 544#64) (dq := .full)
      (bs1 := (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ++
        (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)))
      (bs2 := leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) (by simp)
    rw [show ((leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ++
      (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64))).length = 32 by simp] at h2
    simp only [List.append_assoc] at h1 h2 ⊢
    rw [← sepConj_assoc, ← h1, ← h2]
  refine Reaches.mono_pre (by
    rw [leBytes128_readSlice_pair_32 (List.Vector.toList_length otr.senderRatchetKey.publicKey.bytes),
      show sp1 - 0xc0#64 = (sp1 - 544#64) + 0x160#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
      show (sp1 - 544#64) + BitVec.ofNat 64 (88 + 32) = (sp1 - 544#64) + 0x78#64 from rfl]
    sep_rw [hsrk_pack, hkp_pack, hck_repack, hstackArgs]
    exact Entails.rfl) ?_
  sym_call (hext.signal_message_new_ok
    ((sp1 - 544#64) + 0x78#64) localAddrOptPtr remoteAddrPtr ((sp1 - 544#64) + 0x160#64)
    outPtr (selfPtr + 0x58#64) (selfPtr + 0x78#64) msgPtr ((sp1 - 544#64) + 0xe8#64)
    .full .full .full .full .full .full
    otr.sessionVersion mks.macKey addrOwn serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
    ctext s.msg otr.localIdentityKey otr.remoteIdentityKey
    (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost outLen) haddr)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rbM) hcs
  sym_open_inv as ⟨pa4, sa4⟩
  sym_bind_regs rbSm
  dsimp only [SignalMessageResultOwn]
  refine reaches_unpack_signalMessage m.Block ((sp1 - 544#64) + 0xe8#64) sm serializedAddrs
    (by sep_frame; exact Entails.rfl) ?_
  intro smCap c0 c1 c2 c3 c4 c5 c6 hsmCapLt hc0 hc1 hc2 hc3 hc4 hc5 hc6
  refine reclaim_aes_sret_56 ((sp1 - 544#64) + 0xb0#64) (BitVec.ofNat 64 outLen)
    (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) (by simp)
    (by
      rw [show ((sp1 - 544#64) + 0xb0#64) + 24#64 = (sp1 - 544#64) + 0xc8#64 by
        rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x128
  sym_branch hbr
  · rw [cmn1_ne_zero_of_lt_pow63 hsmCapLt] at hbr; cases hbr
  sym_steps to 0x15c
  sym_bind_regs rbPreCk
  refine reclaim_sm_sret_120 ((sp1 - 544#64) + 0xe8#64) (BitVec.ofNat 64 smCap)
    c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
    (by sep_frame; exact Entails.rfl) ?_
  sym_call (hext.ck_next_chain_key_ok
    (selfPtr + 0x98#64) ((sp1 - 544#64) + 0xe8#64) .full otr.senderChainKey pa4 sa4)
  have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
  sym_bind_regs rbA
  refine reaches_forget_ptsTo (sp1 - 544#64) 0x30 (by sep_frame; exact Entails.rfl) (by simp) ?_
  sym_open_inv [PublicKeyAt]
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x160#64) 32 (by sep_frame; exact Entails.rfl)
    (List.Vector.toList_length otr.senderRatchetKey.publicKey.bytes) ?_
  refine reaches_merge_uninit ((sp1 - 544#64) + 0x10c#64) 84 32 (by decide)
    (by
      rw [show ((sp1 - 544#64) + 0x10c#64) + 84#64 = (sp1 - 544#64) + 0x160#64 by
        rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
  refine reclaim_mid_50_e8 ((sp1 - 544#64) + 0x50#64) remoteAddrPtr
    (keyToBytes32 mks.cipherKey) (keyToBytes32 mks.macKey) (blockToBytesLE mks.iv) mks.counter
    (leBytes128 (word128OfBytesLE c0 0) ++ leBytes128 (word128OfBytesLE c1 0))
    (leBytes128 (word128OfBytesLE c2 0))
    (keyToBytes32_len mks.cipherKey) (keyToBytes32_len mks.macKey) (blockToBytesLE_len mks.iv)
    (by simp) (by simp)
    (by
      rw [show ((sp1 - 544#64) + 0xb0#64) + 32#64 = (sp1 - 544#64) + 0xd0#64 by
            rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0xd0#64) + 16#64 = (sp1 - 544#64) + 0xe0#64 by
            rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x08#64 = (sp1 - 544#64) + 0x58#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x28#64 = (sp1 - 544#64) + 0x78#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x48#64 = (sp1 - 544#64) + 0x98#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x58#64 = (sp1 - 544#64) + 0xa8#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x5c#64 = (sp1 - 544#64) + 0xac#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x60#64 = (sp1 - 544#64) + 0xb0#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x80#64 = (sp1 - 544#64) + 0xd0#64 by rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x90#64 = (sp1 - 544#64) + 0xe0#64 by rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  have h30_split :
      ptsTo ((sp1 - 544#64) + 0x30#64) .full
        (leBytes64 (BitVec.ofNat 64 s.state.length) ++ leBytes64 stPtr) =
      (ptsToU64 ((sp1 - 544#64) + 0x30#64) .full (BitVec.ofNat 64 s.state.length) ∗
        ptsToU64 ((sp1 - 544#64) + 0x38#64) .full stPtr) := by
    have h := ptsTo_append (addr := (sp1 - 544#64) + 0x30#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 s.state.length)) (bs2 := leBytes64 stPtr) (by simp)
    rwa [show (leBytes64 (BitVec.ofNat 64 s.state.length)).length = 8 by simp,
      show ((sp1 - 544#64) + 0x30#64) + 8#64 = (sp1 - 544#64) + 0x38#64 by rw [BitVec.add_assoc]; rfl] at h
  have h38_m := merge_u64_pair ((sp1 - 544#64) + 0x38#64) stPtr (BitVec.ofNat 64 stCap)
  rw [show ((sp1 - 544#64) + 0x38#64) + 8#64 = (sp1 - 544#64) + 0x40#64 by rw [BitVec.add_assoc]; rfl] at h38_m
  have hpa4_le : pa3 - (mallocPhysCost outLen + maxOverSpqrMsgLen (B.signalMsgNewPhys outLen)) ≤ pa4 := by
    rw [ctext_length_eq_outLen] at *; dsimp only [outLen] at *; omega
  have hsa4_le : sa3 - (mallocSlotsCost outLen + maxOverSpqrMsgLen (B.signalMsgNewSlots outLen)) ≤ sa4 := by
    rw [ctext_length_eq_outLen] at *; dsimp only [outLen] at *; omega
  refine Entails.trans ?_ (sepExists_intro _ rbA)
  refine Entails.trans ?_ (sepExists_intro _ smCap)
  refine Entails.trans ?_ (sepExists_intro _ pa4)
  refine Entails.trans ?_ (sepExists_intro _ sa4)
  refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1)
  refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ c3)
  refine Entails.trans ?_ (sepExists_intro _ c4)
  refine Entails.trans ?_ (sepExists_intro _ c5)
  refine Entails.trans ?_ (sepExists_intro _ c6)
  rw [leBytes128_word128_exact hc0, leBytes128_word128_exact hc1,
    leBytes128_word128_exact hc2, leBytes128_word128_exact hc3, leBytes128_word128_exact hc4,
    leBytes128_word128_exact hc5, leBytes128_word128_exact hc6,
    show (((((sp1 - 544#64) + 200#64) + 184#64) + 32#64) + 32#64 + 32#64 + 16#64) =
      (sp1 - 544#64) + 0x1f0#64 by simp only [BitVec.add_assoc]; rfl,
    show (((((sp1 - 544#64) + 200#64) + 184#64) + 32#64) + 32#64 + 32#64) =
      (sp1 - 544#64) + 0x1e0#64 by simp only [BitVec.add_assoc]; rfl,
    show ((((sp1 - 544#64) + 200#64) + 184#64) + 32#64 + 32#64) =
      (sp1 - 544#64) + 0x1c0#64 by simp only [BitVec.add_assoc]; rfl,
    show (((sp1 - 544#64) + 200#64) + 184#64 + 32#64) =
      (sp1 - 544#64) + 0x1a0#64 by simp only [BitVec.add_assoc]; rfl,
    show ((sp1 - 544#64) + 200#64) + 184#64 =
      (sp1 - 544#64) + 0x180#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [h30_split, h38_m]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [← hrb_eq]; exact simdCalleeSavedPreserved_finish rbA hsimd2,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hpa4_le, hsa4_le⟩ ?_
  sep_cancel

/-- Composed `0x054..0x160` step (`otr_encrypt_ok_partA1` + `otr_encrypt_ok_partA2`). -/
theorem otr_encrypt_ok_partA
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (rb : MachineRegs)
    (sp1 sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr stPtr : BitVec 64)
    (dqPt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (s : Send) (pqrKey : Salt)
    (stCap pa1 sa1 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0)
    (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_ckmk : B.ckMessageKeysStack ≤ remStack)
    (hrem_mkg : B.mkgGenerateKeysStack ≤ remStack)
    (hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤ remStack)
    (hrem_sm : B.signalMsgNewStack ≤ remStack)
    (hrem_nextck : B.ckNextChainKeyStack ≤ remStack)
    (hrb_sp : rb.sp = sp1 - 544#64)
    (hrb_x29 : rb.x29 = sp1)
    (hrb_x8 : rb.x8 = BitVec.ofNat 64 stCap)
    (hrb_x19 : rb.x19 = sretPtr)
    (hrb_x23 : rb.x23 = (sp1 - 544#64) + 0xe8#64)
    (hrb_x24 : rb.x24 = selfPtr)
    (hrb_x25 : rb.x25 = BitVec.ofNat 64 ptext.length)
    (hrb_x26 : rb.x26 = ptPtr)
    (hrb_x27 : rb.x27 = remoteAddrPtr)
    (hrb_x28 : rb.x28 = localAddrOptPtr)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64)
    (hpt_len : ptext.length < 2 ^ 30)
    (hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hskey : s.key = pqrKey.map List.Vector.toList)
    (hmsg_len : s.msg.length ≤ 64)
    (hpa1 : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa1)
    (hsa1 : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa1)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) :
    let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
    let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
      otr.localIdentityKey otr.remoteIdentityKey s.msg
    let nextCk : ChainKey :=
      ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed),
       otr.senderChainKey.index + 1⟩
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x054#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit (sp1 - 544#64) 0x50 ∗
        ptsToU64 ((sp1 - 544#64) + 0x50#64) .full remoteAddrPtr ∗
        ptsToUninit ((sp1 - 544#64) + 0x58#64) 0x90 ∗
        ptsToU64 ((sp1 - 544#64) + 0xe8#64) .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0xf0#64) .full stPtr ∗
        ptsToU64 ((sp1 - 544#64) + 0xf8#64) .full (BitVec.ofNat 64 s.state.length) ∗
        RustVecU8Own m.Block ((sp1 - 544#64) + 0x100#64) .full s.msg ∗
        OptVecU8Own m.Block ((sp1 - 544#64) + 0x118#64) .full s.key ∗
        ptsToUninit ((sp1 - 544#64) + 0x130#64) 0xf0 ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗
        AesHwStorageInv pl ∗
        m.Heap pa1 sa1)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x160#64⌝ ∗
        ∃ₛ rbA : MachineRegs, ∃ₛ outPtr msgPtr : BitVec 64, ∃ₛ msgCap smCap pa5 sa5 : Nat,
        ∃ₛ c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8),
          ⌜rbA.sp = sp1 - 544#64 ∧ rbA.x29 = sp1 ∧
            rbA.x19 = sretPtr ∧ rbA.x21 = msgPtr ∧
            rbA.x23 = (sp1 - 544#64) + 0xe8#64 ∧ rbA.x24 = selfPtr ∧
            rbA.x25 = BitVec.ofNat 64 outLen ∧ rbA.x26 = outPtr ∧
            rbA.x27 = BitVec.ofNat 64 smCap ∧
            SimdCalleeSavedPreserved rb rbA ∧
            outPtr ≠ 0#64 ∧ msgPtr ≠ 0#64 ∧
            s.msg.length ≤ msgCap ∧ msgCap < 2 ^ 63 ∧ msgPtr.toNat + msgCap ≤ 2 ^ 64 ∧
            c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧
            c4.length = 16 ∧ c5.length = 16 ∧ c6.length = 16 ∧
            pa1 - (mallocPhysCost 32 + mallocPhysCost outLen +
              maxOverSpqrMsgLen (B.signalMsgNewPhys outLen)) ≤ pa5 ∧
            sa1 - (mallocSlotsCost 32 + mallocSlotsCost outLen +
              maxOverSpqrMsgLen (B.signalMsgNewSlots outLen)) ≤ sa5⌝ ∗
          regsOwn rbA ∗
          StackBelow (sp1 - 544#64) remStack ∗
          ptsToUninit (sp1 - 544#64) 0x30 ∗
          ptsToU64 ((sp1 - 544#64) + 0x30#64) .full (BitVec.ofNat 64 s.state.length) ∗
          ptsTo ((sp1 - 544#64) + 0x38#64) .full
            (leBytes64 stPtr ++ leBytes64 (BitVec.ofNat 64 stCap)) ∗
          ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsToUninit ((sp1 - 544#64) + 0x50#64) 0x98 ∗
          ChainKeyAt ((sp1 - 544#64) + 0xe8#64) .full nextCk ∗
          ptsToUninit ((sp1 - 544#64) + 0x10c#64) 0x74 ∗
          ptsTo ((sp1 - 544#64) + 0x180#64) .full (c3 ++ c4) ∗
          ptsTo ((sp1 - 544#64) + 0x1a0#64) .full (c5 ++ c6) ∗
          ptsTo ((sp1 - 544#64) + 0x1c0#64) .full (c0 ++ c1) ∗
          ptsTo ((sp1 - 544#64) + 0x1e0#64) .full c2 ∗
          ptsToUninit ((sp1 - 544#64) + 0x1f0#64) 0x30 ∗
          SignalMessageBackings m.Block sm serializedAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
          ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo ptPtr dqPt ptext ∗
          addrOwn ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
          m.Heap pa5 sa5) := by
  dsimp only
  let outLen := (ptext.length / 16 + 1) * 16
  refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
    (otr_encrypt_ok_partA1 hpl hctx hext rb sp1 sretPtr selfPtr ptPtr localAddrOptPtr
      remoteAddrPtr stPtr dqPt otr ptext s pqrKey stCap pa1 sa1 remStack
      hsp1_al hsp1_bnd hrem_ckmk hrem_mkg hrem_aes
      hrb_sp hrb_x29 hrb_x8 hrb_x19 hrb_x23 hrb_x24 hrb_x25 hrb_x26 hrb_x27 hrb_x28
      hpt_bnd hpt_len hskey (by omega) (by omega))
    fun pc1 => ?_
  sym_open_inv as ⟨rbM, outPtr, msgPtr, msgCap, pa3, sa3⟩
  subst ‹pc1 = _›
  have hsimdM : SimdCalleeSavedPreserved rb rbM := ‹_›
  refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
    (otr_encrypt_ok_partA2 hpl hctx hext rbM sp1 sretPtr selfPtr localAddrOptPtr
      remoteAddrPtr outPtr msgPtr stPtr otr ptext addrOwn serializedAddrs s pqrKey
      stCap msgCap pa3 sa3 remStack
      hsp1_al hsp1_bnd hrem_sm hrem_nextck
      ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      hself_bnd hpt_len hidx hmsg_len ‹_› (by omega) ‹_› (by omega) (by omega) (by omega)
      (by omega) (by omega) haddr)
    fun pc2 => ?_
  sym_open_inv as ⟨rbA, smCap, pa4, sa4, c0, c1, c2, c3, c4, c5, c6⟩
  subst ‹pc2 = _›
  have hsimdA : SimdCalleeSavedPreserved rbM rbA := ‹_›
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  have hpa_fin : pa1 - (mallocPhysCost 32 + mallocPhysCost outLen +
      maxOverSpqrMsgLen (B.signalMsgNewPhys outLen)) ≤ pa4 := by
    dsimp only [outLen]; omega
  have hsa_fin : sa1 - (mallocSlotsCost 32 + mallocSlotsCost outLen +
      maxOverSpqrMsgLen (B.signalMsgNewSlots outLen)) ≤ sa4 := by
    dsimp only [outLen]; omega
  refine Entails.trans ?_ (sepExists_intro _ rbA)
  refine Entails.trans ?_ (sepExists_intro _ outPtr)
  refine Entails.trans ?_ (sepExists_intro _ msgPtr)
  refine Entails.trans ?_ (sepExists_intro _ msgCap)
  refine Entails.trans ?_ (sepExists_intro _ smCap)
  refine Entails.trans ?_ (sepExists_intro _ pa4)
  refine Entails.trans ?_ (sepExists_intro _ sa4)
  refine Entails.trans ?_ (sepExists_intro _ c0)
  refine Entails.trans ?_ (sepExists_intro _ c1)
  refine Entails.trans ?_ (sepExists_intro _ c2)
  refine Entails.trans ?_ (sepExists_intro _ c3)
  refine Entails.trans ?_ (sepExists_intro _ c4)
  refine Entails.trans ?_ (sepExists_intro _ c5)
  refine Entails.trans ?_ (sepExists_intro _ c6)
  refine pure_sepConj_intro_left
    ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      simdCalleeSavedPreserved_trans hsimdM hsimdA,
      ‹_›, ‹_›,
      by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hpa_fin, hsa_fin⟩ ?_
  sep_cancel

end LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA2
