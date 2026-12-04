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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA2

/-!
# Success Path Part B (`0x160..0x350`) & Full `Ok(s)` Composition (`Cli.SpqrSendEncryptOkB`)

Proves the state-update and temporary-buffer deallocation tail (`0x160..0x1e8 -> 0x344..0x350`) of
`otrEncryptCoinsAtom` and composes it with `otr_encrypt_ok_partA` into `otr_encrypt_ok_step` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkB

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  CodeAtomLoaded StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append pure_sepConj_intro_left sepExists_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey MessageKeyGenerator SignalMessage OutgoingTripleRatchet aesCbcEncrypt
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (Send MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own OptVecU8Own KeyPairAt IdentityKeyAt ChainKeyAt
  OutgoingTripleRatchetOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  otrEncryptCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  OtrValidAddrs CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  maxOverSpqrMsgLen otrEncrypt_outLen_bounds ofNat64_eq_zero_iff
  keyToBytes32_len ctext_length_eq_outLen
  SimdCalleeSavedPreserved simdCalleeSavedPreserved_refl simdCalleeSavedPreserved_trans
  simdCalleeSavedPreserved_step simdCalleeSavedPreserved_finish
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_block_no_refund_ok reaches_forget_ptsTo reaches_forget_vec_data
  VecU8TailOwn SignalMessageBackings signalMessageOwn_of_chunks
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1 (
  reaches_trans_ctx_frame leBytes128_word128_exact leBytes128_pair_32 merge_u64_pair
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA2 (
  otr_encrypt_ok_partA
)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
attribute [local irreducible]
  SimdCalleeSavedPreserved maxOverSpqrMsgLen ChainKey.messageKeys
  MessageKeyGenerator.generateKeys aesCbcEncrypt SignalMessage.new

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem leBytes128_append_left {a b : List (BitVec 8)} (ha : a.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha]), List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem leBytes128_append_right {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb]),
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    ha, Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]

/-- Shared tail (`0x188..0x1e8 -> 0x344..0x350`) after old `otr.pqrState` buffer deallocation. -/
private theorem otr_encrypt_ok_after_old_dealloc
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (rbOrig rb : MachineRegs)
    (sp1 sretPtr selfPtr outPtr msgPtr stPtr oldPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (nextCk : ChainKey)
    (pad7_otr : List (BitVec 8))
    (sm : SignalMessage) (serializedAddrs : Option (List (BitVec 8)))
    (ctext : List (BitVec 8)) (s : Send)
    (outLen msgCap smCap stCap oldCap pa5 sa5 remStack : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (hsp1_al : sp1.toNat % 16 = 0)
    (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_free : m.freeStackNeed ≤ remStack)
    (hrb_sp : rb.sp = sp1 - 544#64)
    (hrb_x29 : rb.x29 = sp1)
    (hrb_x19 : rb.x19 = sretPtr)
    (hrb_x21 : rb.x21 = msgPtr)
    (hrb_x24 : rb.x24 = selfPtr)
    (hrb_x25 : rb.x25 = BitVec.ofNat 64 outLen)
    (hrb_x26 : rb.x26 = outPtr)
    (hrb_x27 : rb.x27 = BitVec.ofNat 64 smCap)
    (_hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpad7 : pad7_otr.length = 7)
    (hout_pos : 0 < outLen)
    (hout_lt63 : outLen < 2 ^ 63)
    (hout_ne : outPtr ≠ 0#64)
    (hct_len : ctext.length = outLen)
    (hmsg_ne : msgPtr ≠ 0#64)
    (hmsg_le : s.msg.length ≤ msgCap)
    (_hmsg_lt63 : msgCap < 2 ^ 63)
    (hst_le : s.state.length ≤ stCap)
    (hst_lt63 : stCap < 2 ^ 63)
    (hst_ne : stPtr ≠ 0#64)
    (hst_bnd : stPtr.toNat + stCap ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16) (hc3 : c3.length = 16)
    (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 16)
    (hsimd0 : SimdCalleeSavedPreserved rbOrig rb) :
    let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
      { otr with senderChainKey := nextCk, pqrState := s.state }
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x188#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit (sp1 - 544#64) 0x30 ∗
        ptsToU64 ((sp1 - 544#64) + 0x30#64) .full (BitVec.ofNat 64 s.state.length) ∗
        ptsTo ((sp1 - 544#64) + 0x38#64) .full
          (leBytes64 stPtr ++ leBytes64 (BitVec.ofNat 64 stCap)) ∗
        ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
        ptsToUninit ((sp1 - 544#64) + 0x50#64) 0x98 ∗
        ptsTo ((sp1 - 544#64) + 0xe8#64) .full (keyToBytes32 nextCk.key) ∗
        ptsToU32 ((sp1 - 544#64) + 0x108#64) .full nextCk.index ∗
        ptsToUninit ((sp1 - 544#64) + 0x10c#64) 0x74 ∗
        ptsTo ((sp1 - 544#64) + 0x180#64) .full (c3 ++ c4) ∗
        ptsTo ((sp1 - 544#64) + 0x1a0#64) .full (c5 ++ c6) ∗
        ptsTo ((sp1 - 544#64) + 0x1c0#64) .full (c0 ++ c1) ∗
        ptsTo ((sp1 - 544#64) + 0x1e0#64) .full c2 ∗
        ptsToUninit ((sp1 - 544#64) + 0x1f0#64) 0x30 ∗
        ptsToUninit sretPtr 120 ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 otr.pqrState.length) ∗
        (if stCap = 0 then emp
         else ptsTo stPtr .full s.state ∗
           ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
           m.Block stPtr stCap) ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo (selfPtr + 0xc1#64) .full pad7_otr ∗
        SignalMessageBackings m.Block sm serializedAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
        ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
        ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
        m.Heap pa5 sa5)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64⌝ ∗
        ∃ₛ rb2 : MachineRegs,
          ⌜rb2.sp = sp1 ∧ SimdCalleeSavedPreserved rbOrig rb2⌝ ∗
          regsOwn rb2 ∗
          StackBelow sp1 (remStack + 544) ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, serializedAddrs)) ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr' ∗
          m.Heap pa5 sa5) := by
  dsimp only
  let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr with senderChainKey := nextCk, pqrState := s.state }
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rb = { rb with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x21 := msgPtr,
      x24 := selfPtr, x25 := BitVec.ofNat 64 outLen, x26 := outPtr,
      x27 := BitVec.ofNat 64 smCap } := by
    cases rb
    dsimp only at hrb_sp hrb_x29 hrb_x19 hrb_x21 hrb_x24 hrb_x25 hrb_x26 hrb_x27 ⊢
    subst_vars; rfl
  rw [hrb_eq]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  have hven1d8 := hpl.no_veneers otrEncryptCoinsAtom.id 0x1d8
  have hven348 := hpl.no_veneers otrEncryptCoinsAtom.id 0x348
  refine Reaches.mono_pre (by
    sep_rw [merge_u64_pair selfPtr (BitVec.ofNat 64 oldCap) oldPtr]
    exact Entails.rfl) ?_
  sym_steps to 0x1c8
  have hself_split :
      ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 stCap) ++ leBytes64 stPtr) =
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 (selfPtr + 8#64) .full stPtr) := by
    have h := ptsTo_append (addr := selfPtr) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 stCap)) (bs2 := leBytes64 stPtr) (by simp)
    rwa [show (leBytes64 (BitVec.ofNat 64 stCap)).length = 8 by simp] at h
  have hstVec :
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 (selfPtr + 8#64) .full stPtr ∗
        ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 s.state.length) ∗
        (if stCap = 0 then emp
         else ptsTo stPtr .full s.state ∗
           ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
           m.Block stPtr stCap)) ⊢
      RustVecU8Own m.Block selfPtr .full s.state := by
    unfold RustVecU8Own
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ stCap)
    refine Entails.trans ?_ (sepExists_intro _ stPtr)
    exact pure_sepConj_intro_left ⟨by omega, hst_le, hst_lt63, hst_ne, hst_bnd⟩ Entails.rfl
  have hotrPack :
      (RustVecU8Own m.Block selfPtr .full s.state ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo (selfPtr + 0xc1#64) .full pad7_otr) ⊢
      OutgoingTripleRatchetOwn m.Block selfPtr .full otr' := by
    unfold OutgoingTripleRatchetOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7_otr)
    exact pure_sepConj_intro_left ⟨hself_bnd, hpad7⟩ Entails.rfl
  have hsmPack := signalMessageOwn_of_chunks m.Block sretPtr sm serializedAddrs
    smCap c0 c1 c2 c3 c4 c5 c6 hsret_bnd hc3 hc4
  refine Reaches.mono_pre (by
    rw [leBytes128_append_left hc0, leBytes128_append_right hc0 hc1,
      leBytes128_word128_exact hc2,
      leBytes128_append_left hc3, leBytes128_append_right hc3 hc4,
      leBytes128_append_left hc5, leBytes128_append_right hc5 hc6]
    sep_rw [hself_split, hstVec, hotrPack, hsmPack]
    exact Entails.rfl) ?_
  sym_bind_regs rbPreFree
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0xe8#64) 32
    (by sep_frame; exact Entails.rfl) (keyToBytes32_len nextCk.key) ?_
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x180#64) 32
    (by sep_frame; exact Entails.rfl) (by simp [hc3, hc4]) ?_
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x1a0#64) 32
    (by sep_frame; exact Entails.rfl) (by simp [hc5, hc6]) ?_
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x1c0#64) 32
    (by sep_frame; exact Entails.rfl) (by simp [hc0, hc1]) ?_
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x1e0#64) 16
    (by sep_frame; exact Entails.rfl) hc2 ?_
  sym_branch hbr
  · exfalso
    have h0 := (ofNat64_eq_zero_iff (by omega : outLen < 2 ^ 64)).mp hbr
    omega
  sym_steps to 0x1d8
  refine reaches_forget_ptsTo outPtr outLen (by sep_frame; exact Entails.rfl) hct_len ?_
  sym_call (dealloc_block_no_refund_ok m hext.runtime hrctx hmctx outPtr outLen pa5 sa5)
  have hsimd1 := simdCalleeSavedPreserved_step hsimd0 hcs
  sym_steps to 0x1e0
  sym_branch hbrMsg
  · -- `msgCap == 0`: jump directly to `0x34c`
    sym_steps to 0x350
    sym_stack_free
    sym_bind_regs rb2
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb2)
    dsimp only [SignalMessageResultOwn]
    refine pure_sepConj_intro_left ⟨rfl, simdCalleeSavedPreserved_finish rb2 hsimd1⟩ ?_
    sep_cancel
  · -- `msgCap != 0`: deallocate `msgPtr` at `0x344..0x348`
    have hmsgCapNe : msgCap ≠ 0 := by
      intro h0; subst h0; cases hbrMsg
    sym_steps to 0x348
    refine Reaches.mono_pre (by
      simp only [VecU8TailOwn, hmsgCapNe, ↓reduceIte]
      exact Entails.rfl) ?_
    refine reaches_forget_vec_data msgPtr msgCap s.msg hmsg_le (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_block_no_refund_ok m hext.runtime hrctx hmctx msgPtr msgCap pa5 sa5)
    have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
    sym_steps to 0x350
    sym_stack_free
    sym_bind_regs rb2
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb2)
    dsimp only [SignalMessageResultOwn]
    refine pure_sepConj_intro_left ⟨rfl, simdCalleeSavedPreserved_finish rb2 hsimd2⟩ ?_
    sep_cancel

/-- Steps `0x160..0x350` on the `Ok(s)` branch (`ChainKey` write-back, old `pqrState` dealloc,
`SignalMessage` & `s.state` write-back, temporary `ctext`/`s.msg` deallocs, and scratch-frame free). -/
private theorem otr_encrypt_ok_partB
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (rb : MachineRegs)
    (sp1 sretPtr selfPtr outPtr msgPtr stPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (nextCk : ChainKey)
    (pad7_otr : List (BitVec 8))
    (sm : SignalMessage) (serializedAddrs : Option (List (BitVec 8)))
    (ctext : List (BitVec 8)) (s : Send)
    (outLen msgCap smCap stCap pa5 sa5 remStack : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (hsp1_al : sp1.toNat % 16 = 0)
    (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_free : m.freeStackNeed ≤ remStack)
    (hrb_sp : rb.sp = sp1 - 544#64)
    (hrb_x29 : rb.x29 = sp1)
    (hrb_x19 : rb.x19 = sretPtr)
    (hrb_x21 : rb.x21 = msgPtr)
    (hrb_x23 : rb.x23 = (sp1 - 544#64) + 0xe8#64)
    (hrb_x24 : rb.x24 = selfPtr)
    (hrb_x25 : rb.x25 = BitVec.ofNat 64 outLen)
    (hrb_x26 : rb.x26 = outPtr)
    (hrb_x27 : rb.x27 = BitVec.ofNat 64 smCap)
    (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpad7 : pad7_otr.length = 7)
    (hout_pos : 0 < outLen)
    (hout_lt63 : outLen < 2 ^ 63)
    (hout_ne : outPtr ≠ 0#64)
    (hct_len : ctext.length = outLen)
    (hmsg_ne : msgPtr ≠ 0#64)
    (hmsg_le : s.msg.length ≤ msgCap)
    (hmsg_lt63 : msgCap < 2 ^ 63)
    (hst_le : s.state.length ≤ stCap)
    (hst_lt63 : stCap < 2 ^ 63)
    (hst_ne : stPtr ≠ 0#64)
    (hst_bnd : stPtr.toNat + stCap ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16) (hc3 : c3.length = 16)
    (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 16) :
    let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
      { otr with senderChainKey := nextCk, pqrState := s.state }
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x160#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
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
        ptsToUninit sretPtr 120 ∗
        RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
        (if stCap = 0 then emp
         else ptsTo stPtr .full s.state ∗
           ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
           m.Block stPtr stCap) ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo (selfPtr + 0xc1#64) .full pad7_otr ∗
        SignalMessageBackings m.Block sm serializedAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
        ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
        ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
        m.Heap pa5 sa5)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64⌝ ∗
        ∃ₛ rb2 : MachineRegs,
          ⌜rb2.sp = sp1 ∧ SimdCalleeSavedPreserved rb rb2⌝ ∗
          regsOwn rb2 ∗
          StackBelow sp1 (remStack + 544) ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, serializedAddrs)) ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr' ∗
          m.Heap pa5 sa5) := by
  dsimp only
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rb = { rb with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x21 := msgPtr,
      x23 := (sp1 - 544#64) + 0xe8#64, x24 := selfPtr,
      x25 := BitVec.ofNat 64 outLen, x26 := outPtr,
      x27 := BitVec.ofNat 64 smCap } := by
    cases rb
    dsimp only at hrb_sp hrb_x29 hrb_x19 hrb_x21 hrb_x23 hrb_x24 hrb_x25 hrb_x26 hrb_x27 ⊢
    subst_vars; rfl
  conv in regsOwn rb => rw [hrb_eq]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  have hven184 := hpl.no_veneers otrEncryptCoinsAtom.id 0x184
  sym_open_inv [ChainKeyAt, RustVecU8Own] as ⟨oldCap, oldPtr⟩
  have holdLe : otr.pqrState.length ≤ oldCap := by omega
  have holdLt63 : oldCap < 2 ^ 63 := by omega
  have holdNe : oldPtr ≠ 0#64 := ‹_›
  have holdKey32 : (keyToBytes32 otr.senderChainKey.key).length = 32 :=
    keyToBytes32_len otr.senderChainKey.key
  have hnextKey32 : (keyToBytes32 nextCk.key).length = 32 := keyToBytes32_len nextCk.key
  have hck98_split :
      ptsTo (selfPtr + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) =
      (ptsTo (selfPtr + 0x98#64) .full ((keyToBytes32 otr.senderChainKey.key).take 16) ∗
        ptsTo (selfPtr + 0xa8#64) .full ((keyToBytes32 otr.senderChainKey.key).drop 16)) := by
    conv_lhs => rw [← List.take_append_drop 16 (keyToBytes32 otr.senderChainKey.key)]
    have h := ptsTo_append (addr := selfPtr + 0x98#64) (dq := .full)
      (bs1 := (keyToBytes32 otr.senderChainKey.key).take 16)
      (bs2 := (keyToBytes32 otr.senderChainKey.key).drop 16) (by simp [holdKey32])
    rwa [show ((keyToBytes32 otr.senderChainKey.key).take 16).length = 16 by simp [holdKey32],
      show (selfPtr + 0x98#64) + 16#64 = selfPtr + 0xa8#64 by bv_omega] at h
  refine Reaches.mono_pre (by
    simp only [↓reduceIte]
    rw [show ((sp1 - 544#64) + 0xe8#64) + 0x20#64 = (sp1 - 544#64) + 0x108#64 by bv_omega,
      show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by bv_omega]
    sep_rw [hck98_split]
    exact Entails.rfl) ?_
  sym_steps to 0x178
  have hw_lo : Carbon.Pure.writeSlice ((keyToBytes32 otr.senderChainKey.key).take 16) 0
      (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)) =
      leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0) := by
    simp [Carbon.Pure.writeSlice]
  have hw_hi : Carbon.Pure.writeSlice ((keyToBytes32 otr.senderChainKey.key).drop 16) 0
      (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) =
      leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16) := by
    simp [Carbon.Pure.writeSlice, holdKey32]
  have hnextCkPack :
      (ptsTo (selfPtr + 0x98#64) .full
          (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)) ∗
        ptsTo (selfPtr + 0xa8#64) .full
          (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) ∗
        ptsToU32 (selfPtr + 0xb8#64) .full nextCk.index) ⊢
      ChainKeyAt (selfPtr + 0x98#64) .full nextCk := by
    have hm := ptsTo_append (addr := selfPtr + 0x98#64) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0))
      (bs2 := leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) (by simp)
    rw [show (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)).length = 16 by simp,
      show (selfPtr + 0x98#64) + 16#64 = selfPtr + 0xa8#64 by bv_omega,
      leBytes128_pair_32 hnextKey32] at hm
    sep_rw [hm.symm]
    unfold ChainKeyAt
    rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by bv_omega]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  refine Reaches.mono_pre (by rw [hw_lo, hw_hi]; sep_rw [hnextCkPack]; exact Entails.rfl) ?_
  sym_branch hbrOld
  · -- `oldCap == 0`: skip `__rust_dealloc`
    sym_bind_regs rbJ
    refine Reaches.mono_pre ?_
      (otr_encrypt_ok_after_old_dealloc hpl hctx hmctx hrctx hext rb rbJ
        sp1 sretPtr selfPtr outPtr msgPtr stPtr oldPtr otr nextCk pad7_otr
        sm serializedAddrs ctext s outLen msgCap smCap stCap oldCap pa5 sa5 remStack
        c0 c1 c2 c3 c4 c5 c6
        hsp1_al hsp1_bnd hrem_free rfl rfl rfl rfl rfl rfl rfl rfl
        hsret_al hsret_bnd hself_al hself_bnd hpad7
        hout_pos hout_lt63 hout_ne hct_len hmsg_ne hmsg_le hmsg_lt63
        hst_le hst_lt63 hst_ne hst_bnd hc0 hc1 hc2 hc3 hc4 hc5 hc6
        (simdCalleeSavedPreserved_finish rbJ (simdCalleeSavedPreserved_refl rb)))
    sep_cancel
  · -- `oldCap != 0`: call `__rust_dealloc(oldPtr, oldCap, 1)`
    have holdCapNe : oldCap ≠ 0 := by
      intro h0; subst h0; cases hbrOld
    sym_steps to 0x184
    refine Reaches.mono_pre (by
      simp only [holdCapNe, ↓reduceIte]
      exact Entails.rfl) ?_
    refine reaches_forget_vec_data oldPtr oldCap otr.pqrState holdLe (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_block_no_refund_ok m hext.runtime hrctx hmctx oldPtr oldCap pa5 sa5)
    have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb) hcs
    sym_bind_regs rbJ
    refine Reaches.mono_pre ?_
      (otr_encrypt_ok_after_old_dealloc hpl hctx hmctx hrctx hext rb rbJ
        sp1 sretPtr selfPtr outPtr msgPtr stPtr oldPtr otr nextCk pad7_otr
        sm serializedAddrs ctext s outLen msgCap smCap stCap oldCap pa5 sa5 remStack
        c0 c1 c2 c3 c4 c5 c6
        hsp1_al hsp1_bnd hrem_free rfl rfl rfl rfl rfl rfl rfl rfl
        hsret_al hsret_bnd hself_al hself_bnd hpad7
        hout_pos hout_lt63 hout_ne hct_len hmsg_ne hmsg_le hmsg_lt63
        hst_le hst_lt63 hst_ne hst_bnd hc0 hc1 hc2 hc3 hc4 hc5 hc6
        (simdCalleeSavedPreserved_finish rbJ hsimd1))
    sep_cancel

/-- Full `Ok(s)` execution (`0x054..0x350`), composing `otr_encrypt_ok_partA` and
`otr_encrypt_ok_partB`. -/
theorem otr_encrypt_ok_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (rb : MachineRegs)
    (sp1 sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr stPtr : BitVec 64)
    (dqPt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (pad7_otr : List (BitVec 8))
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
    (hrem_free : m.freeStackNeed ≤ remStack)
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
    (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpad7 : pad7_otr.length = 7)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64)
    (hpt_len : ptext.length < 2 ^ 30)
    (hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hskey : s.key = pqrKey.map List.Vector.toList)
    (hmsg_len : s.msg.length ≤ 64)
    (hst_le : s.state.length ≤ stCap)
    (hst_lt63 : stCap < 2 ^ 63)
    (hst_ne : stPtr ≠ 0#64)
    (hst_bnd : stPtr.toNat + stCap ≤ 2 ^ 64)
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
    let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
      { otr with senderChainKey := nextCk, pqrState := s.state }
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
        ptsToUninit sretPtr 120 ∗
        RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
        (if stCap = 0 then emp
         else ptsTo stPtr .full s.state ∗
           ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
           m.Block stPtr stCap) ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo (selfPtr + 0xc1#64) .full pad7_otr ∗
        ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗
        AesHwStorageInv pl ∗
        m.Heap pa1 sa1)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64⌝ ∗
        ∃ₛ rb2 : MachineRegs, ∃ₛ pa5 sa5 : Nat,
          ⌜rb2.sp = sp1 ∧
            SimdCalleeSavedPreserved rb rb2 ∧
            pa1 - (mallocPhysCost 32 + mallocPhysCost outLen +
              maxOverSpqrMsgLen (B.signalMsgNewPhys outLen)) ≤ pa5 ∧
            sa1 - (mallocSlotsCost 32 + mallocSlotsCost outLen +
              maxOverSpqrMsgLen (B.signalMsgNewSlots outLen)) ≤ sa5⌝ ∗
          regsOwn rb2 ∗
          StackBelow sp1 (remStack + 544) ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, serializedAddrs)) ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr' ∗
          ptsTo ptPtr dqPt ptext ∗
          addrOwn ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
          m.Heap pa5 sa5) := by
  dsimp only
  let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
  let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
    otr.localIdentityKey otr.remoteIdentityKey s.msg
  let nextCk : ChainKey :=
    ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed),
     otr.senderChainKey.index + 1⟩
  have houtBnds := otrEncrypt_outLen_bounds hpt_len
  rcases houtBnds with ⟨houtPos, houtLt63, _, _⟩
  have hctLen : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
  refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
    (otr_encrypt_ok_partA hpl hctx hext rb sp1 sretPtr selfPtr ptPtr localAddrOptPtr
      remoteAddrPtr stPtr dqPt otr ptext addrOwn serializedAddrs s pqrKey stCap pa1 sa1 remStack
      hsp1_al hsp1_bnd hrem_ckmk hrem_mkg hrem_aes hrem_sm hrem_nextck
      hrb_sp hrb_x29 hrb_x8 hrb_x19 hrb_x23 hrb_x24 hrb_x25 hrb_x26 hrb_x27 hrb_x28
      hself_bnd hpt_bnd hpt_len hidx hskey hmsg_len hpa1 hsa1 haddr)
    fun pc1 => ?_
  sym_open_inv as ⟨rbA, outPtr, msgPtr, msgCap, smCap, pa5, sa5, c0, c1, c2, c3, c4, c5, c6⟩
  subst ‹pc1 = _›
  have hsimdA : SimdCalleeSavedPreserved rb rbA := ‹_›
  refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
    (otr_encrypt_ok_partB hpl hctx hmctx hrctx hext rbA sp1 sretPtr selfPtr outPtr msgPtr stPtr
      otr nextCk pad7_otr sm serializedAddrs ctext s outLen msgCap smCap stCap pa5 sa5 remStack
      c0 c1 c2 c3 c4 c5 c6
      hsp1_al hsp1_bnd hrem_free ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      hsret_al hsret_bnd hself_al hself_bnd hpad7
      houtPos houtLt63 ‹_› hctLen ‹_› (by omega) (by omega)
      hst_le hst_lt63 hst_ne hst_bnd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    fun pc2 => ?_
  sym_open_inv as ⟨rb2⟩
  subst ‹pc2 = _›
  have hsimdB : SimdCalleeSavedPreserved rbA rb2 := ‹_›
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb2)
  refine Entails.trans ?_ (sepExists_intro _ pa5)
  refine Entails.trans ?_ (sepExists_intro _ sa5)
  refine pure_sepConj_intro_left
    ⟨‹_›, simdCalleeSavedPreserved_trans hsimdA hsimdB, by omega, by omega⟩ ?_
  sep_cancel

end LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkB
