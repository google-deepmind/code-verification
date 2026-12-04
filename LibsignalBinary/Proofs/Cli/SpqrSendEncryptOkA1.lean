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
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs

/-!
# Success Path Part A1 (`0x054..0x0c4`) of `<OutgoingTripleRatchet>::encrypt::<Coins>` (`Cli.SpqrSendEncryptOkA1`)

Proves the key-derivation and AES-256-CBC encryption prefix (`0x054..0x0c4`) of
`otrEncryptCoinsAtom` (`ChainKey::message_keys`, `MessageKeyGenerator::generate_keys`, and
`aes_256_cbc_encrypt`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  CodeAtomLoaded StackBelow regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_va_bound extract_pers
  pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey MessageKeyGenerator OutgoingTripleRatchet aesCbcEncrypt
)
open CryptoVerification.LibsignalSpqrV1 (Send MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own OptVecU8Own ChainKeyAt
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcEncryptSpec aes256CbcEncryptSpec_frameX16 aes256CbcEncryptSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  otrEncryptCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  MessageKeysAt CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  otrEncrypt_outLen_bounds cmn1_ne_zero_of_lt_pow63
  aesCbcEncResultOwn_mk_eq keyToBytes32_len blockToBytesLE_len ctext_length_eq_outLen
  SimdCalleeSavedPreserved simdCalleeSavedPreserved_refl
  simdCalleeSavedPreserved_step simdCalleeSavedPreserved_finish
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  reaches_forget_ptsTo reaches_merge_uninit
  OptVecU8Rest optVecU8Own_to_u64_q0 optVecU8Own_of_u64_q0
  VecU8TailOwn vecU8_backing_split_read
)

attribute [local simp] aes256CbcEncryptSpec_frameX16 aes256CbcEncryptSpec_frameX30
attribute [local irreducible]
  SimdCalleeSavedPreserved ChainKey.messageKeys MessageKeyGenerator.generateKeys aesCbcEncrypt

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem reaches_trans_ctx_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P P1 R : SepProp} [SepPersistent ctx] {mid post : BitVec 64 → SepProp}
    (hpull : P ⊢ P1 ∗ R)
    (h1 : Reaches onExit pc (ctx ∗ P1) mid)
    (h2 : ∀ pc1, Reaches onExit pc1 (ctx ∗ mid pc1 ∗ R) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  rw [Carbon.pers_dup_left ctx P]
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right ctx hpull)) ?_
  have hperm : (ctx ∗ ctx ∗ P1 ∗ R) = ((ctx ∗ P1) ∗ (ctx ∗ R)) := by sep_perm
  rw [hperm]
  refine Reaches.trans (Reaches.frame (ctx ∗ R) h1) fun pc1 => ?_
  have hperm2 : (mid pc1 ∗ ctx ∗ R) = (ctx ∗ mid pc1 ∗ R) := by sep_perm
  rw [hperm2]
  exact h2 pc1

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem leBytes128_pair_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) ++ leBytes128 (word128OfBytesLE xs 16) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    List.drop_zero,
    show (xs.drop 16).take 16 = xs.drop 16 from List.take_of_length_le (by simp [h]),
    List.take_append_drop]

theorem leBytes128_readSlice_pair_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xs 16 16) 0) = xs := by
  unfold Carbon.Pure.readSlice
  rw [List.drop_zero, leBytes128_word128_exact (by simp [h]),
    show (xs.drop 16).take 16 = xs.drop 16 from List.take_of_length_le (by simp [h]),
    leBytes128_word128_exact (by simp [h]), List.take_append_drop]

theorem merge_u64_pair (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h
  exact h.symm

theorem merge_u32_pair (p : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) =
      ptsTo p .full (leBytes32 a ++ leBytes32 b) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by simp)
  rw [show (leBytes32 a).length = 4 by simp] at h
  exact h.symm

private theorem reaches_unpack_optVecU8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option (List (BitVec 8)))
    (hpull : P ⊢ OptVecU8Own block ptr .full opt ∗ R)
    (hk : ∀ (w0 : BitVec 64) (bs16 : List (BitVec 8)), bs16.length = 16 →
      Reaches onExit pc
        (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bs16 ∗
          OptVecU8Rest block opt w0 bs16 ∗ R)
        post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hpull (sepConj_mono_left R (optVecU8Own_to_u64_q0 block ptr opt))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs16 => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun h16 => hk w0 bs16 h16

private theorem reaches_ptsTo_bound64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) (hpull : P ⊢ ptsTo addr dq bs ∗ R)
    (hk : addr.toNat + bs.length ≤ 2 ^ 64 → Reaches onExit pc (ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc P post := by
  have hdup := extract_pers (ptsTo_va_bound (addr := addr) (dq := dq) hne)
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hdup)) ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hva =>
    hk (Nat.le_trans hva (by decide : USER_VA_LIMIT ≤ 2 ^ 64))

private theorem reclaim_send_sret_88 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (w0 : BitVec 64) (b1 b2 b3 b4 : List (BitVec 8))
    (hb1 : b1.length = 16) (hb2 : b2.length = 16) (hb3 : b3.length = 16) (hb4 : b4.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w0 ∗
      ptsTo (p + 0x08#64) .full b1 ∗
      ptsTo (p + 0x18#64) .full b2 ∗
      ptsTo (p + 0x28#64) .full b3 ∗
      ptsTo (p + 0x38#64) .full b4 ∗
      ptsToUninit (p + 0x48#64) 16) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x58 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x08#64) 16 (by sep_frame; exact Entails.rfl) hb1 ?_
  refine reaches_merge_uninit p 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x18#64) 16 (by sep_frame; exact Entails.rfl) hb2 ?_
  refine reaches_merge_uninit p 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x28#64) 16 (by sep_frame; exact Entails.rfl) hb3 ?_
  refine reaches_merge_uninit p 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 0x38#64) 16 (by sep_frame; exact Entails.rfl) hb4 ?_
  refine reaches_merge_uninit p 56 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 72 16 (by decide) (by sep_cancel) hk

set_option maxHeartbeats 400000 in
/-- First half (`0x054..0x0c4`): `ChainKey::message_keys`, `MessageKeyGenerator::generate_keys`,
and `aes_256_cbc_encrypt` (plus the non-taken `0x0c0` error check). -/
theorem otr_encrypt_ok_partA1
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
    (s : Send) (pqrKey : Salt)
    (stCap pa1 sa1 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0)
    (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_ckmk : B.ckMessageKeysStack ≤ remStack)
    (hrem_mkg : B.mkgGenerateKeysStack ≤ remStack)
    (hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤ remStack)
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
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64)
    (hpt_len : ptext.length < 2 ^ 30)
    (hskey : s.key = pqrKey.map List.Vector.toList)
    (hpa1 : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) ≤ pa1)
    (hsa1 : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) ≤ sa1) :
    let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
    let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x054#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit (sp1 - 544#64) 0x50 ∗
        ptsToUninit ((sp1 - 544#64) + 0x58#64) 0x90 ∗
        ptsToU64 ((sp1 - 544#64) + 0xe8#64) .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0xf0#64) .full stPtr ∗
        ptsToU64 ((sp1 - 544#64) + 0xf8#64) .full (BitVec.ofNat 64 s.state.length) ∗
        RustVecU8Own m.Block ((sp1 - 544#64) + 0x100#64) .full s.msg ∗
        OptVecU8Own m.Block ((sp1 - 544#64) + 0x118#64) .full s.key ∗
        ptsToUninit ((sp1 - 544#64) + 0x130#64) 0xf0 ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsTo ptPtr dqPt ptext ∗
        AesHwStorageInv pl ∗
        m.Heap pa1 sa1)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64⌝ ∗
        ∃ₛ rbM : MachineRegs, ∃ₛ outPtr msgPtr : BitVec 64, ∃ₛ msgCap pa3 sa3 : Nat,
          ⌜rbM.sp = sp1 - 544#64 ∧ rbM.x29 = sp1 ∧
            rbM.x19 = sretPtr ∧ rbM.x20 = (sp1 - 544#64) + 0x58#64 ∧
            rbM.x21 = msgPtr ∧ rbM.x22 = BitVec.ofNat 64 s.msg.length ∧
            rbM.x23 = (sp1 - 544#64) + 0xe8#64 ∧ rbM.x24 = selfPtr ∧
            rbM.x25 = BitVec.ofNat 64 outLen ∧ rbM.x27 = remoteAddrPtr ∧
            rbM.x28 = localAddrOptPtr ∧
            SimdCalleeSavedPreserved rb rbM ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat + ctext.length ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ s.msg.length ≤ msgCap ∧ msgCap < 2 ^ 63 ∧
            msgPtr.toNat + msgCap ≤ 2 ^ 64 ∧
            pa1 - mallocPhysCost 32 ≤ pa3 ∧ sa1 - mallocSlotsCost 32 ≤ sa3⌝ ∗
          regsOwn rbM ∗
          StackBelow (sp1 - 544#64) remStack ∗
          ptsToUninit (sp1 - 544#64) 0x30 ∗
          ptsTo ((sp1 - 544#64) + 0x30#64) .full
            (leBytes64 (BitVec.ofNat 64 s.state.length) ++ leBytes64 stPtr) ∗
          ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗
          ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsTo ((sp1 - 544#64) + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
          ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
          ptsTo ((sp1 - 544#64) + 0x98#64) .full (blockToBytesLE mks.iv) ∗
          ptsToU32 ((sp1 - 544#64) + 0xa8#64) .full mks.counter ∗
          ptsToUninit ((sp1 - 544#64) + 0xac#64) 4 ∗
          ptsToU64 ((sp1 - 544#64) + 0xb0#64) .full (BitVec.ofNat 64 outLen) ∗
          ptsTo ((sp1 - 544#64) + 0xb8#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ∗
          ptsToUninit ((sp1 - 544#64) + 0xc8#64) 344 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
          ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsTo ptPtr dqPt ptext ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
          m.Heap (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost outLen)) := by
  dsimp only
  let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
  let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  have houtBnds := otrEncrypt_outLen_bounds hpt_len
  rcases houtBnds with ⟨houtPos, houtLt63, houtMaxReq, _⟩
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rb = { rb with
      sp := sp1 - 544#64, x29 := sp1, x8 := BitVec.ofNat 64 stCap,
      x19 := sretPtr, x23 := (sp1 - 544#64) + 0xe8#64, x24 := selfPtr,
      x25 := BitVec.ofNat 64 ptext.length, x26 := ptPtr,
      x27 := remoteAddrPtr, x28 := localAddrOptPtr } := by
    cases rb
    dsimp only at hrb_sp hrb_x29 hrb_x8 hrb_x19 hrb_x23 hrb_x24 hrb_x25 hrb_x26 hrb_x27 hrb_x28 ⊢
    subst_vars; rfl
  rw [hrb_eq]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  have hven80 := hpl.no_veneers otrEncryptCoinsAtom.id 0x80
  have hven94 := hpl.no_veneers otrEncryptCoinsAtom.id 0x94
  have hvenb4 := hpl.no_veneers otrEncryptCoinsAtom.id 0xb4
  sym_open_inv [RustVecU8Own] as ⟨msgCap, msgPtr⟩
  have hmsgLe : s.msg.length ≤ msgCap := ‹_›
  have hmsgLt63 : msgCap < 2 ^ 63 := ‹_›
  have hmsgNe : msgPtr ≠ 0#64 := ‹_›
  have hmsgAddrBnd : msgPtr.toNat + msgCap ≤ 2 ^ 64 := ‹_›
  refine reaches_unpack_optVecU8 m.Block ((sp1 - 544#64) + 0x118#64) s.key
    (by sep_frame; exact Entails.rfl) ?_
  intro keyW0 keyBs16 hkeyBs16
  have hf0_m := merge_u64_pair ((sp1 - 544#64) + 0xf0#64) stPtr (BitVec.ofNat 64 s.state.length)
  have h100_m := merge_u64_pair ((sp1 - 544#64) + 0x100#64) (BitVec.ofNat 64 msgCap) msgPtr
  have h110_m := merge_u64_pair ((sp1 - 544#64) + 0x110#64) (BitVec.ofNat 64 s.msg.length) keyW0
  refine Reaches.mono_pre (by
    simp only [↓reduceIte]
    rw [show ((sp1 - 544#64) + 0xf0#64) + 8#64 = (sp1 - 544#64) + 0xf8#64 by bv_omega] at hf0_m
    rw [show ((sp1 - 544#64) + 0x110#64) + 8#64 = (sp1 - 544#64) + 0x118#64 by bv_omega] at h110_m
    rw [show ((sp1 - 544#64) + 0x100#64) + 16#64 = (sp1 - 544#64) + 0x110#64 by bv_omega,
      show ((sp1 - 544#64) + 0x118#64) + 8#64 = (sp1 - 544#64) + 0x120#64 by bv_omega]
    sep_rw [hf0_m, h100_m, h110_m, vecU8_backing_split_read m.Block msgPtr msgCap s.msg hmsgLe]
    exact Entails.rfl) ?_
  sym_steps to 0x080
  have hkey_pack :
      (ptsToU64 ((sp1 - 544#64) + 0x1f0#64) .full keyW0 ∗
        ptsTo (((sp1 - 544#64) + 0x1f0#64) + 8#64) .full keyBs16 ∗
        OptVecU8Rest m.Block s.key keyW0 keyBs16) ⊢
      OptVecU8Own m.Block ((sp1 - 544#64) + 0x1f0#64) .full (pqrKey.map List.Vector.toList) := by
    rw [← hskey]
    exact optVecU8Own_of_u64_q0 m.Block ((sp1 - 544#64) + 0x1f0#64) s.key keyW0 keyBs16 (by bv_omega)
  refine Reaches.mono_pre (by
    rw [leBytes128_word128_exact hkeyBs16,
      show sp1 - 0x30#64 = (sp1 - 544#64) + 0x1f0#64 by bv_omega,
      show sp1 - 0x28#64 = ((sp1 - 544#64) + 0x1f0#64) + 8#64 by bv_omega]
    sep_rw [hkey_pack]
    exact Entails.rfl) ?_
  refine reclaim_send_sret_88 ((sp1 - 544#64) + 0xe8#64) (BitVec.ofNat 64 stCap)
    (leBytes64 stPtr ++ leBytes64 (BitVec.ofNat 64 s.state.length))
    (leBytes64 (BitVec.ofNat 64 msgCap) ++ leBytes64 msgPtr)
    (leBytes64 (BitVec.ofNat 64 s.msg.length) ++ leBytes64 keyW0)
    keyBs16 (by simp) (by simp) (by simp) hkeyBs16
    (by
      rw [show ((sp1 - 544#64) + 0xe8#64) + 0x08#64 = (sp1 - 544#64) + 0xf0#64 by bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x18#64 = (sp1 - 544#64) + 0x100#64 by bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x28#64 = (sp1 - 544#64) + 0x110#64 by bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x38#64 = (sp1 - 544#64) + 0x120#64 by bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x48#64 = (sp1 - 544#64) + 0x130#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
  sym_call (hext.ck_message_keys_ok
    (selfPtr + 0x98#64) ((sp1 - 544#64) + 0xe8#64) .full otr.senderChainKey pa1 sa1)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb) hcs
  sym_open_inv as ⟨pa2, sa2⟩
  sym_steps to 0x094
  refine Reaches.mono_pre (by
    rw [show sp1 - 0x30#64 = (sp1 - 544#64) + 0x1f0#64 by bv_omega]
    exact Entails.rfl) ?_
  sym_call (hext.mkg_generate_keys_ok
    ((sp1 - 544#64) + 0xe8#64) ((sp1 - 544#64) + 0x1f0#64) ((sp1 - 544#64) + 0x58#64)
    (otr.senderChainKey.messageKeys F) pqrKey pa2 sa2)
  have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
  sym_open_inv [MessageKeysAt] as ⟨pa3, sa3⟩
  sym_steps to 0x0b4
  have hkey32 : (keyToBytes32 mks.cipherKey).length = 32 := keyToBytes32_len mks.cipherKey
  have hiv16 : (blockToBytesLE mks.iv).length = 16 := blockToBytesLE_len mks.iv
  have hpa3_need : mallocPhysCost outLen ≤ pa3 := by dsimp only [outLen]; omega
  have hsa3_need : mallocSlotsCost outLen ≤ sa3 := by dsimp only [outLen]; omega
  refine Reaches.mono_pre (by
    rw [show ((sp1 - 544#64) + 0x58#64) + 0x20#64 = (sp1 - 544#64) + 0x78#64 by bv_omega,
      show ((sp1 - 544#64) + 0x58#64) + 0x40#64 = (sp1 - 544#64) + 0x98#64 by bv_omega,
      show ((sp1 - 544#64) + 0x58#64) + 0x50#64 = (sp1 - 544#64) + 0xa8#64 by bv_omega]
    exact Entails.rfl) ?_
  sym_call (hext.aes256_cbc_encrypt_ok
    ((sp1 - 544#64) + 0xb0#64) ptPtr ((sp1 - 544#64) + 0x58#64) ((sp1 - 544#64) + 0x98#64)
    dqPt .full .full ptext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa3 sa3)
  have hsimd3 := simdCalleeSavedPreserved_step hsimd2 hcs
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (aesCbcEncResultOwn_mk_eq m.Block ((sp1 - 544#64) + 0xb0#64)
      mks.cipherKey mks.iv ptext)]
    exact Entails.rfl) ?_
  dsimp only
  sym_open_inv as ⟨outPtr⟩
  have houtNe : outPtr ≠ 0#64 := ‹_›
  have hctNeNil : ctext ≠ [] := by
    intro hnil
    have h0 := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
    change ctext.length = outLen at h0
    rw [hnil, List.length_nil] at h0; dsimp only [outLen] at h0; omega
  refine reaches_ptsTo_bound64 hctNeNil (addr := outPtr) (bs := ctext)
    (by sep_frame; exact Entails.rfl) ?_
  intro houtBnd
  have hb8_m := merge_u64_pair ((sp1 - 544#64) + 0xb8#64) outPtr (BitVec.ofNat 64 outLen)
  refine Reaches.mono_pre (by
    rw [show ((sp1 - 544#64) + 0xb0#64) + 8#64 = (sp1 - 544#64) + 0xb8#64 by bv_omega,
      show ((sp1 - 544#64) + 0xb0#64) + 16#64 = ((sp1 - 544#64) + 0xb8#64) + 8#64 by bv_omega]
    sep_rw [hb8_m]
    exact Entails.rfl) ?_
  sym_steps to 0x0c0
  sym_branch hbr
  · rw [cmn1_ne_zero_of_lt_pow63 houtLt63] at hbr; cases hbr
  sym_bind_regs rbM
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rbM)
  refine Entails.trans ?_ (sepExists_intro _ outPtr)
  refine Entails.trans ?_ (sepExists_intro _ msgPtr)
  refine Entails.trans ?_ (sepExists_intro _ msgCap)
  refine Entails.trans ?_ (sepExists_intro _ pa3)
  refine Entails.trans ?_ (sepExists_intro _ sa3)
  have hpa3_le : pa1 - mallocPhysCost 32 ≤ pa3 := by omega
  have hsa3_le : sa1 - mallocSlotsCost 32 ≤ sa3 := by omega
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [← hrb_eq]; exact simdCalleeSavedPreserved_finish rbM hsimd3,
      houtNe, houtBnd, hmsgNe, hmsgLe, hmsgLt63, hmsgAddrBnd, hpa3_le, hsa3_le⟩ ?_
  sep_cancel

end LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1
