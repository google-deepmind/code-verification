/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 3b: `encapsulate` & `HandshakeKeys::derive` (`Cli.HandshakeInitiate2b3b`)

Proves `kyber1024::encapsulate` (including `SampleNTT` non-termination via
`kyber1024_encapsulate_reaches_stuck`), `kem::Ciphertext::serialize`, `ss` secret append,
`HandshakeKeys::derive`, and `secBuf` deallocation (`+0x0b68..+0x109c`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (HandshakeKeysAt PreKeyBundleData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  kyber1024EncapsStuckSpec_frameX16 kyber1024EncapsStuckSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeInitiateAtom hrm_ctx_initiate hrm_memcpy_uninit_ok
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 ptsToU64_pair_eq reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_hrm_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKemCoins initKemCoins_length initBuildSecrets InitiateLocals InitiateWakerSlots
  mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (InitiateParams75c)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a (reaches_mono_pre')
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3a (
  params75c_kpk_lens kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30
  kem_ct_serialize_borrowed_ok initiate_coins_all_b88_to_fac
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl

private theorem reaches_reset_tail_994 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF ctBuf secBuf secLenWord : BitVec 64)
    {kpkRaw ctBs ssBs : List (BitVec 8)} (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568)
    (hperm : P ⊢ (ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗
      ptsTo (spF + 0xfe0#64) .full ctBs ∗ ptsToU64 (spF + 0x1600#64) .full ctBuf ∗
      ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
      ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
      ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
      ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
      ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
      ptsToU64 (spF + 0x1c70#64) .full secLenWord ∗ ptsToUninit (spF + 0x1c78#64) 0x18) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x994#64) 0x12fc ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo_len (bs := kpkRaw) (spF + 0x9c0#64) 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := ctBs) (spF + 0xfe0#64) 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes64 ctBuf) (spF + 0x1600#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes64 1568#64) (spF + 0x1608#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0)) (spF + 0x1c20#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c30#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c40#64) 32 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes64 192#64 ++ leBytes64 secBuf) (spF + 0x1c60#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes64 secLenWord) (spF + 0x1c70#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  have hm994 : ptsToUninit (spF + 0x994#64) 0x12fc =
      (ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsToUninit (spF + 0x9c0#64) 1568 ∗
        ptsToUninit (spF + 0xfe0#64) 1568 ∗ ptsToUninit (spF + 0x1600#64) 8 ∗
        ptsToUninit (spF + 0x1608#64) 8 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToUninit (spF + 0x1c20#64) 16 ∗ ptsToUninit (spF + 0x1c30#64) 16 ∗
        ptsToUninit (spF + 0x1c40#64) 32 ∗ ptsToUninit (spF + 0x1c60#64) 16 ∗
        ptsToUninit (spF + 0x1c70#64) 8 ∗ ptsToUninit (spF + 0x1c78#64) 0x18) := by
    rw [ptsToUninit_add (addr := spF + 0x994#64) (m := 0x2c) (n := 0x12d0) (by decide),
      ptsToUninit_add (addr := (spF + 0x994#64) + 0x2c#64) (m := 1568) (n := 0xcb0) (by decide),
      ptsToUninit_add (addr := ((spF + 0x994#64) + 0x2c#64) + 1568#64) (m := 1568) (n := 0x690) (by decide),
      ptsToUninit_add (addr := (((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) (m := 8) (n := 0x688) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) (m := 8) (n := 0x680) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) + 8#64) (m := 1552) (n := 0x70) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) + 8#64) + 1552#64) (m := 16) (n := 0x60) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) + 8#64) + 1552#64) + 16#64) (m := 16) (n := 0x50) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) + 8#64) + 1552#64) + 16#64) + 16#64) (m := 32) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) + 8#64) + 1552#64) + 16#64) + 16#64) + 32#64) (m := 16) (n := 0x20) (by decide),
      ptsToUninit_add (addr := ((((((((((spF + 0x994#64) + 0x2c#64) + 1568#64) + 1568#64) + 8#64) + 8#64) + 1552#64) + 16#64) + 16#64) + 32#64) + 16#64) (m := 8) (n := 0x18) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by rw [hm994]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem initiate_derive_1074_to_109c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Rest : SepProp} {rb0 rD0 : MachineRegs} {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 128 ∨
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 160)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsp : rD0.sp = rb0.sp - 7408#64) (hx19 : rD0.x19 = sretPtr)
    (hx20 : rD0.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rD0.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx25 : rD0.x25 = secBuf) (hx27 : rD0.x27 = 192#64)
    (hx28 : rD0.x28 = BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length)
    (hx29 : rD0.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rD0)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x348#64 →
      rEnd.x21 = spF + 0x388#64 → rEnd.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1074#64)
      (ctx ∗ regsOwn rD0 ∗ StackBelow spF rem ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsTo (spF + 0x60#64) .full (leBytes64 ctPtr ++ leBytes64 ctLen) ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
        ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗
        ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsTo (secBuf + BitVec.ofNat 64 secPrefix.length) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrefix.length + 32)) (160 - secPrefix.length) ∗
        m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have hcode := hrm_ctx_initiate hctx; clear hctx
  have hv_der := hpl.no_veneers handshakeInitiateAtom.id 0x1084
  have hv_f3 := hpl.no_veneers handshakeInitiateAtom.id 0x1098
  have _ := hcode; have _ := hv_der; have _ := hv_f3
  have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hsec_ne; have _ := hsec_bnd
  intro spF secPrefix
  have hsec_len' : secPrefix.length = 128 ∨ secPrefix.length = 160 := hsec_len
  have hss_q : ptsTo (secBuf + BitVec.ofNat 64 secPrefix.length) .full ssBs =
      (ptsToU128 (secBuf + BitVec.ofNat 64 secPrefix.length) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 ((secBuf + BitVec.ofNat 64 secPrefix.length) + 16#64) .full (word128OfBytesLE (ssBs.drop 16) 0)) := by
    rw [split_ptsTo_word128 _ (n := 16) hss_len, split_ptsTo_word128 _ (n := 0) (by simp [hss_len]),
      List.eq_nil_of_length_eq_zero (by simp [hss_len] : ((ssBs.drop 16).drop 16).length = 0), Carbon.ptsTo_nil, sepConj_emp]
  have hbnd_sec : secPrefix.length + ssBs.length ≤ 2 ^ 64 := by
    rw [hss_len]; rcases hsec_len' with h | h <;> (rw [h]; decide)
  have hsec_join : (ptsTo secBuf .full secPrefix ∗
      ptsTo (secBuf + BitVec.ofNat 64 secPrefix.length) .full
        (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))) =
      ptsTo secBuf .full (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs) := by
    rw [← ptsToU128_pair_eq, ← hss_q]
    have ha := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := secPrefix) (bs2 := ssBs) hbnd_sec).symm
    rwa [show secPrefix ++ ssBs = initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs from rfl] at ha
  sep_rw [Entails.of_eq hsec_join]
  have hsecrets_len : (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs).length = secPrefix.length + 32 := by
    change (secPrefix ++ ssBs).length = _; simp [hss_len]
  let rD0' : MachineRegs := { rD0 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x25 := secBuf, x27 := 192#64, x28 := BitVec.ofNat 64 secPrefix.length, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rD0 rD0' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  dsimp only [rD0', spF]
  sym_steps to 0x1084; sym_bind_regs rDer
  have hx1_der : rDer.x1 = BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs).length := by
    dsimp only [rDer]; rw [hsecrets_len]; bv_omega
  rw [regs_eq_of_fields rDer { rDer with x1 := BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs).length } (h1 := hx1_der)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.handshake_keys_derive_ok ((rb0.sp - 7408#64) + 0x930#64) secBuf .full (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs) paS saS)
  have hcsD := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_ptsTo_len (bs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs) secBuf (secPrefix.length + 32) hsecrets_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit secBuf (secPrefix.length + 32) (160 - secPrefix.length)
    (by rcases hsec_len' with h | h <;> (rw [h]; omega)) (by sep_frame; exact Entails.rfl) ?_
  rw [show (secPrefix.length + 32) + (160 - secPrefix.length) = 192 by rcases hsec_len' with h | h <;> rw [h]]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1098; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m secBuf 192 paS saS hpl hs.runtimeCtx hm)
  have hcsF3 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rEnd
  refine reaches_reset_tail_994 (rb0.sp - 7408#64) ctBuf secBuf (BitVec.ofNat 64 secPrefix.length) hkpk_len hct_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 7408#64) 8 0x58 (by decide) (by sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd, ← ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x60#64), BitVec.add_assoc, BitVec.reduceAdd]
  have hsimd_end : SimdCsEq rb0 rEnd :=
    simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD)) hcsF3
  exact Reaches.mono_pre (by sep_perm) (hok rEnd rfl rfl rfl rfl rfl hsimd_end)

set_option maxHeartbeats 400000 in
private theorem initiate_post_serialize_102c_to_109c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Rest : SepProp} {rb0 rSer : MachineRegs} {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf ssBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 128 ∨
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 160)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hct_ne : ctBuf ≠ 0#64) (hss_ne : ssBuf ≠ 0#64) (hss_bnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rSer.sp = rb0.sp - 7408#64) (hx0 : rSer.x0 = ctPtr) (hx1 : rSer.x1 = ctLen)
    (hx19 : rSer.x19 = sretPtr) (hx20 : rSer.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rSer.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx25 : rSer.x25 = ctBuf)
    (hx26 : rSer.x26 = ssBuf) (hx29 : rSer.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rSer)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x348#64 →
      rEnd.x21 = spF + 0x388#64 → rEnd.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x102c#64)
      (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
        ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗
        ptsToUninit (spF + 0x1610#64) 1552 ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
        ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        m.Block ssBuf 32 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
        m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv_f1 := hpl.no_veneers handshakeInitiateAtom.id 0x103c
  have hv_f2 := hpl.no_veneers handshakeInitiateAtom.id 0x1070
  have _ := hcode; have _ := hv_f1; have _ := hv_f2
  have _ := hsp0; have _ := hf_le; have _ := hrem
  have _ := hct_ne; have _ := hss_ne; have _ := hss_bnd
  intro spF secPrefix
  have hsec_len' : secPrefix.length = 128 ∨ secPrefix.length = 160 := hsec_len
  have hss_q : ptsTo ssBuf .full ssBs =
      (ptsToU128 ssBuf .full (word128OfBytesLE ssBs 0) ∗ ptsToU128 (ssBuf + 16#64) .full (word128OfBytesLE (ssBs.drop 16) 0)) := by
    rw [split_ptsTo_word128 ssBuf (n := 16) hss_len, split_ptsTo_word128 (ssBuf + 16#64) (n := 0) (by simp [hss_len]),
      List.eq_nil_of_length_eq_zero (by simp [hss_len] : ((ssBs.drop 16).drop 16).length = 0), Carbon.ptsTo_nil, sepConj_emp]
  let rSer' : MachineRegs := { rSer with sp := spF, x0 := ctPtr, x1 := ctLen, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x25 := ctBuf, x26 := ssBuf, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rSer rSer'
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [rSer', spF]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x60#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  sym_steps to 0x103c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m ctBuf 1568 paS saS hpl hs.runtimeCtx hm)
  have hcsF1 := ‹CalleeSavedPreserved _ _›
  have hsec_uninit : ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) =
      (ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) 32 ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrefix.length + 32)) (160 - secPrefix.length)) := by
    rw [show 192 - secPrefix.length = 32 + (160 - secPrefix.length) by rcases hsec_len' with h | h <;> rw [h],
      ptsToUninit_add (m := 32) (n := 160 - secPrefix.length) (by rcases hsec_len' with h | h <;> (rw [h]; omega)),
      show (secBuf + BitVec.ofNat 64 secPrefix.length) + 32#64 = secBuf + BitVec.ofNat 64 (secPrefix.length + 32) by bv_omega]
  sep_rw [Entails.of_eq hsec_uninit]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1050; sym_branch hls
  · exfalso; rcases hsec_len' with h | h <;> simp [h] at hls
  · sym_steps to 0x1070
    have hss_back : ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) =
        ptsTo ssBuf .full ssBs := by rw [← ptsToU128_pair_eq, ← hss_q]
    sep_rw [Entails.of_eq hss_back]
    refine reaches_forget_ptsTo_len (bs := ssBs) ssBuf 32 hss_len (by sep_frame; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m ssBuf 32 paS saS hpl hs.runtimeCtx hm)
    have hcsF2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rD0
    have hsimd_d0 : SimdCsEq rb0 rD0 :=
      simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsF1)) hcsF2
    exact Reaches.mono_pre (by sep_perm)
      (initiate_derive_1074_to_109c (rb0 := rb0) (rD0 := rD0) (rem := rem) (paS := paS) (saS := saS) (Rest := Rest)
        sretPtr ctPtr ctLen ctBuf secBuf kpkRaw ctBs ssBs dh1 dh2 dh3 dh4Opt
        hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
        rfl rfl rfl rfl rfl rfl rfl rfl hsimd_d0 hok)

set_option maxHeartbeats 400000 in
private theorem initiate_encaps_ff0_to_102c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre KeepFf0 : SepProp} {rb0 rSs : MachineRegs} {rem pa3a sa3a : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ssBuf : BitVec 64) (ctBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hct_len : ctBs.length = 1568) (hpa3a : 415744 ≤ pa3a) (hsa3a : 64 ≤ sa3a)
    (hsp : rSs.sp = rb0.sp - 7408#64) (hx19 : rSs.x19 = sretPtr) (hx20 : rSs.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rSs.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx26 : rSs.x26 = ssBuf)
    (hx29 : rSs.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rSs)
    (hokFf0 : ∀ (ctPtr ctLen ctBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spF := rb0.sp - 7408#64
      ctBuf ≠ 0#64 → pa3a - 415744 ≤ paS → sa3a - 64 ≤ saS →
      rSer.sp = spF → rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr →
      rSer.x20 = spF + 0x348#64 → rSer.x21 = spF + 0x388#64 → rSer.x25 = ctBuf →
      rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x102c#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
          ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗
          ptsToUninit (spF + 0x1610#64) 1552 ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗ m.Heap paS saS ∗ KeepFf0) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xff0#64)
      (ctx ∗ regsOwn rSs ∗ StackBelow spF rem ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
        ptsTo (spF + 0x1600#64) .full ctBs ∗ m.Heap pa3a sa3a ∗ KeepFf0) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv_ff0 := hpl.no_veneers handshakeInitiateAtom.id 0xff0; have hv_ffc := hpl.no_veneers handshakeInitiateAtom.id 0xffc
  have hv_1014 := hpl.no_veneers handshakeInitiateAtom.id 0x1014; have hv_ser := hpl.no_veneers handshakeInitiateAtom.id 0x1028
  have _ := hcode; have _ := hv_ff0; have _ := hv_ffc; have _ := hv_1014; have _ := hv_ser
  have _ := hsp0; have _ := hf_le; have _ := hrem
  have h2_eq : 2 * 207872 = 415744 := by clear * -; omega
  obtain ⟨C, hC_mc, hC2, hpa3a_C⟩ :
      ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧ (∀ x y, x - 415744 ≤ y ↔ x - 2 * C ≤ y) ∧ 2 * C ≤ pa3a :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ => by rw [h2_eq], by rw [h2_eq]; exact hpa3a⟩
  clear h2_eq hpa3a; intro spF; dsimp only [spF]
  let rSs' : MachineRegs := { rSs with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x26 := ssBuf, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rSs rSs' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [rSs']
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS2 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xffc; sym_bind_regs rReq2
  let rReq2' : MachineRegs := { rReq2 with x0 := 1568#64, x1 := 1#64 }
  rw [regs_eq_of_fields rReq2 rReq2' (h0 := rfl) (h1 := rfl)]; dsimp only [rReq2']
  have hpa_1568 : mallocPhysCost 1568 ≤ pa3a := Nat.le_trans (hC_mc 1568 (by decide)) (by omega)
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa3a := Nat.le_trans (mallocSlotsCost_le_32 1568) (by clear hpa_1568; omega)
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa3a sa3a hpl.runtime hs.runtimeCtx hm)
  have _ : True := by have _ := hpa_1568; have _ := hsa_1568; trivial
  have hcsA2 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hct_ne, _, _, hct_bnd0⟩
  have hct_bnd : _ + 1568 ≤ 2 ^ 64 := Nat.add_le_add_right hct_bnd0 1568
  have hpa3b_ge : pa3a - C ≤ pa3a - mallocPhysCost 1568 := Nat.sub_le_sub_left (hC_mc 1568 (by decide)) pa3a
  have hsa3b_ge : sa3a - 32 ≤ sa3a - mallocSlotsCost 1568 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 1568) sa3a
  generalize hpa3b_eq : pa3a - mallocPhysCost 1568 = pa3b at hpa3b_ge ⊢
  generalize hsa3b_eq : sa3a - mallocSlotsCost 1568 = sa3b at hsa3b_ge ⊢
  clear hpa_1568 hsa_1568 hpa3b_eq hsa3b_eq
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz2
  · exact False.elim (hct_ne (beq_iff_eq.mp hz2))
  · sym_steps to 0x1014; sym_bind_regs rMc2
    have hl_ct : (1568#64 : BitVec 64) = BitVec.ofNat 64 ctBs.length := by simp [hct_len]
    have hmc2_ne : rMc2.x0 ≠ 0#64 := hct_ne
    have hdst_mc2 : rMc2.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_len]; exact hct_bnd
    have hsrc_mc2 : rMc2.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc2]; simp [hct_len]; bv_omega
    have hlen_mc2 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMc2 { rMc2 with x2 := BitVec.ofNat 64 ctBs.length } (h2 := hl_ct)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok .full ctBs hpl hctx)
    have hcsMc2 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_ptsTo_len (bs := ctBs) ((rb0.sp - 7408#64) + 0x1600#64) 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
    have h1600_hdr : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 1568 =
        (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 1552) := by
      rw [ptsToUninit_add (m := 8) (n := 1560) (by decide), ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x1600#64) + 8#64) (m := 8) (n := 1552) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq h1600_hdr]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x1028
    have hser_pa : mallocPhysCost 1569 ≤ pa3b := Nat.le_trans (hC_mc 1569 (by decide)) (by omega)
    have hser_sa : mallocSlotsCost 1569 ≤ sa3b := Nat.le_trans (mallocSlotsCost_le_32 1569) (by clear hser_pa; omega)
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (kem_ct_serialize_borrowed_ok hproto ((rb0.sp - 7408#64) + 0x1600#64) rMc2.x0 hct_len pa3b sa3b)
    (have _ : True := by have _ := hser_pa; have _ := hser_sa; trivial); clear hser_pa hser_sa
    have hcsSer := ‹CalleeSavedPreserved _ _›; sym_bind_regs rSer
    have hpa3c_ge : pa3b - C ≤ pa3b - mallocPhysCost 1569 := Nat.sub_le_sub_left (hC_mc 1569 (by decide)) pa3b
    have hsa3c_ge : sa3b - 32 ≤ sa3b - mallocSlotsCost 1569 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 1569) sa3b
    generalize hpa3c_eq : pa3b - mallocPhysCost 1569 = pa3c at hpa3c_ge ⊢
    generalize hsa3c_eq : sa3b - mallocSlotsCost 1569 = sa3c at hsa3c_ge ⊢
    clear hpa3c_eq hsa3c_eq
    refine reaches_forget_ptsTo_len (bs := ctBs) rMc2.x0 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
    have hsimd_ser : SimdCsEq rb0 rSer :=
      simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs hsimd hcsS2)) hcsA2)) hcsMc2)) hcsSer
    exact Reaches.mono_pre (by sep_perm)
      (hokFf0 rSer.x0 rSer.x1 rMc2.x0 pa3c sa3c rSer hmc2_ne (hC2 _ _ |>.mpr (by omega)) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_ser)

set_option maxHeartbeats 400000 in
private theorem initiate_encaps_fac_to_102c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre KeepEnc : SepProp} {rb0 rFac : MachineRegs} {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (kpkRaw tape1 : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hF_sp : rFac.sp = rb0.sp - 7408#64) (hF_0 : rFac.x0 = (rb0.sp - 7408#64) + 0x9c0#64)
    (hF_1 : rFac.x1 = (rb0.sp - 7408#64) + 0xfe0#64) (hF_8 : rFac.x8 = (rb0.sp - 7408#64) + 0x1600#64)
    (hF_19 : rFac.x19 = sretPtr) (hF_20 : rFac.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hF_21 : rFac.x21 = (rb0.sp - 7408#64) + 0x388#64) (hF_29 : rFac.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hF_simd : SimdCsEq rb0 rFac)
    (hokEnc : ∀ (ctPtr ctLen ctBuf ssBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spF := rb0.sp - 7408#64
      let (ctBs, ssBs) := pops.kyberEncaps kpkRaw (initKemCoins tape1)
      Kyber1024EncapsTerminates kpkRaw → ctBs.length = 1568 → ssBs.length = 32 →
      ctBuf ≠ 0#64 → ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 → pa3 - 623616 ≤ paS → sa3 - 96 ≤ saS →
      rSer.sp = spF → rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr →
      rSer.x20 = spF + 0x348#64 → rSer.x21 = spF + 0x388#64 → rSer.x25 = ctBuf →
      rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x102c#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full ctBs ∗
          ptsToU64 (spF + 0x1600#64) .full ctBuf ∗ ptsToU64 (spF + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1610#64) 1552 ∗
          ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗ ptsToU128 (spF + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
          ptsTo (spF + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
          ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          m.Block ssBuf 32 ∗ m.Heap paS saS ∗ KeepEnc) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xfac#64)
      (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9c0#64) .full kpkRaw ∗ ptsTo (spF + 0xfe0#64) .full (initKemCoins tape1) ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗
        ptsToUninit (spF + 0x1c40#64) 32 ∗ m.Heap pa3 sa3 ∗ KeepEnc) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv_fac := hpl.no_veneers handshakeInitiateAtom.id 0xfac; have hv_fc0 := hpl.no_veneers handshakeInitiateAtom.id 0xfc0
  have hv_fd0 := hpl.no_veneers handshakeInitiateAtom.id 0xfd0; have hv_fdc := hpl.no_veneers handshakeInitiateAtom.id 0xfdc
  have _ := hcode; have _ := hv_fac; have _ := hv_fc0; have _ := hv_fd0; have _ := hv_fdc
  have _ := hsp0; have _ := hf_le; have _ := hrem
  have h3_eq : 3 * 207872 = 623616 := by clear * -; omega
  have h2_eq : 2 * 207872 = 415744 := by clear * -; omega
  obtain ⟨C, hC_mc, hC1_207, hC2_le, hpa3_C⟩ :
      ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧ (∀ x y, x - C ≤ y → x - 207872 ≤ y) ∧
        (∀ y, 2 * C ≤ y → 415744 ≤ y) ∧ 3 * C ≤ pa3 :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ h => h, fun _ h => by rwa [← h2_eq], by rw [h3_eq]; exact hpa3⟩
  clear h3_eq h2_eq hpa3; intro spF; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 4 1596 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  let rFac' : MachineRegs := { rFac with sp := rb0.sp - 7408#64, x0 := (rb0.sp - 7408#64) + 0x9c0#64, x1 := (rb0.sp - 7408#64) + 0xfe0#64, x8 := (rb0.sp - 7408#64) + 0x1600#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rFac rFac' (h0 := hF_0) (h1 := hF_1) (h8 := hF_8) (h19 := hF_19) (h20 := hF_20) (h21 := hF_21) (h29 := hF_29) (hsp := hF_sp)]; dsimp only [rFac']
  by_cases hterm : Kyber1024EncapsTerminates kpkRaw
  · (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9c0#64)
      ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    have hcsE := ‹CalleeSavedPreserved _ _›
    let ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1
    let ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
    obtain ⟨hct_len0, hss_len0⟩ := hproto.encaps_len kpkRaw (initKemCoins tape1) hkpk_len (initKemCoins_length tape1)
    have hct_len : ctBs.length = 1568 := hct_len0; have hss_len : ssBs.length = 32 := hss_len0; clear hct_len0 hss_len0
    have h1600_sp : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (ctBs ++ ssBs) =
        (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full ctBs ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs) := by
      have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := ctBs) (bs2 := ssBs) (by simp [hct_len, hss_len])
      rw [show BitVec.ofNat 64 ctBs.length = 0x620#64 by simp [hct_len], show ((rb0.sp - 7408#64) + 0x1600#64) + 0x620#64 = (rb0.sp - 7408#64) + 0x1c20#64 by bv_omega] at ha
      exact ha
    sep_rw [Entails.of_eq h1600_sp]
    refine reaches_forget_ptsTo_len (bs := initKemCoins tape1) ((rb0.sp - 7408#64) + 0xfe0#64) 32 (initKemCoins_length tape1) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 0x600 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    simp only [Nat.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xfc0; sym_bind_regs rMcCt
    have hl_ct : (1568#64 : BitVec 64) = BitVec.ofNat 64 ctBs.length := by simp [hct_len]
    have hdst_mc1 : rMcCt.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMcCt]; simp [hct_len]; bv_omega
    have hsrc_mc1 : rMcCt.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMcCt]; simp [hct_len]; bv_omega
    have hlen_mc1 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMcCt { rMcCt with x2 := BitVec.ofNat 64 ctBs.length } (h2 := hl_ct)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok .full ctBs hpl hctx)
    have hcsMc1 := ‹CalleeSavedPreserved _ _›
    have hss_q : ptsTo ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs =
        (ptsToU128 ((rb0.sp - 7408#64) + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
          ptsToU128 ((rb0.sp - 7408#64) + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0)) := by
      rw [split_ptsTo_word128 _ (n := 16) hss_len, split_ptsTo_word128 _ (n := 0) (by simp [hss_len]),
        List.eq_nil_of_length_eq_zero (by simp [hss_len] : ((ssBs.drop 16).drop 16).length = 0), Carbon.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hss_q]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xfd0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
    have hcsS1 := ‹CalleeSavedPreserved _ _›
    sym_steps to 0xfdc; sym_bind_regs rReq1
    let rReq1' : MachineRegs := { rReq1 with x0 := 32#64, x1 := 1#64 }
    rw [regs_eq_of_fields rReq1 rReq1' (h0 := rfl) (h1 := rfl)]; dsimp only [rReq1']
    have hpa_32 : mallocPhysCost 32 ≤ pa3 := Nat.le_trans (hC_mc 32 (by decide)) (by omega)
    have hsa_32 : mallocSlotsCost 32 ≤ sa3 := Nat.le_trans (mallocSlotsCost_le_32 32) (by clear hpa_32; omega)
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (rust_alloc_in_runtime_ctx m pa3 sa3 hpl.runtime hs.runtimeCtx hm)
    have _ : True := by have _ := hpa_32; have _ := hsa_32; trivial
    have hcsA1 := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hss_ne, _, _, hss_bnd0⟩
    have hss_bnd : _ + 32 ≤ 2 ^ 64 := Nat.add_le_add_right hss_bnd0 32
    have hpa3a_ge : pa3 - C ≤ pa3 - mallocPhysCost 32 := Nat.sub_le_sub_left (hC_mc 32 (by decide)) pa3
    have hsa3a_ge : sa3 - 32 ≤ sa3 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa3
    generalize hpa3a_eq : pa3 - mallocPhysCost 32 = pa3a at hpa3a_ge ⊢
    generalize hsa3a_eq : sa3 - mallocSlotsCost 32 = sa3a at hsa3a_ge ⊢
    clear hpa_32 hsa_32 hpa3a_eq hsa3a_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz1
    · exact False.elim (hss_ne (beq_iff_eq.mp hz1))
    · sym_steps to 0xff0; sym_bind_regs rSs
      have hsimd_ss : SimdCsEq rb0 rSs := by
        have s1 := simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hF_simd) hcsE)) hcsMc1)
        exact simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs s1 hcsS1)) hcsA1)
      have hpa3a_207 : pa3 - 207872 ≤ pa3a := hC1_207 _ _ hpa3a_ge
      exact Reaches.mono_pre (by sep_perm)
        (initiate_encaps_ff0_to_102c (rb0 := rb0) (rSs := rSs) (rem := rem) (pa3a := pa3a) (sa3a := sa3a)
          (KeepFf0 := ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full kpkRaw ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
            ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            ptsTo rSs.x26 .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            m.Block rSs.x26 32 ∗ KeepEnc)
          sretPtr rSs.x26 ctBs hpl hctx hm hproto hs hsp0 hf_le hrem hct_len
          (hC2_le _ (by clear hpa3a_207; omega)) (by clear hpa3a_207; omega)
          rfl rfl rfl rfl rfl rfl hsimd_ss
          fun ctPtr ctLen ctBuf paS saS rSer hct_ne hpaS hsaS hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd =>
            Reaches.mono_pre (by sep_perm)
              (hokEnc ctPtr ctLen ctBuf rSs.x26 paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd
                (Nat.le_trans (by rw [show 623616 = 207872 + 415744 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hpa3a_207 415744) hpaS)
                (Nat.le_trans (by rw [show (96 : Nat) = 32 + 64 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hsa3a_ge 64) hsaS)
                hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd))
  · (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_stuck_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x9c0#64)
      ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    exact reaches_contradict_false (by sep_cancel)

set_option maxHeartbeats 400000 in
theorem initiate_step_b68_to_109c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r7 : MachineRegs} {rem pa3 sa3 : Nat}
    {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 : List (BitVec 8))
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 128 ∨
      (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []).length = 160)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hsp : r7.sp = rb0.sp - 7408#64) (hx19 : r7.x19 = sretPtr)
    (hx20 : r7.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r7.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r7.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r7.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r7.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r7)
    (hok : ∀ (ctPtr ctLen : BitVec 64) pa4 sa4 (r8 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let kemCoins := initKemCoins tape1
      let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw kemCoins
      let secretsBs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs
      let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
      let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
      let tape2 := tape1.drop 128
      Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw →
      ctBs.length = 1568 → ssBs.length = 32 →
      pa3 - 623616 ≤ pa4 → sa3 - 96 ≤ sa4 →
      r8.sp = spF → r8.x19 = sretPtr → r8.x20 = spF + 0x348#64 →
      r8.x21 = spF + 0x388#64 → r8.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
          HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x994#64) 0x12fc ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb68#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x1670 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
        m.Block secBuf 192 ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv_b84 := hpl.no_veneers handshakeInitiateAtom.id 0xb84
  have _ := hcode; have _ := hv_b84; have _ := hx23
  intro spF secPrefix
  have h00_sp : ptsToUninit spF 0x78 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗ ptsToUninit (spF + 0x70#64) 8) := by
    rw [ptsToUninit_add (m := 8) (n := 0x70) (by decide), ptsToUninit_add (addr := spF + 8#64) (m := 0x5c) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (spF + 8#64) + 0x5c#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((spF + 8#64) + 0x5c#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((spF + 8#64) + 0x5c#64) + 4#64) + 4#64) (m := 4) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x1670 =
      (ptsToUninit (spF + 0x5f0#64) 0x340 ∗ ptsToUninit (spF + 0x930#64) 100 ∗
        ptsToUninit (spF + 0x994#64) 0x2c ∗ ptsToUninit (spF + 0x9c0#64) 1568 ∗
        ptsToUninit (spF + 0xfe0#64) 32 ∗ ptsToUninit (spF + 0x1000#64) 0x600 ∗
        ptsToUninit (spF + 0x1600#64) 4 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗ ptsToUninit (spF + 0x1c40#64) 32) := by
    rw [ptsToUninit_add (m := 0x340) (n := 0x1330) (by decide),
      ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x340#64) (m := 100) (n := 0x12cc) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x340#64) + 100#64) (m := 0x2c) (n := 0x12a0) (by decide),
      ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x340#64) + 100#64) + 0x2c#64) (m := 1568) (n := 0xc80) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x340#64) + 100#64) + 0x2c#64) + 1568#64) (m := 32) (n := 0xc60) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x340#64) + 100#64) + 0x2c#64) + 1568#64) + 32#64) (m := 0x600) (n := 0x660) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x340#64) + 100#64) + 0x2c#64) + 1568#64) + 32#64) + 0x600#64) (m := 4) (n := 0x65c) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x5f0#64) + 0x340#64) + 100#64) + 0x2c#64) + 1568#64) + 32#64) + 0x600#64) + 4#64) (m := 1596) (n := 32) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h00_sp]; sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_kpk_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne
  let r7' : MachineRegs := { r7 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r7 r7' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp)]; dsimp only [r7', spF]
  sym_steps to 0xb84; sym_bind_regs rMc
  have hl_kpk : (1568#64 : BitVec 64) = BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length := by simp [hkpk_len]
  have hdst_mc0 : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc]; simp [hkpk_len]; bv_omega
  have hsrc_mc0 : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc]; simp [hkpk_len]; omega
  have hlen_mc0 : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length } (h2 := hl_kpk)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_memcpy_uninit_ok .full bundle.kyberPreKeyPublicRaw hpl hctx)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_bind_regs rB88
  refine reaches_apply_sub (sepImp_mp_swap
    (ptsToU64 ((rb0.sp - 7408#64) + 0x428#64) .full kpkClonePtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x430#64) .full 1568#64 ∗
      ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw)
    (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spF, ptsToU64]; sep_perm)
    (initiate_coins_all_b88_to_fac (rb0 := rb0) (rb := rB88) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x9c0#64) .full bundle.kyberPreKeyPublicRaw ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1604#64) 1596 ∗
        ptsToUninit (spF + 0x1c40#64) 32 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
        m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le (by omega)
      rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsM)
      fun rFac hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd => ?_)
  have h60_eq : (ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8) =
      (ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4) := by
    rw [ptsToUninit_add (addr := spF + 0x60#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := spF + 0x68#64) (m := 4) (n := 4) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64) (m := 0x58) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine reaches_apply_sub (Entails.of_eq h60_eq.symm) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let KeepShared := ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
    InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗
    SavedRegs96 (spF + 0x1c90#64) rb0 ∗
    CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (initiate_encaps_fac_to_102c (rb0 := rb0) (rFac := rFac) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (KeepEnc := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x930#64) 100 ∗ ptsToUninit (spF + 0x994#64) 0x2c ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
        ptsToUninit (spF + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
        m.Block secBuf 192 ∗ KeepShared)
      sretPtr bundle.kyberPreKeyPublicRaw tape1 hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len hpa3 hsa3
      hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd
      fun ctPtr ctLen ctBuf ssBuf paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd hpaS hsaS
        hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd => ?_)
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  exact Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (initiate_post_serialize_102c_to_109c (rb0 := rb0) (rSer := rSer) (rem := rem) (paS := paS) (saS := saS)
      (Rest := BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ KeepShared)
      sretPtr ctPtr ctLen ctBuf ssBuf secBuf bundle.kyberPreKeyPublicRaw ctBs ssBs dh1 dh2 dh3 dh4Opt
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
      hct_ne hss_ne hss_bnd hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd
      fun rEnd hspE h19E h20E h21E h29E hsimdE =>
        Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
          (hok ctPtr ctLen paS saS rEnd hterm hct_len hss_len hpaS hsaS hspE h19E h20E h21E h29E hsimdE))

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3b
