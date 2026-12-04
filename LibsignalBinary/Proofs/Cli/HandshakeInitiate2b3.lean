/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams

/-!
# `libsignal_cli_handshake::initiate` Step 3c (`+0x109c..+0x12e8`) (`Cli.HandshakeInitiate2b3`)

Proves `spqr::initial_state` branch handling, `alloc::fmt::format_inner` error conversion into
`initiate_err_12c0`, and combined `initiate_step_109c_to_12e8` (`+0x109c..+0x12e8`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToU128
  ptsToU32 ptsToUninit pure_sepConj_elim_left emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists sepExists_sepConj_left ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error)
open LibsignalBinary.Generated.Cli (str1_1_off3d5Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own SignalProtocolErrorAnyOwn
  PublicKeyAt KeyPairAt ChainKeyAt ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  PreKeyBundleData HandshakeKeysAt PollReadyUnitResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  spqrErrorFmtSym BoxSliceRegsOwn CreateChainResultOwn SpqrErrorOwn SpqrParamsOwn SpqrByteVecResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  allocFmtFormatInnerErrSpec_frameX16 allocFmtFormatInnerErrSpec_frameX30
  spqrInitialStateRes spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  SpqrErrorRest spqrErrorOwn_to_chunks spqrErrorOwn_of_chunks
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 reaches_materialize_uninit relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  speOwn_to_any spe_withString_own reaches_forget_u64
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initSpqrParams hrm_ctx_cst8_off48_u64 InitiateLocals InitiateWakerSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap
  split_ptsTo_40_5x64 pack_leBytes64_5
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (
  InitiateParams75c reaches_forget_keyPair initiate_err_12c0
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3c (
  reaches_forget_ptsTo_at reaches_forget_u32 split24_3x64 pack_leBytes64_3
  params75c_spk408_selfS_lens pack64_lo32 pack64_hi32 split_createChain_ok
  reaches_open_spqrErrorOwn fold_spqrParamsOwn reaches_forget_spqrParams
  initiate_rearrange_keys_109c_to_1114 initiate_sendkp_create_chain_1114_to_118c
)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrInitialState_not_invalidParams)

attribute [local simp]
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
  allocFmtFormatInnerErrSpec_frameX16 allocFmtFormatInnerErrSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) : Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

/-! ## 1. Stage 3c3 (`+0x1264..+0x12e8`): `spqr::initial_state` Branch & `format_inner` Error -/

private theorem reaches_forget_chainKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (ck : ChainKey)
    (hperm : P ⊢ ChainKeyAt p .full ck ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 36 ∗ R) post) : Reaches onExit pc P post := by
  have h1 : ChainKeyAt p .full ck ⊢ ptsTo p .full (keyToBytes32 ck.key) ∗ ptsToU32 (p + 0x20#64) .full ck.index := by
    dsimp only [ChainKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl
  refine reaches_apply_sub h1 hperm ?_
  refine reaches_forget_ptsTo_at p 32 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32]) ?_
  refine reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 32 4 (by decide) (by sep_perm) hk

private theorem hsp_fmt_entails (spF : BitVec 64) :
    (ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ptsToUninit (spF + 0x8d0#64) 36 ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 32 ∗
      ptsToUninit (spF + 0x920#64) 36 ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗ ptsToUninit (spF + 0x9c0#64) 64 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
      ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1600#64) 0x28 ∗ ptsToUninit (spF + 0x1628#64) 0x618 ∗ ptsToUninit (spF + 0x1c40#64) 32 ∗
      ptsToUninit (spF + 0x1c60#64) 0x30) ⊢
    ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 0x100 ∗
      ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 8 ∗ ptsToUninit (spF + 0x9b8#64) 0x628 ∗ ptsToUninit (spF + 0x1000#64) 0x608 ∗
      ptsToUninit (spF + 0x1608#64) 24 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗ ptsToUninit (spF + 0x1630#64) 0x660 := by
  have hlhs : (ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ptsToUninit (spF + 0x8d0#64) 36 ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 32 ∗
      ptsToUninit (spF + 0x920#64) 36 ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗ ptsToUninit (spF + 0x9c0#64) 64 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0) =
      ptsToUninit (spF + 0x5f0#64) 0x9f0 := by
    rw [ptsToUninit_add (addr := spF + 0x5f0#64) (m := 0x2e0) (n := 0x710) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x2e0#64) (m := 36) (n := 0x6ec) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x2e0#64) + 36#64) (m := 0x0c) (n := 0x6e0) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x2e0#64) + 36#64) + 0x0c#64) (m := 32) (n := 0x6c0) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x2e0#64) + 36#64) + 0x0c#64) + 32#64) (m := 36) (n := 0x69c) (by decide), ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x2e0#64) + 36#64) + 0x0c#64) + 32#64) + 36#64) (m := 0x7c) (n := 0x620) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x2e0#64) + 36#64) + 0x0c#64) + 32#64) + 36#64) + 0x7c#64) (m := 64) (n := 0x5e0) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hlhs2 : (ptsToUninit (spF + 0x1000#64) 0x600 ∗ (ptsToUninit (spF + 0x1600#64) 0x28 ∗
      (ptsToUninit (spF + 0x1628#64) 0x618 ∗ (ptsToUninit (spF + 0x1c40#64) 32 ∗ ptsToUninit (spF + 0x1c60#64) 0x30)))) =
      ptsToUninit (spF + 0x1000#64) 0xc90 := by
    rw [ptsToUninit_add (addr := spF + 0x1000#64) (m := 0x600) (n := 0x690) (by decide),
      ptsToUninit_add (addr := (spF + 0x1000#64) + 0x600#64) (m := 0x28) (n := 0x668) (by decide),
      ptsToUninit_add (addr := ((spF + 0x1000#64) + 0x600#64) + 0x28#64) (m := 0x618) (n := 0x50) (by decide),
      ptsToUninit_add (addr := (((spF + 0x1000#64) + 0x600#64) + 0x28#64) + 0x618#64) (m := 32) (n := 0x30) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrhs1 : ptsToUninit (spF + 0x5f0#64) 0x9f0 =
      (ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 0x100 ∗
        ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 8 ∗ ptsToUninit (spF + 0x9b8#64) 0x628) := by
    rw [ptsToUninit_add (m := 0x2a0) (n := 0x750) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x2a0#64) (m := 8) (n := 0x748) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x2a0#64) + 8#64) (m := 8) (n := 0x740) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) (m := 0x100) (n := 0x640) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) (m := 16) (n := 0x630) (by decide), ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) (m := 8) (n := 0x628) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrhs2 : ptsToUninit (spF + 0x1000#64) 0xc90 =
      (ptsToUninit (spF + 0x1000#64) 0x608 ∗ ptsToUninit (spF + 0x1608#64) 24 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗ ptsToUninit (spF + 0x1630#64) 0x660) := by
    rw [ptsToUninit_add (m := 0x608) (n := 0x688) (by decide),
      ptsToUninit_add (addr := (spF + 0x1000#64) + 0x608#64) (m := 24) (n := 0x670) (by decide),
      ptsToUninit_add (addr := ((spF + 0x1000#64) + 0x608#64) + 24#64) (m := 16) (n := 0x660) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ptsToUninit (spF + 0x8d0#64) 36 ∗
      ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 32 ∗ ptsToUninit (spF + 0x920#64) 36 ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
      ptsToUninit (spF + 0x9c0#64) 64 ∗ ptsToUninit (spF + 0xa00#64) 0x5e0) ∗ _) ?_
  rw [hlhs, hlhs2, hrhs1, hrhs2]; sep_perm

private theorem hm_all_entails (spF : BitVec 64) :
    (ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 8 ∗ ptsToUninit (spF + 0x898#64) 8 ∗
      ptsToUninit (spF + 0x8a0#64) 0x100 ∗ ptsToUninit (spF + 0x9a0#64) 16 ∗ ptsToUninit (spF + 0x9b0#64) 8 ∗ ptsToUninit (spF + 0x9b8#64) 0x628 ∗
      ptsToUninit (spF + 0xfe0#64) 8 ∗ ptsToUninit (spF + 0xfe8#64) 24 ∗ ptsToUninit (spF + 0x1000#64) 0x608 ∗ ptsToUninit (spF + 0x1608#64) 24 ∗
      ptsToUninit (spF + 0x1620#64) 16 ∗ ptsToUninit (spF + 0x1630#64) 0x660) ⊢ ptsToUninit (spF + 0x5f0#64) 0x16a0 := by
  rw [ptsToUninit_add (addr := spF + 0x5f0#64) (m := 0x2a0) (n := 0x1400) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x2a0#64) (m := 8) (n := 0x13f8) (by decide),
    ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x2a0#64) + 8#64) (m := 8) (n := 0x13f0) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) (m := 0x100) (n := 0x12f0) (by decide),
    ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) (m := 16) (n := 0x12e0) (by decide), ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) (m := 8) (n := 0x12d8) (by decide),
    ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) + 8#64) (m := 0x628) (n := 0xcb0) (by decide),
    ptsToUninit_add (addr := (((((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) + 8#64) + 0x628#64) (m := 8) (n := 0xca8) (by decide),
    ptsToUninit_add (addr := ((((((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) + 8#64) + 0x628#64) + 8#64) (m := 24) (n := 0xc90) (by decide),
    ptsToUninit_add (addr := (((((((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) + 8#64) + 0x628#64) + 8#64) + 24#64) (m := 0x608) (n := 0x688) (by decide),
    ptsToUninit_add (addr := ((((((((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) + 8#64) + 0x628#64) + 8#64) + 24#64) + 0x608#64) (m := 24) (n := 0x670) (by decide),
    ptsToUninit_add (addr := (((((((((((spF + 0x5f0#64) + 0x2a0#64) + 8#64) + 8#64) + 0x100#64) + 16#64) + 8#64) + 0x628#64) + 8#64) + 24#64) + 0x608#64) + 24#64) (m := 16) (n := 0x660) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
private theorem post_spqr_ok_1264_to_12e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rest : SepProp} {rb0 rS : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rS.sp = rb0.sp - 7408#64) (hx19 : rS.x19 = sretPtr)
    (hx20 : rS.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rS.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx24 : rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rS)
    (hk : ∀ (r9 : MachineRegs), r9.sp = rb0.sp - 7408#64 → r9.x19 = sretPtr →
      r9.x20 = (rb0.sp - 7408#64) + 0x348#64 → r9.x21 = (rb0.sp - 7408#64) + 0x388#64 →
      r9.x24 = (rb0.sp - 7408#64) + 0x1c40#64 → r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x2c ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
      (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 7408#64) rem ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x900#64) 32 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 0x28 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ Rest) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hctx hsp hx19 hx20 hx21 hx24 hx29 hsimd; bv_omega
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hspF_al
  have hm8f4 : (ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x900#64) 32) =
      ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x2c := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x8f4#64) (m := 0x0c) (n := 32) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hm1000 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 0x28 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1000#64) (m := 0x600) (n := 0x640) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x1000#64) + 0x600#64) (m := 0x28) (n := 0x618) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hm8f4]; refine reaches_apply_sub hm1000 (by sep_frame; exact Entails.rfl) ?_
  let rS1 : MachineRegs := { rS with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rS rS1 (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [rS1]; sym_steps to 0x12e8; sym_bind_regs r9
  exact Reaches.mono_pre (by sep_perm) (hk r9 rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

private theorem reaches_unpack_spqrError {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (err : Error)
    (hpull : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ c0 c1 : List (BitVec 8), c0.length = 16 → c1.length = 8 →
      Reaches onExit pc (ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗ SpqrErrorRest err (c0 ++ c1) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (spqrErrorOwn_to_chunks ptr err))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c0 => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun c1 => ?_
  simp only [sepConj_assoc]; exact Reaches.pure_left fun ⟨hc0, hc1⟩ => hk c0 c1 hc0 hc1

set_option maxHeartbeats 400000 in
private theorem initiate_post_spqr_1264_to_12e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 rS : MachineRegs} {rem pa6 sa6 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np3 : BitVec 64)
    {dqTape : Dfrac} (ctBs pqrKey sendRk tape3 : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpqr32 : pqrKey.length = 32) (hsrk32 : sendRk.length = 32) (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6)
    (hsp : rS.sp = rb0.sp - 7408#64) (hx19 : rS.x19 = sretPtr)
    (hx20 : rS.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rS.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (hx23 : rS.x23 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx24 : rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64) (hx29 : rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rS)
    (herr : (∃ err, spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error err) →
      ∀ pa' sa', pa6 - pops.callPhys ≤ pa' → sa6 - pops.callSlots ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗
        CoinsState pl dqTape np3 tape3 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ pqState (r9 : MachineRegs),
      let spF := rb0.sp - 7408#64
      spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x348#64 →
      r9.x21 = spF + 0x388#64 → r9.x24 = spF + 0x1c40#64 → r9.x29 = spF + 0x1c90#64 →
      SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
          ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
          ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
          KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
          ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
          ptsToUninit (spF + 0x1000#64) 0xc40 ∗ ptsTo (spF + 0x1c40#64) .full sendRk ∗
          ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
      (ctx ∗ regsOwn rS ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
        ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x0c ∗
        ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗
        KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
        SpqrByteVecResultOwn m.Block (spF + 0xfe0#64) .full
          (spqrInitialStateRes F K (initSpqrParams pqrKey selfS)) ∗
        SpqrParamsOwn (spF + 0x1600#64) (spF + 0x900#64) .full .full (initSpqrParams pqrKey selfS) ∗
        ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1628#64) 0x618 ∗
        ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_fmt := hpl.no_veneers handshakeInitiateAtom.id 0x12a4
  have _ := hcode; have _ := hv_fmt; have _ := hpa6; have _ := hsa6; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by clear herr hok hproto hs hctx hm hpl; dsimp only [spF]; bv_omega
  have _ := hspF_al
  refine reaches_forget_spqrParams (p := spF + 0x1600#64) (authPtr := spF + 0x900#64)
    selfS hpqr32 (by sep_frame; exact Entails.rfl) ?_
  cases hres : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) with
  | ok pqState =>
    dsimp only [SpqrByteVecResultOwn]; sym_open_inv as ⟨_⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (post_spqr_ok_1264_to_12e8 (rem := rem)
        (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗
          ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ChainKeyAt (spF + 0x920#64) .full sendCk ∗
          ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗
          ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗
          ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
        sretPtr hctx hsp0 hf_le hsp hx19 hx20 hx21 hx24 hx29 hsimd
        fun r9 hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9 =>
          Reaches.mono_pre (by dsimp only [spF]; sep_perm)
            (hok pqState r9 hres hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9))
  | error err =>
    dsimp only [SpqrByteVecResultOwn]; sym_open_inv as ⟨_⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_unpack_spqrError (spF + 0xfe8#64) err (by sep_frame; exact Entails.rfl)
      fun c0 c1 hc0 hc1 => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hc0_w : leBytes128 (word128OfBytesLE c0 0) = c0 := by
      rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hc1_w : leBytes64 (word64OfBytesLE c1 0) = c1 := by
      rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hc0_u128 : ptsTo (spF + 0xfe8#64) .full c0 = ptsToU128 (spF + 0xfe8#64) .full (word128OfBytesLE c0 0) := by dsimp only [ptsToU128]; rw [hc0_w]
    have hc1_u64 : ptsTo (spF + 0xff8#64) .full c1 = ptsToU64 (spF + 0xff8#64) .full (word64OfBytesLE c1 0) := by dsimp only [ptsToU64]; rw [hc1_w]
    sep_rw [Entails.of_eq hc0_u128]; sep_rw [Entails.of_eq hc1_u64]
    refine reaches_forget_chainKey (spF + 0x8d0#64) ck (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_chainKey (spF + 0x920#64) sendCk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_keyPair (spF + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at (spF + 0x1c40#64) 32 (by sep_frame; exact Entails.rfl) hsrk32 ?_
    refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x70#64) 8 8 (by decide)
      (by rw [show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (hsp_fmt_entails spF) (by sep_frame; exact Entails.rfl) ?_
    let rS2 : MachineRegs := { rS with sp := spF, x19 := sretPtr, x22 := spF + 0xfe0#64, x23 := spF + 0x1600#64 }
    rw [regs_eq_of_fields rS rS2 (h19 := hx19) (h22 := hx22) (h23 := hx23) (hsp := hsp)]
    dsimp only [rS2, spF]; sym_steps to 0x12a4; sym_bind_regs rFmt
    have hargs_pair := ptsToU64_pair_eq ((rb0.sp - 7408#64) + 0x890#64)
      ((rb0.sp - 7408#64) + 0x9a0#64) (pl.symAddr spqrErrorFmtSym)
    dsimp only [ptsToU64] at hargs_pair; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hargs_pair
    have herr_pack :
        (ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full c0 ∗
          ptsTo (((rb0.sp - 7408#64) + 0x9a0#64) + 16#64) .full c1 ∗
          SpqrErrorRest err (c0 ++ c1)) ⊢
        SpqrErrorOwn ((rb0.sp - 7408#64) + 0x9a0#64) .full err :=
      spqrErrorOwn_of_chunks ((rb0.sp - 7408#64) + 0x9a0#64) err c0 c1
        (by clear herr hok hproto hs hctx hm hpl; bv_omega) hc0 hc1
    have h9b0_eq : (rb0.sp - 7408#64) + 0x9b0#64 = ((rb0.sp - 7408#64) + 0x9a0#64) + 16#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hargs_pair]
    refine Reaches.mono_pre (by rw [hc0_w, hc1_w, h9b0_eq]; sep_rw [herr_pack]; exact Entails.rfl) ?_
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.alloc_format_inner_err_ok (pl.atomAddr str1_1_off3d5Atom.id)
      ((rb0.sp - 7408#64) + 0x890#64) ((rb0.sp - 7408#64) + 0x9a0#64)
      ((rb0.sp - 7408#64) + 0x1608#64) .full err pa6 sa6 (Or.inl rfl)
      (by cases hc : err with | invalidParams m => exact False.elim (spqrInitialState_not_invalidParams F K (initSpqrParams pqrKey selfS) hres m hc) | _ => trivial))
    have hcsFmt := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨fmtBytes, pa', sa', hpa', hsa'⟩
    refine reaches_open_spqrErrorOwn (ptr := (rb0.sp - 7408#64) + 0x9a0#64) err
      (by sep_frame; exact Entails.rfl) fun errBs9a0 herr9a0 => ?_
    refine reaches_apply_sub (reloc_vecU8 m.Block .full fmtBytes
      ((rb0.sp - 7408#64) + 0x1608#64) (sretPtr + 8#64) (by clear herr hok hproto hs hctx hm hpl; bv_omega)) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨vBs, hvBs24⟩
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split24_3x64 ((rb0.sp - 7408#64) + 0x1608#64) hvBs24)]
    refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x1620#64) 16 (by sep_frame; exact Entails.rfl)
      fun tail16 htail16 => ?_
    have ht16 : ptsTo ((rb0.sp - 7408#64) + 0x1620#64) .full tail16 =
        (ptsToU64 ((rb0.sp - 7408#64) + 0x1620#64) .full (word64OfBytesLE tail16 0) ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x1628#64) .full (word64OfBytesLE (tail16.drop 8) 0)) := by
      rw [split_ptsTo_word64 _ (n := 8) htail16, split_ptsTo_word64 _ (n := 0) (by simp [htail16]),
        List.eq_nil_of_length_eq_zero (by simp [htail16] : ((tail16.drop 8).drop 8).length = 0),
        Carbon.ptsTo_nil, sepConj_emp]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq ht16]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x12c0; sym_bind_regs rE
    sep_rw [Entails.of_eq ht16.symm]
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split24_3x64 ((rb0.sp - 7408#64) + 0x1608#64) hvBs24).symm)]
    sep_rw [Entails.of_eq hargs_pair.symm]
    have hfe8_merge : (ptsToU128 ((rb0.sp - 7408#64) + 0xfe8#64) .full (word128OfBytesLE c0 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0xff8#64) .full (word64OfBytesLE c1 0)) =
        ptsTo ((rb0.sp - 7408#64) + 0xfe8#64) .full (c0 ++ c1) := by
      dsimp only [ptsToU128, ptsToU64]; rw [hc0_w, hc1_w]
      have ha := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0xfe8#64) (dq := .full) (bs1 := c0) (bs2 := c1)
        (by rw [hc0, hc1]; clear herr hok hproto hs hctx hm hpl; bv_omega)).symm
      rw [hc0] at ha; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ha
    sep_rw [Entails.of_eq hfe8_merge]
    have h9a0_split : ptsToUninit ((rb0.sp - 7408#64) + 0x9a0#64) 24 =
        (ptsToUninit ((rb0.sp - 7408#64) + 0x9a0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9b0#64) 8) := by
      rw [ptsToUninit_add (m := 16) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x890#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x898#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x9a0#64) 24 (by sep_frame; exact Entails.rfl) herr9a0 ?_
    sep_rw [Entails.of_eq h9a0_split]
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0xfe0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0xfe8#64) 24 (by sep_frame; exact Entails.rfl) (by simp [hc0, hc1]) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1608#64) 24 (by sep_frame; exact Entails.rfl) hvBs24 ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1620#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
    refine reaches_apply_sub (hm_all_entails (rb0.sp - 7408#64)) (by sep_frame; exact Entails.rfl) ?_
    simp only [Nat.reduceAdd]
    have ht16_pack : leBytes64 rE.x24 ++ leBytes64 rE.x21 = tail16 := by
      dsimp only [rE]
      have p0 : leBytes64 (word64OfBytesLE tail16 0) = tail16.take 8 := by
        simpa only [List.drop_zero] using Carbon.Pure.leBytes64_word64OfBytesLE (xs := tail16) (off := 0) (by omega)
      have p1 : leBytes64 (word64OfBytesLE (tail16.drop 8) 0) = tail16.drop 8 := by
        rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := tail16.drop 8) (off := 0) (by simp [htail16]),
          List.drop_zero, List.take_of_length_le (by simp [htail16])]
      rw [p0, p1, List.take_append_drop]
    have hv_pack : leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 = vBs :=
      pack_leBytes64_3 hvBs24
    have hwand_spe :
        (ptsToU64 sretPtr .full rE.x26 ∗ ptsTo (sretPtr + 8#64) .full
          (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21)) ∗
          (ptsTo (sretPtr + 8#64) .full vBs -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes) ⊢
        PollReadyUnitResultOwn m.Block sretPtr false := by
      have hx26 : rE.x26 = speTagBaseWord + BitVec.ofNat 64 0 := by dsimp only [rE, speTagBaseWord]; rfl
      have h40 : leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 =
          vBs ++ tail16 := by
        rw [List.append_assoc (leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28), hv_pack, ht16_pack]
      rw [hx26, h40, ptsTo_append (addr := sretPtr + 8#64) (bs1 := vBs) (bs2 := tail16) (by simp [hvBs24, htail16]),
        show BitVec.ofNat 64 vBs.length = 24#64 by simp [hvBs24],
        show (sretPtr + 8#64) + 24#64 = sretPtr + 32#64 by rw [BitVec.add_assoc]; rfl]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 0) ∗
          (ptsTo (sretPtr + 8#64) .full vBs ∗
            (ptsTo (sretPtr + 8#64) .full vBs -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes)) ∗
          ptsTo (sretPtr + 32#64) .full tail16) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp_swap _ _))) ?_
      exact spe_withString_own m.Block sretPtr 0 fmtBytes tail16 hsret_48 (by decide) htail16
    refine Reaches.mono_pre ?_
      (initiate_err_12c0 (rb := rE) (pa := pa') (sa := sa')
        (Frame := (ptsTo (sretPtr + 8#64) .full vBs -∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes) ∗
          CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen (8#8 :: ctBs)
        ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le (by omega)
        hsret_al hsret_48 hkpk_len rfl rfl (by dsimp only [rE]; decide)
        (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsFmt))
        (by
          refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hwand_spe)
            (Entails.trans ?_ (herr ⟨err, hres⟩ pa' sa' hpa' hsa')))
          sep_perm))
    sep_perm

/-! ## 2. Combined Step 3c (`+0x109c..+0x12e8`): `initiate_step_109c_to_12e8` -/

private theorem hm_5f0_entails (spF : BitVec 64) :
    (ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ptsToUninit (spF + 0x8b0#64) 32 ∗ ptsToUninit (spF + 0x8d0#64) 36 ∗
      ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 32 ∗ ptsToUninit (spF + 0x920#64) 0xa0 ∗
      ptsToUninit (spF + 0x9c0#64) 64 ∗ ptsToUninit (spF + 0xa00#64) 0xc00 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
      ptsToUninit (spF + 0x1604#64) 4 ∗ ptsToUninit (spF + 0x1608#64) 8 ∗ ptsToUninit (spF + 0x1610#64) 40 ∗
      ptsToUninit (spF + 0x1638#64) 16 ∗ ptsToUninit (spF + 0x1648#64) 0x648) ⊢ ptsToUninit (spF + 0x5f0#64) 0x16a0 := by
  rw [ptsToUninit_add (addr := spF + 0x5f0#64) (m := 0x2c0) (n := 0x13e0) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x2c0#64) (m := 32) (n := 0x13c0) (by decide),
    ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x2c0#64) + 32#64) (m := 36) (n := 0x139c) (by decide), ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) (m := 0x0c) (n := 0x1390) (by decide),
    ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) (m := 32) (n := 0x1370) (by decide), ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) (m := 0xa0) (n := 0x12d0) (by decide),
    ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) (m := 64) (n := 0x1290) (by decide), ptsToUninit_add (addr := (((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) + 64#64) (m := 0xc00) (n := 0x690) (by decide),
    ptsToUninit_add (addr := ((((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) + 64#64) + 0xc00#64) (m := 4) (n := 0x68c) (by decide),
    ptsToUninit_add (addr := (((((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) + 64#64) + 0xc00#64) + 4#64) (m := 4) (n := 0x688) (by decide),
    ptsToUninit_add (addr := ((((((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) + 64#64) + 0xc00#64) + 4#64) + 4#64) (m := 8) (n := 0x680) (by decide),
    ptsToUninit_add (addr := (((((((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) + 64#64) + 0xc00#64) + 4#64) + 4#64) + 8#64) (m := 40) (n := 0x658) (by decide),
    ptsToUninit_add (addr := ((((((((((((spF + 0x5f0#64) + 0x2c0#64) + 32#64) + 36#64) + 0x0c#64) + 32#64) + 0xa0#64) + 64#64) + 0xc00#64) + 4#64) + 4#64) + 8#64) + 40#64) (m := 16) (n := 0x648) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem hsp_cc_entails (spF : BitVec 64) :
    (ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ptsToUninit (spF + 0x8b0#64) 32 ∗ ptsToUninit (spF + 0x920#64) 0xa0 ∗
      ptsToUninit (spF + 0xa00#64) 0xc00 ∗ ptsToUninit (spF + 0x1648#64) 0x648) ⊢
    ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ptsToUninit (spF + 0x920#64) 4 ∗ ptsToUninit (spF + 0x924#64) 16 ∗
      ptsToUninit (spF + 0x934#64) 16 ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
      ptsToUninit (spF + 0xfe0#64) 32 ∗ ptsToUninit (spF + 0x1000#64) 0x600 ∗ ptsToUninit (spF + 0x1648#64) 0x5f8 ∗
      ptsToUninit (spF + 0x1c40#64) 4 ∗ ptsToUninit (spF + 0x1c44#64) 16 ∗ ptsToUninit (spF + 0x1c54#64) 8 ∗
      ptsToUninit (spF + 0x1c5c#64) 4 ∗ ptsToUninit (spF + 0x1c60#64) 0x30 := by
  rw [ptsToUninit_add (addr := spF + 0x5f0#64) (m := 0x2c0) (n := 32) (by decide), ptsToUninit_add (addr := spF + 0x920#64) (m := 4) (n := 0x9c) (by decide),
    ptsToUninit_add (addr := (spF + 0x920#64) + 4#64) (m := 16) (n := 0x8c) (by decide), ptsToUninit_add (addr := ((spF + 0x920#64) + 4#64) + 16#64) (m := 16) (n := 0x7c) (by decide),
    ptsToUninit_add (addr := spF + 0xa00#64) (m := 0x5e0) (n := 0x620) (by decide), ptsToUninit_add (addr := (spF + 0xa00#64) + 0x5e0#64) (m := 32) (n := 0x600) (by decide),
    ptsToUninit_add (addr := spF + 0x1648#64) (m := 0x5f8) (n := 0x50) (by decide), ptsToUninit_add (addr := (spF + 0x1648#64) + 0x5f8#64) (m := 4) (n := 0x4c) (by decide),
    ptsToUninit_add (addr := ((spF + 0x1648#64) + 0x5f8#64) + 4#64) (m := 16) (n := 0x3c) (by decide), ptsToUninit_add (addr := (((spF + 0x1648#64) + 0x5f8#64) + 4#64) + 16#64) (m := 8) (n := 0x34) (by decide),
    ptsToUninit_add (addr := ((((spF + 0x1648#64) + 0x5f8#64) + 4#64) + 16#64) + 8#64) (m := 4) (n := 0x30) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem hm1600_entails (spF : BitVec 64) :
    (ptsToUninit (spF + 0x1600#64) 4 ∗ ptsToUninit (spF + 0x1604#64) 4 ∗ ptsToUninit (spF + 0x1608#64) 16 ∗
      ptsToUninit (spF + 0x1618#64) 8 ∗ ptsToUninit (spF + 0x1620#64) 8 ∗ ptsToUninit (spF + 0x1628#64) 16 ∗
      ptsToUninit (spF + 0x1638#64) 16 ∗ ptsToUninit (spF + 0x1648#64) 0x5f8) ⊢
    ptsToUninit (spF + 0x1600#64) 8 ∗ ptsToUninit (spF + 0x1608#64) 8 ∗ ptsToUninit (spF + 0x1610#64) 4 ∗
      ptsToUninit (spF + 0x1614#64) 4 ∗ ptsToUninit (spF + 0x1618#64) 8 ∗ ptsToUninit (spF + 0x1620#64) 4 ∗
      ptsToUninit (spF + 0x1624#64) 4 ∗ ptsToUninit (spF + 0x1628#64) 0x618 := by
  have hl : (ptsToUninit (spF + 0x1600#64) 4 ∗ (ptsToUninit (spF + 0x1604#64) 4 ∗ (ptsToUninit (spF + 0x1608#64) 16 ∗
      (ptsToUninit (spF + 0x1618#64) 8 ∗ (ptsToUninit (spF + 0x1620#64) 8 ∗ (ptsToUninit (spF + 0x1628#64) 16 ∗
      (ptsToUninit (spF + 0x1638#64) 16 ∗ ptsToUninit (spF + 0x1648#64) 0x5f8))))))) = ptsToUninit (spF + 0x1600#64) 0x640 := by
    rw [ptsToUninit_add (addr := spF + 0x1600#64) (m := 4) (n := 0x63c) (by decide), ptsToUninit_add (addr := (spF + 0x1600#64) + 4#64) (m := 4) (n := 0x638) (by decide),
      ptsToUninit_add (addr := ((spF + 0x1600#64) + 4#64) + 4#64) (m := 16) (n := 0x628) (by decide), ptsToUninit_add (addr := (((spF + 0x1600#64) + 4#64) + 4#64) + 16#64) (m := 8) (n := 0x620) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x1600#64) + 4#64) + 4#64) + 16#64) + 8#64) (m := 8) (n := 0x618) (by decide), ptsToUninit_add (addr := (((((spF + 0x1600#64) + 4#64) + 4#64) + 16#64) + 8#64) + 8#64) (m := 16) (n := 0x608) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x1600#64) + 4#64) + 4#64) + 16#64) + 8#64) + 8#64) + 16#64) (m := 16) (n := 0x5f8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr : ptsToUninit (spF + 0x1600#64) 0x640 =
      (ptsToUninit (spF + 0x1600#64) 8 ∗ ptsToUninit (spF + 0x1608#64) 8 ∗ ptsToUninit (spF + 0x1610#64) 4 ∗ ptsToUninit (spF + 0x1614#64) 4 ∗
        ptsToUninit (spF + 0x1618#64) 8 ∗ ptsToUninit (spF + 0x1620#64) 4 ∗ ptsToUninit (spF + 0x1624#64) 4 ∗ ptsToUninit (spF + 0x1628#64) 0x618) := by
    rw [ptsToUninit_add (m := 8) (n := 0x638) (by decide), ptsToUninit_add (addr := (spF + 0x1600#64) + 8#64) (m := 8) (n := 0x630) (by decide),
      ptsToUninit_add (addr := ((spF + 0x1600#64) + 8#64) + 8#64) (m := 4) (n := 0x62c) (by decide), ptsToUninit_add (addr := (((spF + 0x1600#64) + 8#64) + 8#64) + 4#64) (m := 4) (n := 0x628) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x1600#64) + 8#64) + 8#64) + 4#64) + 4#64) (m := 8) (n := 0x620) (by decide), ptsToUninit_add (addr := (((((spF + 0x1600#64) + 8#64) + 8#64) + 4#64) + 4#64) + 8#64) (m := 4) (n := 0x61c) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x1600#64) + 8#64) + 8#64) + 4#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x618) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hl, hr]; exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem step_cc_err_load_118c_to_12c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rest : SepProp} {rb0 rB : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr wSpe : BitVec 64) {bs40 : List (BitVec 8)}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hl40 : bs40.length = 40) (hspB : rB.sp = rb0.sp - 7408#64) (h19B : rB.x19 = sretPtr) (hsimdB : SimdCsEq rb0 rB)
    (hk : ∀ (rE : MachineRegs), rE.sp = rb0.sp - 7408#64 → rE.x19 = sretPtr → rE.x26 = wSpe →
      leBytes64 rE.x27 ++ leBytes64 rE.x25 ++ leBytes64 rE.x28 ++ leBytes64 rE.x24 ++ leBytes64 rE.x21 = bs40 →
      SimdCsEq rb0 rE → Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12c0#64)
        (ctx ∗ regsOwn rE ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x1600#64) .full 1#32 ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full wSpe ∗ ptsTo ((rb0.sp - 7408#64) + 0x1610#64) .full bs40 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x118c#64)
      (ctx ∗ regsOwn rB ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToU32 ((rb0.sp - 7408#64) + 0x1600#64) .full 1#32 ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x1608#64) .full wSpe ∗ ptsTo ((rb0.sp - 7408#64) + 0x1610#64) .full bs40 ∗ Rest) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hctx hspB h19B hsimdB; bv_omega
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hspF_al
  let rB0 : MachineRegs := { rB with sp := rb0.sp - 7408#64, x19 := sretPtr }
  rw [regs_eq_of_fields rB rB0 (h19 := h19B) (hsp := hspB)]; dsimp only [rB0]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 ((rb0.sp - 7408#64) + 0x1610#64) hl40)]
  sym_steps to 0x12c0; sym_bind_regs rE
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split_ptsTo_40_5x64 ((rb0.sp - 7408#64) + 0x1610#64) hl40).symm)]
  exact Reaches.mono_pre (by sep_perm) (hk rE rfl rfl rfl (pack_leBytes64_5 hl40) (simdCsEq_v8_15 hsimdB))

set_option maxHeartbeats 400000 in
private theorem step_spqr_init_1220_to_1264 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Rest : SepProp} {rb0 rAfterCp : MachineRegs} {rem pa5 sa5 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (pqrKey padSpqr : List (BitVec 8)) (selfS : Bool)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpqr32 : pqrKey.length = 32) (hpadSpqr : padSpqr.length = 4) (hpa5 : pops.callPhys ≤ pa5) (hsa5 : pops.callSlots ≤ sa5)
    (hsp : rAfterCp.sp = rb0.sp - 7408#64) (hx0 : rAfterCp.x0 = if selfS then 0xffffffff#64 else 25000#64) (hx1 : rAfterCp.x1 = 2000#64)
    (hx19 : rAfterCp.x19 = sretPtr) (hx20 : rAfterCp.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rAfterCp.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rAfterCp.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (hx24 : rAfterCp.x24 = (rb0.sp - 7408#64) + 0x1c40#64)
    (hx29 : rAfterCp.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rAfterCp)
    (hk : ∀ pa6 sa6 (rS : MachineRegs), pa5 - pops.callPhys ≤ pa6 → sa5 - pops.callSlots ≤ sa6 →
      rS.sp = rb0.sp - 7408#64 → rS.x19 = sretPtr → rS.x20 = (rb0.sp - 7408#64) + 0x348#64 → rS.x21 = (rb0.sp - 7408#64) + 0x388#64 →
      rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rS.x23 = (rb0.sp - 7408#64) + 0x1600#64 → rS.x24 = (rb0.sp - 7408#64) + 0x1c40#64 →
      rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rS →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1264#64)
        (ctx ∗ regsOwn rS ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          SpqrByteVecResultOwn m.Block ((rb0.sp - 7408#64) + 0xfe0#64) .full (spqrInitialStateRes F K (initSpqrParams pqrKey selfS)) ∗
          SpqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) .full .full (initSpqrParams pqrKey selfS) ∗
          m.Heap pa6 sa6 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1220#64)
      (ctx ∗ regsOwn rAfterCp ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsTo ((rb0.sp - 7408#64) + 0x900#64) .full pqrKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1624#64) .full padSpqr ∗
        m.Heap pa5 sa5 ∗ Rest) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hproto hctx hpl hsp hx0 hx1 hx19 hx20 hx21 hx22 hx24 hx29 hsimd; bv_omega
  have hbnds : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 40 ≤ 2 ^ 64 ∧ (rb0.sp - 7408#64) + 0x900#64 ≠ 0#64 ∧
      ((rb0.sp - 7408#64) + 0x900#64).toNat + 32 ≤ 2 ^ 64 ∧ (rb0.sp - 7408#64) + 0x1600#64 ≠ 0#64 ∧
      ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 ∧ (rb0.sp - 7408#64) + 0xfe0#64 ≠ 0#64 ∧
      ((rb0.sp - 7408#64) + 0xfe0#64).toNat % 8 = 0 ∧ ((rb0.sp - 7408#64) + 0xfe0#64).toNat + 0x20 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hsp hx0 hx1 hx19 hx20 hx21 hx22 hx24 hx29 hsimd; bv_omega
  rcases hbnds with ⟨h1600_40, h900_ne, h900_32, h1600_ne, h1600_al, hfe0_ne, hfe0_al, hfe0_32⟩
  have hauth_lt : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  have _ := h1600_ne; have _ := h1600_al; have _ := hfe0_ne; have _ := hfe0_al; have _ := hfe0_32; have _ := hauth_lt
  have hcode := hrm_ctx_initiate hctx; have hv_is := hpl.no_veneers handshakeInitiateAtom.id 0x1260
  have _ := hcode; have _ := hv_is; have _ := hrem; have _ := hpa5; have _ := hsa5; have _ := hspF_al
  refine reaches_pers_extract (hrm_ctx_cst8_off48_u64 hctx) ?_
  let rA' : MachineRegs := { rAfterCp with sp := rb0.sp - 7408#64, x0 := if selfS then 0xffffffff#64 else 25000#64, x1 := 2000#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x22 := (rb0.sp - 7408#64) + 0xfe0#64, x24 := (rb0.sp - 7408#64) + 0x1c40#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rAfterCp rA' (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [rA']; sym_steps to 0x1260
  have hw0_spqr : BitVec.truncate 32 (if selfS then 0xffffffff#64 else 25000#64) = if selfS then 0xffffffff#32 else 25000#32 := by cases selfS <;> rfl
  rw [hw0_spqr]
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using fold_spqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) selfS h1600_40 hpadSpqr h900_ne hpqr32 h900_32) (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.spqr_initial_state_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5)
  have hcsIs := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩; sym_bind_regs rS
  exact Reaches.mono_pre (by sep_perm) (hk pa6 sa6 rS hpa6 hsa6 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsIs))

set_option maxHeartbeats 400000 in
theorem initiate_step_109c_to_12e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r8 : MachineRegs} {rem pa4 sa4 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np2 : BitVec 64)
    {dqTape : Dfrac} (ctBs rk pqrKey tape2 : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) (ck : ChainKey)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa4 : 3 * pops.callPhys ≤ pa4) (hsa4 : 3 * pops.callSlots ≤ sa4)
    (hsp : r8.sp = rb0.sp - 7408#64) (hx19 : r8.x19 = sretPtr) (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (herr :
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      ((∃ e, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .error e) ∨
        (∃ sendRk sendCk e, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
          spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error e)) →
      ∀ pa' sa', pa4 - 3 * pops.callPhys ≤ pa' → sa4 - 3 * pops.callSlots ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ (sendRk pqState : List (BitVec 8)) (sendCk : ChainKey) pa6 sa6 (r9 : MachineRegs),
      let spF := rb0.sp - 7408#64; let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) →
      spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState →
      sendRk.length = 32 → pa4 - 2 * pops.callPhys ≤ pa6 → sa4 - 2 * pops.callSlots ≤ sa6 →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x348#64 → r9.x21 = spF + 0x388#64 →
      r9.x24 = spF + 0x1c40#64 → r9.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12e8#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗ ptsToUninit (spF + 0x8f4#64) 0x2c ∗
          ChainKeyAt (spF + 0x920#64) .full sendCk ∗ ptsToUninit (spF + 0x944#64) 0x7c ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0x5e0 ∗
          ptsToU64 (spF + 0xfe0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfe8#64) .full pqState ∗ ptsToUninit (spF + 0x1000#64) 0xc40 ∗
          ptsTo (spF + 0x1c40#64) .full sendRk ∗ ptsToUninit (spF + 0x1c60#64) 0x30 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x340 ∗ HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x994#64) 0x12fc ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_cp := hpl.no_veneers handshakeInitiateAtom.id 0x121c; have _ := hcode; have _ := hv_cp; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by clear herr hok hproto hs hctx hm hpl; dsimp only [spF]; bv_omega
  have h920_36 : (spF + 0x920#64).toNat + 36 ≤ 2 ^ 64 := by clear herr hok hproto hs hctx hm hpl; dsimp only [spF]; bv_omega
  have _ := hspF_al
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_rearrange_keys_109c_to_1114 (rb0 := rb0) (r8 := r8) (rem := rem) (dqTape := dqTape)
      (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame)
      sretPtr np2 rk pqrKey tape2 ck hpl hctx hsp0 hf_le (by omega) hsp hx19 hx20 hx21 hx29 hsimd
      fun rA hrk32 hpqr32 hspA h19A h20A h21A h25A h29A hsimdA => ?_)
  refine reaches_apply_sub (params75c_spk408_selfS_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_sendkp_create_chain_1114_to_118c (rb0 := rb0) (rA := rA) (rem := rem) (pa4 := pa4) (sa4 := sa4)
      (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
        ((PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
        ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CoinsState pl dqTape (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) ∗ Frame)
      sretPtr rk tape2 bundle.signedPreKeyPublic hpl hctx hproto hsp0 hf_le (by omega) hrk32 (by omega) (by omega) hspA h19A h20A h21A h25A h29A hsimdA
      fun pa5 sa5 rB hpa5 hsa5 hspB h19B h20B h21B h22B h23B h25B h26B h29B hsimdB => ?_)
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
  cases hcc : pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
  | error ccErr =>
    refine reaches_apply_sub (sepImp_mp_swap
      (PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8))
      (InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨pad4, tail16, _, hlpad4, hltail16⟩
    refine reaches_apply_sub (Entails.trans speOwn_to_any (relocHead_speAny m.Block ((rb0.sp - 7408#64) + 0x1608#64) sretPtr hsret_48))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
      (step_cc_err_load_118c_to_12c0 (rem := rem)
        (Rest := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗ ptsToUninit (spF + 0x8b0#64) 32 ∗ ptsToUninit (spF + 0x920#64) 0xa0 ∗
          KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0xc00 ∗ ptsTo (spF + 0x1604#64) .full pad4 ∗
          ptsTo (spF + 0x1638#64) .full tail16 ∗ ptsToUninit (spF + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
          ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr wSpe hctx hsp0 hf_le hl40 hspB h19B hsimdB
        fun rE hspE h19E hx26E hbs40E hsimdE => ?_)
    dsimp only [spF]
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x70#64) 8 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x70#64) + 8#64 = (rb0.sp - 7408#64) + 0x78#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_chainKey ((rb0.sp - 7408#64) + 0x8d0#64) ck (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x900#64) 32 (by sep_frame; exact Entails.rfl) hpqr32 ?_
    refine reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x9c0#64) sendKp (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1604#64) 4 (by sep_frame; exact Entails.rfl) hlpad4 ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1610#64) 40 (by sep_frame; exact Entails.rfl) hl40 ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1638#64) 16 (by sep_frame; exact Entails.rfl) hltail16 ?_
    refine reaches_apply_sub (hm_5f0_entails (rb0.sp - 7408#64)) (by sep_frame; exact Entails.rfl) ?_
    simp only [Nat.reduceAdd]
    refine Reaches.mono_pre ?_
      (initiate_err_12c0 (rb := rE) (pa := pa5) (sa := sa5)
        (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen (8#8 :: ctBs)
        ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le (by omega)
        hsret_al hsret_48 hkpk_len hspE h19E (hx26E ▸ hwSpe.2) hsimdE
        (by
          rw [hx26E, hbs40E]
          exact Entails.trans (by sep_perm : _ ⊢
              ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
                ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗
              CoinsState pl dqTape np3 tape3 ∗ m.Heap pa5 sa5 ∗ Frame)
            (Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _))
              (herr (Or.inl ⟨ccErr, hcc⟩) pa5 sa5 (by omega) (by omega)))))
    sep_perm
  | ok pair =>
    rcases pair with ⟨sendRk, sendCk⟩
    dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨_, hsrk32⟩
    obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ :=
      split_createChain_ok (spF + 0x1600#64) (spF + 0x1c40#64) (spF + 0x920#64) sendCk hsrk32 h920_36
    refine reaches_apply_sub hsrc_cc (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (hsp_cc_entails (rb0.sp - 7408#64)) (by sep_frame; exact Entails.rfl) ?_
    let rB' : MachineRegs := { rB with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0xfe0#64, x25 := spF + 0x8b0#64, x26 := spF + 0x1600#64, x29 := spF + 0x1c90#64 }
    rw [regs_eq_of_fields rB rB'
      (h19 := h19B) (h20 := h20B) (h21 := h21B) (h22 := h22B) (h25 := h25B)
      (h26 := h26B) (h29 := h29B) (hsp := hspB)]
    dsimp only [rB', spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x121c; sym_bind_regs rCp
    rw [pack64_lo32 w28 ck0, pack64_hi32 w28 ck0]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_srk hdst_sck
    refine reaches_apply_sub hdst_srk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hdst_sck (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
      (PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x459#64) .full (if selfS then 1#8 else 0#8))
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1604#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1608#64) 16 (by dsimp only [Carbon.ptsToU128]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1618#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1620#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1628#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1638#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_apply_sub (hm1600_entails (rb0.sp - 7408#64)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x1624#64) 4 (by sep_frame; exact Entails.rfl)
      fun padSpqr hpadSpqr => ?_
    have hx0_cp : (BitVec.zeroExtend 32 (if selfS = true then 1#8 else 0#8) != 0#32) = selfS := by cases selfS <;> decide
    have _ := hx0_cp
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.spqr_chain_params_ok selfS)
    have hcsCp := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rAfterCp
    refine Reaches.mono_pre (by sep_perm)
      (step_spqr_init_1220_to_1264 (rb0 := rb0) (rAfterCp := rAfterCp) (rem := rem) (pa5 := pa5) (sa5 := sa5)
        (Rest := ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 7408#64) 0x60 ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x60#64) .full ctPtr ∗ ptsToU64 ((rb0.sp - 7408#64) + 0x68#64) .full ctLen ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x78#64) .full ((rb0.sp - 7408#64) + 0x3c8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗
          ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗
          ChainKeyAt ((rb0.sp - 7408#64) + 0x920#64) .full sendCk ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗
          KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full sendKp ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full sendRk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ Frame)
        sretPtr pqrKey padSpqr selfS hpl hctx hproto hsp0 hf_le (by omega) hpqr32 hpadSpqr (by omega) (by omega)
        rfl hx0_ret hx1_ret rfl rfl rfl rfl
        (by change rCp.x24 = _; dsimp only [rCp]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
        rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimdB) hcsCp)
        fun pa6 sa6 rS hpa6 hsa6 hspS h19S h20S h21S h22S h23S h24S h29S hsimdS =>
          Reaches.mono_pre (by sep_perm)
            (initiate_post_spqr_1264_to_12e8 (rb0 := rb0) (rS := rS) (rem := rem) (pa6 := pa6) (sa6 := sa6)
              (dqTape := dqTape) (Frame := Frame) (Out := Out)
              sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np3
              ctBs pqrKey sendRk tape3 ourIk ourIdSk baseKp sendKp bundle selfS ck sendCk prev curr
              hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_48 hkpk_len hpqr32 hsrk32
              (by omega) (by omega) hspS h19S h20S h21S h22S h23S h24S h29S hsimdS
              (fun ⟨e, he⟩ pa' sa' hpa' hsa' => herr (Or.inr ⟨sendRk, sendCk, e, hcc, he⟩) pa' sa' (by omega) (by omega))
              (fun pqState r9 hok_s hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9 =>
                hok sendRk pqState sendCk pa6 sa6 r9 hcc hok_s hsrk32 (by omega) (by omega)
                  hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9)))
end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3
