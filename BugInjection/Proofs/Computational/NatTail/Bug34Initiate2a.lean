/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# Natural/Bug34 Mutated `libsignal_cli_handshake::initiate` Steps 3–4 (`0xb60..0x12e4`)

Proves Steps 3 and 4 (`0xb60..0x12e4`: 32 `coins_fill(4)` draws, ML-KEM `encapsulate`,
`HandshakeKeys::derive`, `sendKp`, `RootKey::create_chain`, `spqr::initial_state`) for
`Natural/Bug34` (`natural-34-initiator-session-ratchet-key-as-base-key`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug34Initiate2a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_assoc ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData HandshakeKeysAt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn CreateChainResultOwn SpqrParamsOwn SpqrByteVecResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateRes spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_v8_15 pure_eq_emp reaches_contradict_false
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initKemCoins_length initBuildSecrets initSpqrParams
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30 clampScalar_toList_eq
  InitiateLocals mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq clampScalarBytes_split32 InitiateParams75c
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (reaches_mono_pre')
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  InitiateWakerSlotsAt memcpy_uninit_ctx_ok coins_fill_uninit_drop_ctx_ok
  cst8_off48_u64_of_ro drawWord npAfter coins4StepSpec_frameX16 coins4StepSpec_frameX30
  coins4_step_ctx_ok join_kem_coins_32 uninit_seg split32_qpair split32_8_16_8
  ptsToU32_pair_eq pack64_lo32 pack64_hi32 reaches_forget_u32
  kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30
  kem_ct_serialize_borrowed_ok split_createChain_ok fold_spqrParamsOwn
  reaches_forget_spqrParams params75c_kpk_lens params75c_spk408_selfS_lens
)
open BugInjection.Proofs.Computational.NatTail.Bug34Initiate1a (
  bug34InitiateAtom bug34Cst8Off48Atom bug34WakerVtAtom Bug34InitPlacement Bug34InitCtx
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  coins4StepSpec_frameX16 coins4StepSpec_frameX30
  kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := rfl
@[local simp] private theorem word32_leBytes32_pair_0 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by simp
@[local simp] private theorem word32_leBytes32_pair_4 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by simp
@[local simp] private theorem trunc8_zext64_32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by ext i hi; simp [BitVec.truncate]
@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega
@[local simp] private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
@[local simp] private theorem trunc32_0 : BitVec.truncate 32 0#64 = 0#32 := rfl
@[local simp] private theorem trunc32_1 : BitVec.truncate 32 1#64 = 1#32 := rfl
@[local simp] private theorem add_1c90_sub_50 (a : BitVec 64) :
    (a + 0x1c90#64) - 0x50#64 = a + 0x1c40#64 := by bv_omega
@[local simp] private theorem add_1c90_sub_30 (a : BitVec 64) :
    (a + 0x1c90#64) - 0x30#64 = a + 0x1c60#64 := by bv_omega

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
  {sops : CliStoresSpqrOps} {abortP abortPre : SepProp}

omit [SepPersistent ctx] in
private theorem bug34_cst8_off48_u64 (hctx : Bug34InitCtx pl ctx) :
    ctx ⊢ ptsToU64 (pl.atomAddr bug34Cst8Off48Atom.id) .discarded 0x0000000100000000#64 :=
  cst8_off48_u64_of_ro hctx.cst8Off48 rfl rfl rfl

private theorem stackBelow_spF_eq (sp0 : BitVec 64) (rem : Nat) :
    StackBelow (sp0 - 7392#64) rem = StackBelow ((sp0 - 7408#64) + 0x10#64) rem := by
  rw [show sp0 - 7392#64 = (sp0 - 7408#64) + 0x10#64 by bv_omega]

/-! ## 1. Step 3 (`0xb60..0x1098`): 32 `coins_fill(4)` Draws, ML-KEM `encapsulate`, & `derive` -/

private def CoinsFrameEq (r0 r : MachineRegs) : Prop :=
  r.x19 = r0.x19 ∧ r.x20 = r0.x20 ∧ r.x21 = r0.x21 ∧ r.x29 = r0.x29

private theorem coinsFrameEq_trans {a b c : MachineRegs}
    (h1 : CoinsFrameEq a b) (h2 : CoinsFrameEq b c) : CoinsFrameEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

local macro "bug34_coins4_quad" ctx:ident "," hpl:ident "," hctx:ident "," dqTape:ident ","
    rb0:ident "," np1:ident "," tape1:ident "," hsimd:ident ","
    o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have v0 := Bug34InitPlacement.no_veneers $hpl bug34InitiateAtom.id $o0; sym_steps to $o0
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k0 (Bug34InitPlacement.coins $hpl) (Bug34InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v0
    have v1 := Bug34InitPlacement.no_veneers $hpl bug34InitiateAtom.id $o1; sym_steps to $o1
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k1 (Bug34InitPlacement.coins $hpl) (Bug34InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v1
    have v2 := Bug34InitPlacement.no_veneers $hpl bug34InitiateAtom.id $o2; sym_steps to $o2
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k2 (Bug34InitPlacement.coins $hpl) (Bug34InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v2
    have v3 := Bug34InitPlacement.no_veneers $hpl bug34InitiateAtom.id $o3; sym_steps to $o3
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (coins4_step_ctx_ok $dqTape ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64) $np1 $tape1 $k3 (Bug34InitPlacement.coins $hpl) (Bug34InitCtx.coins $hctx))
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v3))

set_option maxHeartbeats 400000 in
private theorem bug34_coins_0_to_3 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r4 : MachineRegs, let spB := rb0.sp - 7408#64
      r4.sp = spB + 0x10#64 → CoinsFrameEq rb r4 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xbe8#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x70#64) .full (drawWord tape1 0) ∗
          ptsToU32 (spB + 0x6c#64) .full (drawWord tape1 1) ∗
          ptsToU32 (spB + 0x68#64) .full (drawWord tape1 2) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 3) ∗
          CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xb80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x68#64) 12 ∗
        ptsToUninit (spB + 0x1600#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  have _ := hctx.initiate
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := hspF_al; have _ := h1600_4; intro spB
  have h68_sp : ptsToUninit (spB + 0x68#64) 12 =
      (ptsToUninit (spB + 0x68#64) 4 ∗ ptsToUninit (spB + 0x6c#64) 4 ∗ ptsToUninit (spB + 0x70#64) 4) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0x68#64) [4, 4, 4]
  sep_rw [Entails.of_eq h68_sp]
  have hc0 : CoinsState pl dqTape np1 tape1 =
      CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) := by
    dsimp only [npAfter]; simp
  rw [hc0, regs_eq_of_fields rb { rb with sp := spB + 0x10#64 } (hsp := hsp)]
  dsimp only [spB]; clear hc0 h68_sp
  bug34_coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xb90, 0, 0xbac, 1, 0xbc8, 2, 0xbe4, 3
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

local macro "prove_bug34_coins_mid" ctx:ident "," hpl:ident "," hctx:ident "," dqTape:ident ","
    rb0:ident "," rb:ident "," np1:ident "," tape1:ident "," hsp:ident "," hsimd:ident "," hk:ident ","
    slotOff:term "," o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have _ := Bug34InitCtx.initiate $hctx
    have hspF_al : ((MachineRegs.sp $rb0 - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
    have h1600_4 : ((MachineRegs.sp $rb0 - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
    have _ := hspF_al; have _ := h1600_4; intro spB
    have hsp16 : ptsToUninit (spB + $slotOff) 16 =
        (ptsToUninit (spB + $slotOff) 4 ∗ ptsToUninit (spB + ($slotOff + 4#64)) 4 ∗
          ptsToUninit (spB + ($slotOff + 8#64)) 4 ∗ ptsToUninit (spB + ($slotOff + 12#64)) 4) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg (spB + $slotOff) [4, 4, 4, 4]
    sep_rw [Entails.of_eq hsp16]
    rw [regs_eq_of_fields $rb { $rb with sp := spB + 0x10#64 } (hsp := $hsp)]; dsimp only [spB]; clear hsp16
    bug34_coins4_quad $ctx, $hpl, $hctx, $dqTape, $rb0, $np1, $tape1, $hsimd, $o0, $k0, $o1, $k1, $o2, $k2, $o3, $k3
    sym_bind_regs rOut
    exact Reaches.mono_pre (by sep_perm) ($hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ $hsimd)))

set_option maxHeartbeats 400000 in
private theorem bug34_coins_4_to_7 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r8 : MachineRegs, let spB := rb0.sp - 7408#64
      r8.sp = spB + 0x10#64 → CoinsFrameEq rb r8 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xc58#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x64#64) .full (drawWord tape1 3) ∗
          ptsToU32 (spB + 0x60#64) .full (drawWord tape1 4) ∗
          ptsToU32 (spB + 0x5c#64) .full (drawWord tape1 5) ∗
          ptsToU32 (spB + 0x58#64) .full (drawWord tape1 6) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 7) ∗
          CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xbe8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x58#64) 16 ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 3) ∗
        CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post := by
  prove_bug34_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x58#64, 0xc00, 4, 0xc1c, 5, 0xc38, 6, 0xc54, 7

set_option maxHeartbeats 400000 in
private theorem bug34_coins_8_to_11 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r12 : MachineRegs, let spB := rb0.sp - 7408#64
      r12.sp = spB + 0x10#64 → CoinsFrameEq rb r12 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xcc8#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x54#64) .full (drawWord tape1 7) ∗
          ptsToU32 (spB + 0x50#64) .full (drawWord tape1 8) ∗
          ptsToU32 (spB + 0x4c#64) .full (drawWord tape1 9) ∗
          ptsToU32 (spB + 0x48#64) .full (drawWord tape1 10) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 11) ∗
          CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xc58#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x48#64) 16 ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 7) ∗
        CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post := by
  prove_bug34_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x48#64, 0xc70, 8, 0xc8c, 9, 0xca8, 10, 0xcc4, 11

set_option maxHeartbeats 400000 in
private theorem bug34_coins_12_to_15 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r16 : MachineRegs, let spB := rb0.sp - 7408#64
      r16.sp = spB + 0x10#64 → CoinsFrameEq rb r16 → SimdCsEq rb0 r16 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xd38#64)
        (ctx ∗ regsOwn r16 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗
          ptsToU32 (spB + 0x40#64) .full (drawWord tape1 12) ∗
          ptsToU32 (spB + 0x3c#64) .full (drawWord tape1 13) ∗
          ptsToU32 (spB + 0x38#64) .full (drawWord tape1 14) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 15) ∗
          CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xcc8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x38#64) 16 ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 11) ∗
        CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post := by
  prove_bug34_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x38#64, 0xce0, 12, 0xcfc, 13, 0xd18, 14, 0xd34, 15

set_option maxHeartbeats 400000 in
private theorem bug34_coins_16_to_19 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r20 : MachineRegs, let spB := rb0.sp - 7408#64
      r20.sp = spB + 0x10#64 → CoinsFrameEq rb r20 → SimdCsEq rb0 r20 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xda8#64)
        (ctx ∗ regsOwn r20 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x34#64) .full (drawWord tape1 15) ∗
          ptsToU32 (spB + 0x30#64) .full (drawWord tape1 16) ∗
          ptsToU32 (spB + 0x2c#64) .full (drawWord tape1 17) ∗
          ptsToU32 (spB + 0x28#64) .full (drawWord tape1 18) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 19) ∗
          CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xd38#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x28#64) 16 ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 15) ∗
        CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post := by
  prove_bug34_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x28#64, 0xd50, 16, 0xd6c, 17, 0xd88, 18, 0xda4, 19

set_option maxHeartbeats 400000 in
private theorem bug34_coins_20_to_23 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r24 : MachineRegs, let spB := rb0.sp - 7408#64
      r24.sp = spB + 0x10#64 → CoinsFrameEq rb r24 → SimdCsEq rb0 r24 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xe18#64)
        (ctx ∗ regsOwn r24 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x24#64) .full (drawWord tape1 19) ∗
          ptsToU32 (spB + 0x20#64) .full (drawWord tape1 20) ∗
          ptsToU32 (spB + 0x1c#64) .full (drawWord tape1 21) ∗
          ptsToU32 (spB + 0x18#64) .full (drawWord tape1 22) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 23) ∗
          CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xda8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x18#64) 16 ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 19) ∗
        CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post := by
  prove_bug34_coins_mid ctx, hpl, hctx, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x18#64, 0xdc0, 20, 0xddc, 21, 0xdf8, 22, 0xe14, 23

set_option maxHeartbeats 400000 in
private theorem bug34_coins_24_to_27 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r28 : MachineRegs, let spB := rb0.sp - 7408#64
      r28.sp = spB + 0x10#64 → r28.x19 = sretPtr → r28.x20 = spB + 0x348#64 → r28.x21 = spB + 0x3c8#64 →
      r28.x22 = (drawWord tape1 25).zeroExtend 64 → r28.x24 = (drawWord tape1 24).zeroExtend 64 →
      r28.x25 = (drawWord tape1 26).zeroExtend 64 → r28.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r28 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xe7c#64)
        (ctx ∗ regsOwn r28 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x14#64) .full (drawWord tape1 23) ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 27) ∗
          CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xe18#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x14#64) 4 ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 23) ∗
        CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post := by
  have _ := hctx.initiate
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := hspF_al; have _ := h1600_4; intro spB
  rw [regs_eq_of_fields rb
    ({ rb with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spB]
  bug34_coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xe30, 24, 0xe48, 25, 0xe60, 26, 0xe78, 27
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem bug34_coins_28_to_31 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx22 : rb.x22 = (drawWord tape1 25).zeroExtend 64) (hx24 : rb.x24 = (drawWord tape1 24).zeroExtend 64)
    (hx25 : rb.x25 = (drawWord tape1 26).zeroExtend 64) (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r32 : MachineRegs, let spB := rb0.sp - 7408#64
      r32.sp = spB + 0x10#64 → r32.x19 = sretPtr → r32.x20 = spB + 0x348#64 → r32.x21 = spB + 0x3c8#64 →
      r32.x22 = (drawWord tape1 25).zeroExtend 64 → r32.x23 = (drawWord tape1 30).zeroExtend 64 →
      r32.x24 = (drawWord tape1 24).zeroExtend 64 → r32.x25 = (drawWord tape1 26).zeroExtend 64 →
      r32.x26 = (drawWord tape1 28).zeroExtend 64 → r32.x27 = (drawWord tape1 29).zeroExtend 64 →
      r32.x28 = (drawWord tape1 27).zeroExtend 64 → r32.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r32 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xedc#64)
        (ctx ∗ regsOwn r32 ∗ StackBelow (spB + 0x10#64) rem ∗
          ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 31) ∗
          CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xe7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 27) ∗
        CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post := by
  have _ := hctx.initiate
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := hspF_al; have _ := h1600_4; intro spB
  rw [regs_eq_of_fields rb
    ({ rb with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x22 := (drawWord tape1 25).zeroExtend 64, x24 := (drawWord tape1 24).zeroExtend 64,
        x25 := (drawWord tape1 26).zeroExtend 64, x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h25 := hx25)
    (h29 := hx29) (hsp := hsp)]; dsimp only [spB]
  bug34_coins4_quad ctx, hpl, hctx, dqTape, rb0, np1, tape1, hsimd, 0xe90, 28, 0xea8, 29, 0xec0, 30, 0xed8, 31
  sym_bind_regs rOut
  exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem bug34_pack_part_a {rb0 r32 : MachineRegs} {rem : Nat} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape1 : List (BitVec 8))
    (hctx : Bug34InitCtx pl ctx) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : r32.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r32.x19 = sretPtr)
    (hx20 : r32.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r32.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx22 : r32.x22 = (drawWord tape1 25).zeroExtend 64) (hx23 : r32.x23 = (drawWord tape1 30).zeroExtend 64)
    (hx24 : r32.x24 = (drawWord tape1 24).zeroExtend 64) (hx25 : r32.x25 = (drawWord tape1 26).zeroExtend 64)
    (hx26 : r32.x26 = (drawWord tape1 28).zeroExtend 64) (hx27 : r32.x27 = (drawWord tape1 29).zeroExtend 64)
    (hx28 : r32.x28 = (drawWord tape1 27).zeroExtend 64) (hx29 : r32.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r32)
    (hk : ∀ rMid : MachineRegs, let spB := rb0.sp - 7408#64
      rMid.sp = spB + 0x10#64 → rMid.x0 = spB + 0x9c0#64 → rMid.x1 = spB + 0xfe0#64 →
      rMid.x19 = sretPtr → rMid.x20 = spB + 0x348#64 → rMid.x21 = spB + 0x3c8#64 →
      rMid.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xf48#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x44#64) 48 ∗
          ptsToU8 (spB + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗
          ptsToU8 (spB + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗
          ptsToU8 (spB + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗
          ptsToU8 (spB + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗
          ptsToU8 (spB + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗
          ptsToU8 (spB + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗
          ptsToU8 (spB + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗
          ptsToU8 (spB + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗
          ptsToU8 (spB + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗
          ptsToU8 (spB + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗
          ptsToU8 (spB + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗
          ptsToU8 (spB + 0xfeb#64) .full ((drawWord tape1 11).truncate 8) ∗
          ptsToU8 (spB + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗
          ptsToU8 (spB + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗
          ptsToU8 (spB + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗
          ptsToU8 (spB + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗
          ptsToU8 (spB + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗
          ptsToU8 (spB + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗
          ptsToU8 (spB + 0xffe#64) .full ((drawWord tape1 30).truncate 8) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xedc#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow (spB + 0x10#64) rem ∗
        ptsToU32 (spB + 0x70#64) .full (drawWord tape1 0) ∗ ptsToU32 (spB + 0x6c#64) .full (drawWord tape1 1) ∗
        ptsToU32 (spB + 0x68#64) .full (drawWord tape1 2) ∗ ptsToU32 (spB + 0x64#64) .full (drawWord tape1 3) ∗
        ptsToU32 (spB + 0x60#64) .full (drawWord tape1 4) ∗ ptsToU32 (spB + 0x5c#64) .full (drawWord tape1 5) ∗
        ptsToU32 (spB + 0x58#64) .full (drawWord tape1 6) ∗ ptsToU32 (spB + 0x54#64) .full (drawWord tape1 7) ∗
        ptsToU32 (spB + 0x50#64) .full (drawWord tape1 8) ∗ ptsToU32 (spB + 0x4c#64) .full (drawWord tape1 9) ∗
        ptsToU32 (spB + 0x48#64) .full (drawWord tape1 10) ∗ ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗
        ptsToUninit (spB + 0xfe0#64) 12 ∗ ptsToUninit (spB + 0xff8#64) 7 ∗ Keep) post := by
  have _ := hctx.initiate; intro spB
  have hu12 : ptsToUninit (spB + 0xfe0#64) 12 =
      (ptsToUninit (spB + 0xfe0#64) 1 ∗ ptsToUninit (spB + 0xfe1#64) 1 ∗ ptsToUninit (spB + 0xfe2#64) 1 ∗
        ptsToUninit (spB + 0xfe3#64) 1 ∗ ptsToUninit (spB + 0xfe4#64) 1 ∗ ptsToUninit (spB + 0xfe5#64) 1 ∗
        ptsToUninit (spB + 0xfe6#64) 1 ∗ ptsToUninit (spB + 0xfe7#64) 1 ∗ ptsToUninit (spB + 0xfe8#64) 1 ∗
        ptsToUninit (spB + 0xfe9#64) 1 ∗ ptsToUninit (spB + 0xfea#64) 1 ∗ ptsToUninit (spB + 0xfeb#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0xfe0#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hu7 : ptsToUninit (spB + 0xff8#64) 7 =
      (ptsToUninit (spB + 0xff8#64) 1 ∗ ptsToUninit (spB + 0xff9#64) 1 ∗ ptsToUninit (spB + 0xffa#64) 1 ∗
        ptsToUninit (spB + 0xffb#64) 1 ∗ ptsToUninit (spB + 0xffc#64) 1 ∗ ptsToUninit (spB + 0xffd#64) 1 ∗
        ptsToUninit (spB + 0xffe#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0xff8#64) [1, 1, 1, 1, 1, 1, 1]
  have hp6 : (ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗ ptsToU32 (spB + 0x48#64) .full (drawWord tape1 10) ∗
      ptsToU32 (spB + 0x4c#64) .full (drawWord tape1 9) ∗ ptsToU32 (spB + 0x50#64) .full (drawWord tape1 8) ∗
      ptsToU32 (spB + 0x54#64) .full (drawWord tape1 7) ∗ ptsToU32 (spB + 0x58#64) .full (drawWord tape1 6) ∗
      ptsToU32 (spB + 0x5c#64) .full (drawWord tape1 5) ∗ ptsToU32 (spB + 0x60#64) .full (drawWord tape1 4) ∗
      ptsToU32 (spB + 0x64#64) .full (drawWord tape1 3) ∗ ptsToU32 (spB + 0x68#64) .full (drawWord tape1 2) ∗
      ptsToU32 (spB + 0x6c#64) .full (drawWord tape1 1) ∗ ptsToU32 (spB + 0x70#64) .full (drawWord tape1 0)) ⊢
      ptsTo (spB + 0x44#64) .full (leBytes32 (drawWord tape1 11) ++ leBytes32 (drawWord tape1 10)) ∗
      ptsTo (spB + 0x4c#64) .full (leBytes32 (drawWord tape1 9) ++ leBytes32 (drawWord tape1 8)) ∗
      ptsTo (spB + 0x54#64) .full (leBytes32 (drawWord tape1 7) ++ leBytes32 (drawWord tape1 6)) ∗
      ptsTo (spB + 0x5c#64) .full (leBytes32 (drawWord tape1 5) ++ leBytes32 (drawWord tape1 4)) ∗
      ptsTo (spB + 0x64#64) .full (leBytes32 (drawWord tape1 3) ++ leBytes32 (drawWord tape1 2)) ∗
      ptsTo (spB + 0x6c#64) .full (leBytes32 (drawWord tape1 1) ++ leBytes32 (drawWord tape1 0)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu12]; sep_rw [Entails.of_eq hu7]
  refine reaches_apply_sub hp6 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r32
    ({ r32 with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x22 := (drawWord tape1 25).zeroExtend 64, x23 := (drawWord tape1 30).zeroExtend 64,
        x24 := (drawWord tape1 24).zeroExtend 64, x25 := (drawWord tape1 26).zeroExtend 64,
        x26 := (drawWord tape1 28).zeroExtend 64, x27 := (drawWord tape1 29).zeroExtend 64,
        x28 := (drawWord tape1 27).zeroExtend 64, x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  dsimp only [spB]; clear hu12 hu7 hp6; sym_steps to 0xf48; sym_bind_regs rMid
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 11) ++ leBytes32 (drawWord tape1 10))
      ((rb0.sp - 7408#64) + 0x44#64) 8 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 9) ++ leBytes32 (drawWord tape1 8))
        ((rb0.sp - 7408#64) + 0x4c#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 7) ++ leBytes32 (drawWord tape1 6))
          ((rb0.sp - 7408#64) + 0x54#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 5) ++ leBytes32 (drawWord tape1 4))
            ((rb0.sp - 7408#64) + 0x5c#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 3) ++ leBytes32 (drawWord tape1 2))
              ((rb0.sp - 7408#64) + 0x64#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 1) ++ leBytes32 (drawWord tape1 0))
                ((rb0.sp - 7408#64) + 0x6c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_)))))
  have hm44 := uninit_seg ((rb0.sp - 7408#64) + 0x44#64) [8, 8, 8, 8, 8, 8] (N := 48)
  exact Reaches.mono_pre
    (by rw [hm44]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rMid rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug34_pack_part_b {rb0 rMid : MachineRegs} {rem : Nat} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape1 : List (BitVec 8))
    (hctx : Bug34InitCtx pl ctx) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rMid.sp = (rb0.sp - 7408#64) + 0x10#64) (hx0 : rMid.x0 = (rb0.sp - 7408#64) + 0x9c0#64)
    (hx1 : rMid.x1 = (rb0.sp - 7408#64) + 0xfe0#64) (hx19 : rMid.x19 = sretPtr)
    (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rMid)
    (hk : ∀ rFac : MachineRegs, let spB := rb0.sp - 7408#64
      rFac.sp = spB + 0x10#64 → rFac.x0 = spB + 0x9c0#64 → rFac.x1 = spB + 0xfe0#64 →
      rFac.x8 = spB + 0x1600#64 → rFac.x19 = sretPtr → rFac.x20 = spB + 0x348#64 →
      rFac.x21 = spB + 0x3c8#64 → rFac.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xfa0#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x14#64) 48 ∗
          ptsToUninit (spB + 0x1600#64) 4 ∗
          ptsToU8 (spB + 0xfec#64) .full ((drawWord tape1 12).truncate 8) ∗
          ptsToU8 (spB + 0xfed#64) .full ((drawWord tape1 13).truncate 8) ∗
          ptsToU8 (spB + 0xfee#64) .full ((drawWord tape1 14).truncate 8) ∗
          ptsToU8 (spB + 0xfef#64) .full ((drawWord tape1 15).truncate 8) ∗
          ptsToU8 (spB + 0xff0#64) .full ((drawWord tape1 16).truncate 8) ∗
          ptsToU8 (spB + 0xff1#64) .full ((drawWord tape1 17).truncate 8) ∗
          ptsToU8 (spB + 0xff2#64) .full ((drawWord tape1 18).truncate 8) ∗
          ptsToU8 (spB + 0xff3#64) .full ((drawWord tape1 19).truncate 8) ∗
          ptsToU8 (spB + 0xff4#64) .full ((drawWord tape1 20).truncate 8) ∗
          ptsToU8 (spB + 0xff5#64) .full ((drawWord tape1 21).truncate 8) ∗
          ptsToU8 (spB + 0xff6#64) .full ((drawWord tape1 22).truncate 8) ∗
          ptsToU8 (spB + 0xff7#64) .full ((drawWord tape1 23).truncate 8) ∗
          ptsToU8 (spB + 0xfff#64) .full ((drawWord tape1 31).truncate 8) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xf48#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow (spB + 0x10#64) rem ∗
        ptsToU32 (spB + 0x40#64) .full (drawWord tape1 12) ∗ ptsToU32 (spB + 0x3c#64) .full (drawWord tape1 13) ∗
        ptsToU32 (spB + 0x38#64) .full (drawWord tape1 14) ∗ ptsToU32 (spB + 0x34#64) .full (drawWord tape1 15) ∗
        ptsToU32 (spB + 0x30#64) .full (drawWord tape1 16) ∗ ptsToU32 (spB + 0x2c#64) .full (drawWord tape1 17) ∗
        ptsToU32 (spB + 0x28#64) .full (drawWord tape1 18) ∗ ptsToU32 (spB + 0x24#64) .full (drawWord tape1 19) ∗
        ptsToU32 (spB + 0x20#64) .full (drawWord tape1 20) ∗ ptsToU32 (spB + 0x1c#64) .full (drawWord tape1 21) ∗
        ptsToU32 (spB + 0x18#64) .full (drawWord tape1 22) ∗ ptsToU32 (spB + 0x14#64) .full (drawWord tape1 23) ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 31) ∗
        ptsToUninit (spB + 0xfec#64) 12 ∗ ptsToUninit (spB + 0xfff#64) 1 ∗ Keep) post := by
  have _ := hctx.initiate; intro spB
  have hu12 : ptsToUninit (spB + 0xfec#64) 12 =
      (ptsToUninit (spB + 0xfec#64) 1 ∗ ptsToUninit (spB + 0xfed#64) 1 ∗ ptsToUninit (spB + 0xfee#64) 1 ∗
        ptsToUninit (spB + 0xfef#64) 1 ∗ ptsToUninit (spB + 0xff0#64) 1 ∗ ptsToUninit (spB + 0xff1#64) 1 ∗
        ptsToUninit (spB + 0xff2#64) 1 ∗ ptsToUninit (spB + 0xff3#64) 1 ∗ ptsToUninit (spB + 0xff4#64) 1 ∗
        ptsToUninit (spB + 0xff5#64) 1 ∗ ptsToUninit (spB + 0xff6#64) 1 ∗ ptsToUninit (spB + 0xff7#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0xfec#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hp6 : (ptsToU32 (spB + 0x14#64) .full (drawWord tape1 23) ∗ ptsToU32 (spB + 0x18#64) .full (drawWord tape1 22) ∗
      ptsToU32 (spB + 0x1c#64) .full (drawWord tape1 21) ∗ ptsToU32 (spB + 0x20#64) .full (drawWord tape1 20) ∗
      ptsToU32 (spB + 0x24#64) .full (drawWord tape1 19) ∗ ptsToU32 (spB + 0x28#64) .full (drawWord tape1 18) ∗
      ptsToU32 (spB + 0x2c#64) .full (drawWord tape1 17) ∗ ptsToU32 (spB + 0x30#64) .full (drawWord tape1 16) ∗
      ptsToU32 (spB + 0x34#64) .full (drawWord tape1 15) ∗ ptsToU32 (spB + 0x38#64) .full (drawWord tape1 14) ∗
      ptsToU32 (spB + 0x3c#64) .full (drawWord tape1 13) ∗ ptsToU32 (spB + 0x40#64) .full (drawWord tape1 12)) ⊢
      ptsTo (spB + 0x14#64) .full (leBytes32 (drawWord tape1 23) ++ leBytes32 (drawWord tape1 22)) ∗
      ptsTo (spB + 0x1c#64) .full (leBytes32 (drawWord tape1 21) ++ leBytes32 (drawWord tape1 20)) ∗
      ptsTo (spB + 0x24#64) .full (leBytes32 (drawWord tape1 19) ++ leBytes32 (drawWord tape1 18)) ∗
      ptsTo (spB + 0x2c#64) .full (leBytes32 (drawWord tape1 17) ++ leBytes32 (drawWord tape1 16)) ∗
      ptsTo (spB + 0x34#64) .full (leBytes32 (drawWord tape1 15) ++ leBytes32 (drawWord tape1 14)) ∗
      ptsTo (spB + 0x3c#64) .full (leBytes32 (drawWord tape1 13) ++ leBytes32 (drawWord tape1 12)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu12]; refine reaches_apply_sub hp6 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rMid
    ({ rMid with
        sp := spB + 0x10#64, x0 := spB + 0x9c0#64, x1 := spB + 0xfe0#64, x19 := sretPtr,
        x20 := spB + 0x348#64, x21 := spB + 0x3c8#64, x29 := spB + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]
  dsimp only [spB]; clear hu12 hp6; sym_steps to 0xfa0; sym_bind_regs rFac; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 23) ++ leBytes32 (drawWord tape1 22))
      ((rb0.sp - 7408#64) + 0x14#64) 8 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 21) ++ leBytes32 (drawWord tape1 20))
        ((rb0.sp - 7408#64) + 0x1c#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 19) ++ leBytes32 (drawWord tape1 18))
          ((rb0.sp - 7408#64) + 0x24#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 17) ++ leBytes32 (drawWord tape1 16))
            ((rb0.sp - 7408#64) + 0x2c#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 15) ++ leBytes32 (drawWord tape1 14))
              ((rb0.sp - 7408#64) + 0x34#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 13) ++ leBytes32 (drawWord tape1 12))
                ((rb0.sp - 7408#64) + 0x3c#64) 8 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 31))
                  ((rb0.sp - 7408#64) + 0x1600#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_))))))
  have hm14 := uninit_seg ((rb0.sp - 7408#64) + 0x14#64) [8, 8, 8, 8, 8, 8] (N := 48)
  exact Reaches.mono_pre
    (by rw [hm14]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rFac rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug34_coins_all_b80_to_fa0 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : rb.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rFac : MachineRegs, let spB := rb0.sp - 7408#64
      rFac.sp = spB + 0x10#64 → rFac.x0 = spB + 0x9c0#64 → rFac.x1 = spB + 0xfe0#64 →
      rFac.x8 = spB + 0x1600#64 → rFac.x19 = sretPtr → rFac.x20 = spB + 0x348#64 →
      rFac.x21 = spB + 0x3c8#64 → rFac.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xfa0#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x14#64) 0x60 ∗
          ptsTo (spB + 0xfe0#64) .full (initKemCoins tape1) ∗
          ptsToUninit (spB + 0x1600#64) 4 ∗
          CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xb80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x14#64) 0x60 ∗
        ptsToUninit (spB + 0xfe0#64) 32 ∗ ptsToUninit (spB + 0x1600#64) 4 ∗
        CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  intro spB
  have h14_sp : ptsToUninit (spB + 0x14#64) 0x60 =
      (ptsToUninit (spB + 0x14#64) 4 ∗ ptsToUninit (spB + 0x18#64) 16 ∗ ptsToUninit (spB + 0x28#64) 16 ∗
        ptsToUninit (spB + 0x38#64) 16 ∗ ptsToUninit (spB + 0x48#64) 16 ∗ ptsToUninit (spB + 0x58#64) 16 ∗
        ptsToUninit (spB + 0x68#64) 12) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0x14#64) [4, 16, 16, 16, 16, 16, 12]
  have hfe0_4 : ptsToUninit (spB + 0xfe0#64) 32 =
      (ptsToUninit (spB + 0xfe0#64) 12 ∗ ptsToUninit (spB + 0xfec#64) 12 ∗
        ptsToUninit (spB + 0xff8#64) 7 ∗ ptsToUninit (spB + 0xfff#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0xfe0#64) [12, 12, 7, 1]
  sep_rw [Entails.of_eq h14_sp]; sep_rw [Entails.of_eq hfe0_4]; clear h14_sp hfe0_4
  let Ufe := ptsToUninit (spB + 0xfe0#64) 12 ∗ ptsToUninit (spB + 0xfec#64) 12 ∗
    ptsToUninit (spB + 0xff8#64) 7 ∗ ptsToUninit (spB + 0xfff#64) 1
  let B0a := ptsToU32 (spB + 0x70#64) .full (drawWord tape1 0) ∗
    ptsToU32 (spB + 0x6c#64) .full (drawWord tape1 1) ∗ ptsToU32 (spB + 0x68#64) .full (drawWord tape1 2)
  let B0b := ptsToU32 (spB + 0x64#64) .full (drawWord tape1 3) ∗ ptsToU32 (spB + 0x60#64) .full (drawWord tape1 4) ∗
    ptsToU32 (spB + 0x5c#64) .full (drawWord tape1 5) ∗ ptsToU32 (spB + 0x58#64) .full (drawWord tape1 6)
  let B8a := ptsToU32 (spB + 0x54#64) .full (drawWord tape1 7) ∗ ptsToU32 (spB + 0x50#64) .full (drawWord tape1 8) ∗
    ptsToU32 (spB + 0x4c#64) .full (drawWord tape1 9) ∗ ptsToU32 (spB + 0x48#64) .full (drawWord tape1 10)
  let B8b := ptsToU32 (spB + 0x40#64) .full (drawWord tape1 12) ∗ ptsToU32 (spB + 0x3c#64) .full (drawWord tape1 13) ∗
    ptsToU32 (spB + 0x38#64) .full (drawWord tape1 14)
  let B16a := ptsToU32 (spB + 0x34#64) .full (drawWord tape1 15) ∗ ptsToU32 (spB + 0x30#64) .full (drawWord tape1 16) ∗
    ptsToU32 (spB + 0x2c#64) .full (drawWord tape1 17) ∗ ptsToU32 (spB + 0x28#64) .full (drawWord tape1 18)
  let B16b := ptsToU32 (spB + 0x24#64) .full (drawWord tape1 19) ∗ ptsToU32 (spB + 0x20#64) .full (drawWord tape1 20) ∗
    ptsToU32 (spB + 0x1c#64) .full (drawWord tape1 21) ∗ ptsToU32 (spB + 0x18#64) .full (drawWord tape1 22)
  let OutA :=
    ptsToU8 (spB + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗
    ptsToU8 (spB + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗
    ptsToU8 (spB + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗
    ptsToU8 (spB + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗
    ptsToU8 (spB + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗
    ptsToU8 (spB + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗
    ptsToU8 (spB + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗
    ptsToU8 (spB + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗
    ptsToU8 (spB + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗
    ptsToU8 (spB + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗
    ptsToU8 (spB + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗
    ptsToU8 (spB + 0xfeb#64) .full ((drawWord tape1 11).truncate 8) ∗
    ptsToU8 (spB + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗
    ptsToU8 (spB + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗
    ptsToU8 (spB + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗
    ptsToU8 (spB + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗
    ptsToU8 (spB + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗
    ptsToU8 (spB + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗
    ptsToU8 (spB + 0xffe#64) .full ((drawWord tape1 30).truncate 8)
  refine Reaches.mono_pre (by dsimp only [spB, Ufe]; sep_perm)
    (bug34_coins_0_to_3 (rb0 := rb0) (rb := rb) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit (spB + 0x14#64) 4 ∗ ptsToUninit (spB + 0x18#64) 16 ∗ ptsToUninit (spB + 0x28#64) 16 ∗
        ptsToUninit (spB + 0x38#64) 16 ∗ ptsToUninit (spB + 0x48#64) 16 ∗ ptsToUninit (spB + 0x58#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp hsimd fun r4 hsp4 cs4 simd4 => ?_)
  refine Reaches.mono_pre (by dsimp only [spB, B0a]; sep_perm)
    (bug34_coins_4_to_7 (rb0 := rb0) (rb := r4) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ ptsToUninit (spB + 0x14#64) 4 ∗ ptsToUninit (spB + 0x18#64) 16 ∗ ptsToUninit (spB + 0x28#64) 16 ∗
        ptsToUninit (spB + 0x38#64) 16 ∗ ptsToUninit (spB + 0x48#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp4 simd4 fun r8 hsp8 cs8 simd8 => ?_)
  replace cs8 := coinsFrameEq_trans cs4 cs8
  refine Reaches.mono_pre (by dsimp only [spB, B0a, B0b]; sep_perm)
    (bug34_coins_8_to_11 (rb0 := rb0) (rb := r8) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ ptsToUninit (spB + 0x14#64) 4 ∗ ptsToUninit (spB + 0x18#64) 16 ∗ ptsToUninit (spB + 0x28#64) 16 ∗
        ptsToUninit (spB + 0x38#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp8 simd8 fun r12 hsp12 cs12 simd12 => ?_)
  replace cs12 := coinsFrameEq_trans cs8 cs12
  refine Reaches.mono_pre (by dsimp only [spB, B0a, B0b, B8a]; sep_perm)
    (bug34_coins_12_to_15 (rb0 := rb0) (rb := r12) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToUninit (spB + 0x14#64) 4 ∗ ptsToUninit (spB + 0x18#64) 16 ∗
        ptsToUninit (spB + 0x28#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp12 simd12 fun r16 hsp16 cs16 simd16 => ?_)
  replace cs16 := coinsFrameEq_trans cs12 cs16
  refine Reaches.mono_pre (by dsimp only [spB, B0a, B0b, B8a, B8b]; sep_perm)
    (bug34_coins_16_to_19 (rb0 := rb0) (rb := r16) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗ B8b ∗
        ptsToUninit (spB + 0x14#64) 4 ∗ ptsToUninit (spB + 0x18#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp16 simd16 fun r20 hsp20 cs20 simd20 => ?_)
  replace cs20 := coinsFrameEq_trans cs16 cs20
  refine Reaches.mono_pre (by dsimp only [spB, B0a, B0b, B8a, B8b, B16a]; sep_perm)
    (bug34_coins_20_to_23 (rb0 := rb0) (rb := r20) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗ B8b ∗ B16a ∗
        ptsToUninit (spB + 0x14#64) 4 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp20 simd20 fun r24 hsp24 cs24 simd24 => ?_)
  replace cs24 := coinsFrameEq_trans cs20 cs24
  refine Reaches.mono_pre (by dsimp only [spB, B0a, B0b, B8a, B8b, B16a, B16b]; sep_perm)
    (bug34_coins_24_to_27 (rb0 := rb0) (rb := r24) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem hsp24 (cs24.1.trans hx19) (cs24.2.1.trans hx20)
      (cs24.2.2.1.trans hx21) (cs24.2.2.2.trans hx29) simd24
      fun r28 hsp28 h19_28 h20_28 h21_28 h22_28 h24_28 h25_28 h29_28 simd28 => ?_)
  refine Reaches.mono_pre (by dsimp only [spB]; sep_perm)
    (bug34_coins_28_to_31 (rb0 := rb0) (rb := r28) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToU32 (spB + 0x14#64) .full (drawWord tape1 23) ∗ B0a ∗ B0b ∗ B8a ∗
        ptsToU32 (spB + 0x44#64) .full (drawWord tape1 11) ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem hsp28 h19_28 h20_28 h21_28 h22_28 h24_28 h25_28 h29_28 simd28
      fun r32 hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32 => ?_)
  let CS32 := CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128)
  refine Reaches.mono_pre (by dsimp only [spB, B0a, B0b, B8a, Ufe, CS32]; sep_perm)
    (bug34_pack_part_a (rb0 := rb0) (r32 := r32) (rem := rem)
      (Keep := ptsToU32 (spB + 0x14#64) .full (drawWord tape1 23) ∗ B8b ∗ B16a ∗ B16b ∗
        ptsToU32 (spB + 0x1600#64) .full (drawWord tape1 31) ∗ ptsToUninit (spB + 0xfec#64) 12 ∗
        ptsToUninit (spB + 0xfff#64) 1 ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32
      fun rMid hspM h0M h1M h19M h20M h21M h29M simdM => ?_)
  refine Reaches.mono_pre (by dsimp only [spB, B8b, B16a, B16b, OutA]; sep_perm)
    (bug34_pack_part_b (rb0 := rb0) (rMid := rMid) (rem := rem)
      (Keep := ptsToUninit (spB + 0x44#64) 48 ∗ OutA ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hspM h0M h1M h19M h20M h21M h29M simdM
      fun rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF => ?_)
  dsimp only [OutA, CS32]
  have hjoin32 := join_kem_coins_32 (spB + 0xfe0#64) tape1
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hjoin32)
    (by sep_frame; exact Entails.rfl) ?_
  have hm_all := uninit_seg (spB + 0x14#64) [48, 48] (N := 0x60)
  exact Reaches.mono_pre
    (by rw [hm_all]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF)

private theorem reaches_reset_tail_994 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spB ctBuf secBuf : BitVec 64) {kpkRaw ctBs ssBs : List (BitVec 8)}
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568)
    (hperm : P ⊢ (ptsToUninit (spB + 0x994#64) 0x2c ∗ ptsTo (spB + 0x9c0#64) .full kpkRaw ∗
      ptsTo (spB + 0xfe0#64) .full ctBs ∗ ptsToU64 (spB + 0x1600#64) .full ctBuf ∗
      ptsToU64 (spB + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spB + 0x1610#64) 1552 ∗
      ptsToU128 (spB + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
      ptsToU128 (spB + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
      ptsTo (spB + 0x1c40#64) .full
        (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
      ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
      ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spB + 0x1c78#64) 0x18) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spB + 0x994#64) 0x12fc ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo_len (bs := kpkRaw) (spB + 0x9c0#64) 1568 hkpk_len (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := ctBs) (spB + 0xfe0#64) 1568 hct_len (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes64 ctBuf) (spB + 0x1600#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes64 1568#64) (spB + 0x1608#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0)) (spB + 0x1c20#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spB + 0x1c30#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))
                  (spB + 0x1c40#64) 32 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes64 192#64 ++ leBytes64 secBuf) (spB + 0x1c60#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes64 128#64) (spB + 0x1c70#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm994 := uninit_seg (spB + 0x994#64) [0x2c, 1568, 1568, 8, 8, 1552, 16, 16, 32, 16, 8, 0x18] (N := 0x12fc)
  exact Reaches.mono_pre
    (by rw [hm994]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem bug34_derive_1070_to_1098 {Rest : SepProp} {rb0 rD0 : MachineRegs}
    {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsp : rD0.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rD0.x19 = sretPtr)
    (hx20 : rD0.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rD0.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx25 : rD0.x25 = secBuf) (hx26 : rD0.x26 = 192#64) (hx27 : rD0.x27 = 128#64)
    (hx28 : rD0.x28 = ctLen) (hx29 : rD0.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rD0)
    (hok : ∀ rEnd : MachineRegs, let spB := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      rEnd.sp = spB + 0x10#64 → rEnd.x19 = sretPtr → rEnd.x20 = spB + 0x348#64 →
      rEnd.x21 = spB + 0x3c8#64 → rEnd.x28 = ctLen → rEnd.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1098#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
          ptsToU64 (spB + 0x70#64) .full ctPtr ∗ HandshakeKeysAt (spB + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spB + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spB := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1070#64)
      (ctx ∗ regsOwn rD0 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
        ptsToU64 (spB + 0x70#64) .full ctPtr ∗
        ptsToUninit (spB + 0x930#64) 100 ∗ ptsToUninit (spB + 0x994#64) 0x2c ∗
        ptsTo (spB + 0x9c0#64) .full kpkRaw ∗ ptsTo (spB + 0xfe0#64) .full ctBs ∗
        ptsToU64 (spB + 0x1600#64) .full ctBuf ∗ ptsToU64 (spB + 0x1608#64) .full 1568#64 ∗
        ptsToUninit (spB + 0x1610#64) 1552 ∗
        ptsToU128 (spB + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spB + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spB + 0x1c40#64) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spB + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗
        ptsTo (secBuf + 128#64) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsToUninit (secBuf + 160#64) 32 ∗ m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1080
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1094
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; have _ := hrem; have _ := hsec_ne; have _ := hsec_bnd
  intro spB secPrefix
  have hsec_join : (ptsTo secBuf .full secPrefix ∗ ptsTo (secBuf + 128#64) .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))) =
      ptsTo secBuf .full (initBuildSecrets dh1 dh2 dh3 none ssBs) := by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hss_len]
    have ha := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := secPrefix) (bs2 := ssBs)
      (by rw [hsec_len, hss_len]; decide)).symm
    rw [show BitVec.ofNat 64 secPrefix.length = 128#64 by rw [hsec_len]] at ha
    simpa only [initBuildSecrets, Option.getD_none, List.append_nil] using ha
  sep_rw [Entails.of_eq hsec_join]
  have hsecrets_len : (initBuildSecrets dh1 dh2 dh3 none ssBs).length = 160 := by
    change (secPrefix ++ [] ++ ssBs).length = 160
    rw [List.append_nil, List.length_append, hsec_len, hss_len]
  rw [regs_eq_of_fields rD0
    ({ rD0 with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x25 := secBuf, x26 := 192#64, x27 := 128#64, x28 := ctLen, x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h27 := hx27)
    (h28 := hx28) (h29 := hx29) (hsp := hsp)]; dsimp only [spB]
  sym_steps to 0x1080; sym_bind_regs rDer
  rw [regs_eq_of_fields rDer
    { rDer with x1 := BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 none ssBs).length }
    (h1 := by dsimp only [rDer]; rw [hsecrets_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.handshake_keys_derive_ok ((rb0.sp - 7408#64) + 0x930#64) secBuf .full
    (initBuildSecrets dh1 dh2 dh3 none ssBs) paS saS)
  have hcsD := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_ptsTo_len (bs := initBuildSecrets dh1 dh2 dh3 none ssBs) secBuf 160
      hsecrets_len (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit secBuf 160 32 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1094
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m secBuf 192 paS saS hpl.runtime hs.runtimeCtx hm)
  have hcsF3 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rEnd
  refine reaches_reset_tail_994 (rb0.sp - 7408#64) ctBuf secBuf hkpk_len hct_len
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hok rEnd rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD)) hcsF3))

set_option maxHeartbeats 400000 in
private theorem bug34_post_serialize_1020_to_1098 {Rest : SepProp} {rb0 rSer : MachineRegs}
    {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf ssBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hct_ne : ctBuf ≠ 0#64) (hss_ne : ssBuf ≠ 0#64) (hss_bnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rSer.sp = (rb0.sp - 7408#64) + 0x10#64) (hx0 : rSer.x0 = ctPtr) (hx1 : rSer.x1 = ctLen)
    (hx19 : rSer.x19 = sretPtr) (hx20 : rSer.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rSer.x21 = (rb0.sp - 7408#64) + 0x3c8#64) (hx25 : rSer.x25 = ssBuf)
    (hx26 : rSer.x26 = ctBuf) (hx29 : rSer.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rSer)
    (hok : ∀ rEnd : MachineRegs, let spB := rb0.sp - 7408#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      rEnd.sp = spB + 0x10#64 → rEnd.x19 = sretPtr → rEnd.x20 = spB + 0x348#64 →
      rEnd.x21 = spB + 0x3c8#64 → rEnd.x28 = ctLen → rEnd.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1098#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
          ptsToU64 (spB + 0x70#64) .full ctPtr ∗ HandshakeKeysAt (spB + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spB + 0x994#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spB := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1020#64)
      (ctx ∗ regsOwn rSer ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
        ptsToUninit (spB + 0x70#64) 8 ∗
        ptsToUninit (spB + 0x930#64) 100 ∗ ptsToUninit (spB + 0x994#64) 0x2c ∗
        ptsTo (spB + 0x9c0#64) .full kpkRaw ∗ ptsTo (spB + 0xfe0#64) .full ctBs ∗
        ptsToU64 (spB + 0x1600#64) .full ctBuf ∗ ptsToU64 (spB + 0x1608#64) .full 1568#64 ∗
        ptsToUninit (spB + 0x1610#64) 1552 ∗
        ptsToU128 (spB + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spB + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spB + 0x1c40#64) .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spB + 0x1c78#64) 0x18 ∗
        ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
        ptsTo ssBuf .full
          (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        m.Block ssBuf 32 ∗ ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1034
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x106c
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; have _ := hrem; have _ := hct_ne; have _ := hss_ne; have _ := hss_bnd
  intro spB secPrefix
  rw [regs_eq_of_fields rSer
    ({ rSer with
        sp := spB + 0x10#64, x0 := ctPtr, x1 := ctLen, x19 := sretPtr, x20 := spB + 0x348#64,
        x21 := spB + 0x3c8#64, x25 := ssBuf, x26 := ctBuf, x29 := spB + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25)
    (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [spB]
  sym_steps to 0x1034
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m ctBuf 1568 paS saS hpl.runtime hs.runtimeCtx hm)
  have hcsF1 := ‹CalleeSavedPreserved _ _›
  have hsec_uninit : ptsToUninit (secBuf + 128#64) 64 =
      (ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (secBuf + 128#64) [32, 32]
  sep_rw [Entails.of_eq hsec_uninit]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x106c
  sep_rw [Entails.of_eq (show ptsTo ssBuf .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) =
      ptsTo ssBuf .full ssBs by rw [← ptsToU128_pair_eq, ← split32_qpair ssBuf .full ssBs hss_len])]
  refine reaches_forget_ptsTo_len (bs := ssBs) ssBuf 32 hss_len (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_rt_ctx m ssBuf 32 paS saS hpl.runtime hs.runtimeCtx hm)
  have hcsF2 := ‹CalleeSavedPreserved _ _›; sym_bind_regs rD0
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
    (bug34_derive_1070_to_1098 (rb0 := rb0) (rD0 := rD0) (rem := rem) (paS := paS) (saS := saS) (Rest := Rest)
      sretPtr ctPtr ctLen ctBuf secBuf kpkRaw ctBs ssBs dh1 dh2 dh3
      hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsF1)) hcsF2) hok)

set_option maxHeartbeats 400000 in
private theorem bug34_encaps_fe4_to_1020 {KeepFf0 : SepProp} {rb0 rSs : MachineRegs}
    {rem pa3a sa3a : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ssBuf : BitVec 64) (ctBs : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hct_len : ctBs.length = 1568) (hpa3a : 415744 ≤ pa3a) (hsa3a : 64 ≤ sa3a)
    (hsp : rSs.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rSs.x19 = sretPtr)
    (hx20 : rSs.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rSs.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx25 : rSs.x25 = ssBuf) (hx29 : rSs.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rSs)
    (hokFf0 : ∀ (ctPtr ctLen ctBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spB := rb0.sp - 7408#64
      ctBuf ≠ 0#64 → pa3a - 415744 ≤ paS → sa3a - 64 ≤ saS → rSer.sp = spB + 0x10#64 →
      rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr →
      rSer.x20 = spB + 0x348#64 → rSer.x21 = spB + 0x3c8#64 → rSer.x25 = ssBuf →
      rSer.x26 = ctBuf → rSer.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1020#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow (spB + 0x10#64) rem ∗ ptsTo (spB + 0xfe0#64) .full ctBs ∗
          ptsToU64 (spB + 0x1600#64) .full ctBuf ∗ ptsToU64 (spB + 0x1608#64) .full 1568#64 ∗
          ptsToUninit (spB + 0x1610#64) 1552 ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗ m.Heap paS saS ∗ KeepFf0) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xfe4#64)
      (ctx ∗ regsOwn rSs ∗ StackBelow (spB + 0x10#64) rem ∗ ptsTo (spB + 0xfe0#64) .full ctBs ∗
        ptsTo (spB + 0x1600#64) .full ctBs ∗ m.Heap pa3a sa3a ∗ KeepFf0) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xfe4
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xff0
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1008
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x101c
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; have _ := hrem
  have h2_eq : 2 * 207872 = 415744 := by clear * -; omega
  obtain ⟨C, hC_mc, hC2, hpa3a_C⟩ :
      ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧
        (∀ x y, x - 415744 ≤ y ↔ x - 2 * C ≤ y) ∧ 2 * C ≤ pa3a :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ => by rw [h2_eq], by rw [h2_eq]; exact hpa3a⟩
  clear h2_eq hpa3a; intro spB; dsimp only [spB]
  rw [regs_eq_of_fields rSs
    ({ rSs with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x25 := ssBuf, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h29 := hx29) (hsp := hsp)]
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS2 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xff0; sym_bind_regs rReq2
  rw [regs_eq_of_fields rReq2 { rReq2 with x0 := 1568#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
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
  · sym_steps to 0x1008; sym_bind_regs rMc2
    have hmc2_ne : rMc2.x0 ≠ 0#64 := hct_ne
    have hdst_mc2 : rMc2.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_len]; exact hct_bnd
    have hsrc_mc2 : rMc2.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMc2]; simp [hct_len]; bv_omega
    have hlen_mc2 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMc2 { rMc2 with x2 := BitVec.ofNat 64 ctBs.length }
      (h2 := by dsimp only [rMc2]; simp [hct_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full ctBs hpl.sym_memcpy hctx.memcpy)
    have hcsMc2 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_ptsTo_len (bs := ctBs) ((rb0.sp - 7408#64) + 0x1600#64) 1568 hct_len
      (by sep_frame; exact Entails.rfl) ?_
    have h1600_hdr : ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 1568 =
        (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 1552) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 8, 1552]
    sep_rw [Entails.of_eq h1600_hdr]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x101c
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
    exact Reaches.mono_pre (by sep_perm)
      (hokFf0 rSer.x0 rSer.x1 rMc2.x0 pa3c sa3c rSer hmc2_ne (hC2 _ _ |>.mpr (by omega)) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
          (simdCsEq_of_cs hsimd hcsS2)) hcsA2)) hcsMc2)) hcsSer))

set_option maxHeartbeats 400000 in
private theorem bug34_encaps_fa0_to_1020 {KeepEnc : SepProp} {rb0 rFac : MachineRegs}
    {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (kpkRaw tape1 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568)
    (henc_ok : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates kpkRaw)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hF_sp : rFac.sp = (rb0.sp - 7408#64) + 0x10#64) (hF_0 : rFac.x0 = (rb0.sp - 7408#64) + 0x9c0#64)
    (hF_1 : rFac.x1 = (rb0.sp - 7408#64) + 0xfe0#64) (hF_8 : rFac.x8 = (rb0.sp - 7408#64) + 0x1600#64)
    (hF_19 : rFac.x19 = sretPtr) (hF_20 : rFac.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hF_21 : rFac.x21 = (rb0.sp - 7408#64) + 0x3c8#64) (hF_29 : rFac.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hF_simd : SimdCsEq rb0 rFac)
    (hokEnc : ∀ (ctPtr ctLen ctBuf ssBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spB := rb0.sp - 7408#64
      let (ctBs, ssBs) := pops.kyberEncaps kpkRaw (initKemCoins tape1)
      Kyber1024EncapsTerminates kpkRaw → ctBs.length = 1568 → ssBs.length = 32 →
      ctBuf ≠ 0#64 → ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
      pa3 - 623616 ≤ paS → sa3 - 96 ≤ saS → rSer.sp = spB + 0x10#64 → rSer.x0 = ctPtr → rSer.x1 = ctLen →
      rSer.x19 = sretPtr → rSer.x20 = spB + 0x348#64 → rSer.x21 = spB + 0x3c8#64 →
      rSer.x25 = ssBuf → rSer.x26 = ctBuf → rSer.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1020#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow (spB + 0x10#64) rem ∗ ptsTo (spB + 0x9c0#64) .full kpkRaw ∗
          ptsTo (spB + 0xfe0#64) .full ctBs ∗ ptsToU64 (spB + 0x1600#64) .full ctBuf ∗
          ptsToU64 (spB + 0x1608#64) .full 1568#64 ∗ ptsToUninit (spB + 0x1610#64) 1552 ∗
          ptsToU128 (spB + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
          ptsToU128 (spB + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
          ptsTo (spB + 0x1c40#64) .full
            (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
          ptsTo ssBuf .full
            (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          m.Block ssBuf 32 ∗ m.Heap paS saS ∗ KeepEnc) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xfa0#64)
      (ctx ∗ regsOwn rFac ∗ StackBelow (spB + 0x10#64) rem ∗ ptsTo (spB + 0x9c0#64) .full kpkRaw ∗
        ptsTo (spB + 0xfe0#64) .full (initKemCoins tape1) ∗
        ptsToUninit (spB + 0x1000#64) 0x600 ∗ ptsToUninit (spB + 0x1600#64) 4 ∗
        ptsToUninit (spB + 0x1604#64) 1596 ∗ ptsToUninit (spB + 0x1c40#64) 32 ∗
        m.Heap pa3 sa3 ∗ KeepEnc) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xfa0
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xfb4
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xfc4
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xfd0
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; have _ := hrem
  have h3_eq : 3 * 207872 = 623616 := by clear * -; omega
  have h2_eq : 2 * 207872 = 415744 := by clear * -; omega
  obtain ⟨C, hC_mc, hC1_207, hC2_le, hpa3_C⟩ :
      ∃ C, (∀ req, req ≤ 1600 → mallocPhysCost req ≤ C) ∧ (∀ x y, x - C ≤ y → x - 207872 ≤ y) ∧
        (∀ y, 2 * C ≤ y → 415744 ≤ y) ∧ 3 * C ≤ pa3 :=
    ⟨207872, fun _ => mallocPhysCost_le_of_le_1600, fun _ _ h => h,
      fun _ h => by rwa [← h2_eq], by rw [h3_eq]; exact hpa3⟩
  clear h3_eq h2_eq hpa3; intro spB; dsimp only [spB]
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 4 1596 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  rw [regs_eq_of_fields rFac
    ({ rFac with
        sp := (rb0.sp - 7408#64) + 0x10#64, x0 := (rb0.sp - 7408#64) + 0x9c0#64,
        x1 := (rb0.sp - 7408#64) + 0xfe0#64, x8 := (rb0.sp - 7408#64) + 0x1600#64,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h0 := hF_0) (h1 := hF_1) (h8 := hF_8) (h19 := hF_19) (h20 := hF_20)
    (h21 := hF_21) (h29 := hF_29) (hsp := hF_sp)]
  by_cases hterm : Kyber1024EncapsTerminates kpkRaw
  · (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_ok hmlkem ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    have hcsE := ‹CalleeSavedPreserved _ _›
    let ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1
    let ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
    obtain ⟨hct_len0, hss_len0⟩ := hproto.encaps_len kpkRaw (initKemCoins tape1) hkpk_len (initKemCoins_length tape1)
    have hct_len : ctBs.length = 1568 := hct_len0
    have hss_len : ssBs.length = 32 := hss_len0
    clear hct_len0 hss_len0
    have h1600_sp : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (ctBs ++ ssBs) =
        (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full ctBs ∗ ptsTo ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs) := by
      have ha := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
        (bs1 := ctBs) (bs2 := ssBs) (by simp [hct_len, hss_len])
      rw [show BitVec.ofNat 64 ctBs.length = 0x620#64 by simp [hct_len],
        show ((rb0.sp - 7408#64) + 0x1600#64) + 0x620#64 = (rb0.sp - 7408#64) + 0x1c20#64 by bv_omega] at ha
      exact ha
    sep_rw [Entails.of_eq h1600_sp]
    refine reaches_forget_ptsTo_len (bs := initKemCoins tape1) ((rb0.sp - 7408#64) + 0xfe0#64) 32
        (initKemCoins_length tape1) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 0x600 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    simp only [Nat.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xfb4; sym_bind_regs rMcCt
    have hdst_mc1 : rMcCt.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMcCt]; simp [hct_len]; bv_omega
    have hsrc_mc1 : rMcCt.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMcCt]; simp [hct_len]; bv_omega
    have hlen_mc1 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
    rw [regs_eq_of_fields rMcCt { rMcCt with x2 := BitVec.ofNat 64 ctBs.length }
      (h2 := by dsimp only [rMcCt]; simp [hct_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (memcpy_uninit_ctx_ok .full ctBs hpl.sym_memcpy hctx.memcpy)
    have hcsMc1 := ‹CalleeSavedPreserved _ _›
    have hsp_ss := split32_qpair ((rb0.sp - 7408#64) + 0x1c20#64) .full ssBs hss_len
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp_ss)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xfc4
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
    have hcsS1 := ‹CalleeSavedPreserved _ _›
    sym_steps to 0xfd0; sym_bind_regs rReq1
    rw [regs_eq_of_fields rReq1 { rReq1 with x0 := 32#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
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
    · sym_steps to 0xfe4; sym_bind_regs rSs
      have hsimd_ss : SimdCsEq rb0 rSs :=
        simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
          (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hF_simd) hcsE)) hcsMc1)) hcsS1)) hcsA1)
      have hpa3a_207 : pa3 - 207872 ≤ pa3a := hC1_207 _ _ hpa3a_ge
      exact Reaches.mono_pre (by sep_perm)
        (bug34_encaps_fe4_to_1020 (rb0 := rb0) (rSs := rSs) (rem := rem) (pa3a := pa3a) (sa3a := sa3a)
          (KeepFf0 := ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full kpkRaw ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c20#64) .full (word128OfBytesLE ssBs 0) ∗
            ptsToU128 ((rb0.sp - 7408#64) + 0x1c30#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
            ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full
              (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            ptsTo rSs.x25 .full
              (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
            m.Block rSs.x25 32 ∗ KeepEnc)
          sretPtr rSs.x25 ctBs hpl hctx hm hproto hs hsp0 hf_le hrem hct_len
          (hC2_le _ (by clear hpa3a_207; omega)) (by clear hpa3a_207; omega)
          rfl rfl rfl rfl rfl rfl hsimd_ss
          fun ctPtr ctLen ctBuf paS saS rSer hct_ne hpaS hsaS hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd =>
            Reaches.mono_pre (by sep_perm)
              (hokEnc ctPtr ctLen ctBuf rSs.x25 paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd
                (Nat.le_trans (by rw [show 623616 = 207872 + 415744 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hpa3a_207 415744) hpaS)
                (Nat.le_trans (by rw [show (96 : Nat) = 32 + 64 from rfl, ← Nat.sub_sub]; exact Nat.sub_le_sub_right hsa3a_ge 64) hsaS)
                hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd))
  · have hexc : pops.allowSampleNttExcuse := henc_ok.resolve_right hterm
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.kyber_encaps_stuck_ok hexc ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full .full kpkRaw (initKemCoins tape1))
    exact reaches_contradict_false (by sep_cancel)

/-! ## 2. Step 4 Helpers (`0x1098..0x12e4`): `sendKp`, `RootKey::create_chain`, & `spqr::initial_state` -/

set_option maxHeartbeats 400000 in
private theorem bug34_rearrange_keys_1098_to_1110 {Rest : SepProp} {rb0 r8 : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctLen np2 : BitVec 64) {dqTape : Dfrac} (rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : r8.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx28 : r8.x28 = ctLen) (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (hk : ∀ rA : MachineRegs, let spB := rb0.sp - 7408#64
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      rk.length = 32 → pqrKey.length = 32 → rA.sp = spB + 0x10#64 → rA.x19 = sretPtr →
      rA.x20 = spB + 0x348#64 → rA.x21 = spB + 0x3c8#64 → rA.x24 = spB + 0x8b0#64 →
      rA.x28 = ctLen → rA.x29 = spB + 0x1c90#64 → SimdCsEq rb0 rA →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1110#64)
        (ctx ∗ regsOwn rA ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x5f0#64) 0x2c0 ∗
          ptsTo (spB + 0x8b0#64) .full rk ∗ ChainKeyAt (spB + 0x8d0#64) .full ck ∗
          ptsToUninit (spB + 0x8f4#64) 0x0c ∗ ptsTo (spB + 0x900#64) .full pqrKey ∗
          ptsToUninit (spB + 0x920#64) 0xce0 ∗ ptsTo (spB + 0x1600#64) .full (coinsDraw tape2 32).1 ∗
          ptsToUninit (spB + 0x1620#64) 0x670 ∗ CoinsState pl dqTape np3 tape3 ∗ Rest) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1098#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow (spB + 0x10#64) rem ∗ ptsToUninit (spB + 0x5f0#64) 0x340 ∗
        HandshakeKeysAt (spB + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spB + 0x994#64) 0x12fc ∗ CoinsState pl dqTape np2 tape2 ∗ Rest) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x110c
  have _ := hrem; intro spB
  have hspF_al : (spB + 0x10#64).toNat % 16 = 0 := by dsimp only [spB]; bv_omega
  have _ := hspF_al; dsimp only [HandshakeKeysAt, ChainKeyAt]; sym_open_inv as ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5f0_sp : ptsToUninit (spB + 0x5f0#64) 0x340 =
      (ptsToUninit (spB + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spB + 0x890#64) 16 ∗ ptsToUninit (spB + 0x8a0#64) 8 ∗
        ptsToUninit (spB + 0x8a8#64) 8 ∗ ptsToUninit (spB + 0x8b0#64) 8 ∗ ptsToUninit (spB + 0x8b8#64) 16 ∗
        ptsToUninit (spB + 0x8c8#64) 8 ∗ ptsToUninit (spB + 0x8d0#64) 16 ∗ ptsToUninit (spB + 0x8e0#64) 16 ∗
        ptsToUninit (spB + 0x8f0#64) 4 ∗ ptsToUninit (spB + 0x8f4#64) 0x0c ∗ ptsToUninit (spB + 0x900#64) 8 ∗
        ptsToUninit (spB + 0x908#64) 16 ∗ ptsToUninit (spB + 0x918#64) 8 ∗ ptsToUninit (spB + 0x920#64) 0x10) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0x5f0#64) [0x2a0, 16, 8, 8, 8, 16, 8, 16, 16, 4, 0x0c, 8, 16, 8, 0x10]
  have h994_sp : ptsToUninit (spB + 0x994#64) 0x12fc =
      (ptsToUninit (spB + 0x994#64) 0xc6c ∗ ptsToUninit (spB + 0x1600#64) 16 ∗
        ptsToUninit (spB + 0x1610#64) 16 ∗ ptsToUninit (spB + 0x1620#64) 0x670) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0x994#64) [0xc6c, 16, 16, 0x670]
  sep_rw [Entails.of_eq h5f0_sp]; sep_rw [Entails.of_eq h994_sp]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spB + 0x930#64) hrk32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spB + 0x950#64) hpqr32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_qpair (spB + 0x970#64) .full _ hck32)]
  rw [regs_eq_of_fields r8
    ({ r8 with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x28 := ctLen, x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  dsimp only [spB]; sym_steps to 0x110c
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x8b0#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x900#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x8d0#64) .full _ hck32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x930#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x950#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x970#64) .full _ hck32).symm)]
  have hfold_ck : (ptsTo ((rb0.sp - 7408#64) + 0x8d0#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 ((rb0.sp - 7408#64) + 0x8f0#64) .full ck.index) ⊢
      ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_ck (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x890#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x8a0#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x930#64) 32 hrk32 (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x950#64) 32 hpqr32 (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x970#64) 32 hck32 (by sep_frame; exact Entails.rfl)
              (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x990#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm_all : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2a0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x8a0#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8a8#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0x10 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x930#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x950#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x970#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x990#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x994#64) 0xc6c ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 16 ⊢
      ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 := by
    rw [uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2a0, 16, 8, 8] (N := 0x2c0),
      uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [0x10, 32, 32, 32, 4, 0xc6c] (N := 0xce0),
      uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [16, 16] (N := 32)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hm_all (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (coins_fill_uninit_drop_ctx_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np2 32 tape2 hpl.coins hctx.coins)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_bind_regs rA; rw [drop_min_length_eq tape2 32]
  exact Reaches.mono_pre (by sep_perm)
    (hk rA hrk32 hpqr32 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC))

set_option maxHeartbeats 400000 in
private theorem bug34_sendkp_derive_1110_to_1158 {Frame : SepProp} {rb0 rA : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp} (sretPtr ctLen : BitVec 64) (tape2 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hsp : rA.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rA.x19 = sretPtr)
    (hx20 : rA.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rA.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx24 : rA.x24 = (rb0.sp - 7408#64) + 0x8b0#64) (hx28 : rA.x28 = ctLen)
    (hx29 : rA.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rA)
    (hk : ∀ rM : MachineRegs, rM.sp = (rb0.sp - 7408#64) + 0x10#64 → rM.x19 = sretPtr →
      rM.x20 = (rb0.sp - 7408#64) + 0x348#64 → rM.x21 = (rb0.sp - 7408#64) + 0x3c8#64 →
      rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64 →
      rM.x24 = (rb0.sp - 7408#64) + 0x8b0#64 → rM.x25 = (rb0.sp - 7408#64) + 0x1600#64 →
      rM.x28 = ctLen → rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1158#64)
        (ctx ∗ regsOwn rM ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full
            (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1110#64)
      (ctx ∗ regsOwn rA ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape2 32).1 ∗ Frame) post := by
  have hbnds : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 ∧
      ((rb0.sp - 7408#64) + 0x9c0#64).toNat + 32 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7408#64) + 0xfe0#64).toNat + 32 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx24 hx28 hx29 hsimd
    exact ⟨by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h9c0_32, hfe0_32⟩
  have _ := hctx.initiate; have _ := hpl.no_veneers bug34InitiateAtom.id 0x1154
  have _ := hspF_al; have _ := hrem; have _ := h9c0_32; have _ := hfe0_32
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  have hsplit_3 : ∀ (x0 x31 : BitVec 8),
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full ([x0] ++ mid30 ++ [x31]) =
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full x0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full x31) := fun x0 x31 => by
    rw [List.append_assoc]
    have h1 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
      (bs1 := [x0]) (bs2 := mid30 ++ [x31]) (by simp [hl30])
    have h2 := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full)
      (bs1 := mid30) (bs2 := [x31]) (by simp [hl30])
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd, hl30] at h1 h2
    rw [h1, h2]; rfl
  have hraw_sp : ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape2 32).1 =
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full b0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full b31) := by
    rw [hraw_eq]; exact hsplit_3 b0 b31
  have h920_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9c0#64) 32 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 16 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xff0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [0xa0, 32, 16, 16, 0x5e0, 16, 16, 0x600]
  sep_rw [Entails.of_eq hraw_sp]; sep_rw [Entails.of_eq h920_sp]
  rw [regs_eq_of_fields rA
    ({ rA with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x24 := (rb0.sp - 7408#64) + 0x8b0#64,
        x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1144
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; exact Entails.of_eq (hsplit_3 _ _).symm
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (AtomSep.sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32)]
  sym_steps to 0x1154
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x1600#64) .full _ hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1600#64) 32 hcl32 (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full
    (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsP := ‹CalleeSavedPreserved _ _›; sym_bind_regs rM
  have hfold_pub : ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full
        (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey := by
    have hp1 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey.bytes.toList =
        CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1) :=
      congrArg CryptoGames.RFC7748.x25519Pubkey (clampScalar_toList_eq h32)
    dsimp only [PublicKeyAt]; rw [hp1, pure_eq_emp h9c0_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_pub (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hk rM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsP))

set_option maxHeartbeats 400000 in
private theorem bug34_sendkp_drop_chain_1158_to_1188 {Rest : SepProp} {rb0 rM : MachineRegs}
    {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctLen : BitVec 64) (rk tape2 : List (BitVec 8)) (theirRk : PublicKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hrk32 : rk.length = 32) (hpa4 : pops.callPhys ≤ pa4) (hsa4 : pops.callSlots ≤ sa4)
    (hspM : rM.sp = (rb0.sp - 7408#64) + 0x10#64) (h19M : rM.x19 = sretPtr)
    (h20M : rM.x20 = (rb0.sp - 7408#64) + 0x348#64) (h21M : rM.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (h22M : rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (h23M : rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64)
    (h24M : rM.x24 = (rb0.sp - 7408#64) + 0x8b0#64) (h25M : rM.x25 = (rb0.sp - 7408#64) + 0x1600#64)
    (h28M : rM.x28 = ctLen) (h29M : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdM : SimdCsEq rb0 rM)
    (hk : ∀ pa5 sa5 (rB : MachineRegs),
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 →
      rB.sp = (rb0.sp - 7408#64) + 0x10#64 → rB.x19 = sretPtr →
      rB.x20 = (rb0.sp - 7408#64) + 0x348#64 → rB.x21 = (rb0.sp - 7408#64) + 0x3c8#64 →
      rB.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rB.x23 = (rb0.sp - 7408#64) + 0x9c0#64 →
      rB.x24 = (rb0.sp - 7408#64) + 0x8b0#64 → rB.x25 = (rb0.sp - 7408#64) + 0x1600#64 →
      rB.x28 = ctLen → rB.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1188#64)
        (ctx ∗ regsOwn rB ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0x78#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full theirRk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x8b0#64) 32 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
          KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full sendKp ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0xc00 ∗
          CreateChainResultOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full
            (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1158#64)
      (ctx ∗ regsOwn rM ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full
          (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗
        (ptsToU64 ((rb0.sp - 7408#64) + 0x78#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full theirRk ∗
          ptsTo ((rb0.sp - 7408#64) + 0x8b0#64) .full rk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ Rest)) post := by
  have hbnds : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 ∧
      ((rb0.sp - 7408#64) + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 ∧
      ((rb0.sp - 7408#64) + 0x9e0#64).toNat + 32 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x8b0#64 ≠ 0#64 ∧
      ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 ∧
      ((rb0.sp - 7408#64) + 0x1600#64).toNat + 72 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h24M h25M h28M h29M hsimdM
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h9c0_64, h9e0_32, h8b0_ne, h1600_al, h1600_72_bnd⟩
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x116c
  have _ := hpl.no_veneers bug34InitiateAtom.id 0x1184
  have _ := hspF_al; have _ := hrem; have _ := h8b0_ne; have _ := h1600_al; have _ := h1600_72_bnd
  have _ := hpa4; have _ := hsa4; have _ := hrk32
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨_, mid30, _, hl30, _, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  rw [regs_eq_of_fields rM
    ({ rM with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x22 := (rb0.sp - 7408#64) + 0xfe0#64,
        x23 := (rb0.sp - 7408#64) + 0x9c0#64, x24 := (rb0.sp - 7408#64) + 0x8b0#64,
        x25 := (rb0.sp - 7408#64) + 0x1600#64, x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := h19M) (h20 := h20M) (h21 := h21M) (h22 := h22M) (h23 := h23M)
    (h24 := h24M) (h25 := h25M) (h28 := h28M) (h29 := h29M) (hsp := hspM)]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x116c
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0x9e0#64) .full _ hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7408#64) + 0xfe0#64) .full _ hcl32).symm)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64) (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have hfold_priv : ptsTo ((rb0.sp - 7408#64) + 0x9e0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey := by
    have hp2 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey.bytes.toList =
        clampScalarBytes (coinsDraw tape2 32).1 := clampScalar_toList_eq h32
    dsimp only [PrivateKeyAt]; rw [hp2, pure_eq_emp h9e0_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_priv (by sep_frame; exact Entails.rfl) ?_
  have h1600_72 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670) =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 72 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) := by
    have h1 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [32, 0x670] (N := 0x690)
    have h2 := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [72, 0x648] (N := 0x690)
    dsimp only [UninitSegments] at h1 h2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [← h1, h2]
  sep_rw [Entails.of_eq h1600_72]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1184; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.root_key_create_chain_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x8b0#64)
    ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x9e0#64) .full .full .full rk theirRk
    (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey pa4 sa4)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩; sym_bind_regs rB
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x8b0#64) 32 hrk32 (by sep_frame; exact Entails.rfl) ?_
  have hm_a00 := uninit_seg ((rb0.sp - 7408#64) + 0xa00#64) [0x5e0, 32, 0x600] (N := 0xc00)
  have hfold_kp2 : (PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey ∗
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey) ⊢
      KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9c0_64, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_kp2 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre
    (by rw [hm_a00]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk pa5 sa5 rB hpa5 hsa5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimdM) hcsX)) hcsC))

set_option maxHeartbeats 400000 in
private theorem bug34_cc_copy_1188_to_121c {Rest : SepProp} {rb0 rB : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctLen : BitVec 64) (sendRk : List (BitVec 8)) (sendCk : ChainKey) (selfS : Bool)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 ≤ rem)
    (hspB : rB.sp = (rb0.sp - 7408#64) + 0x10#64) (h19B : rB.x19 = sretPtr)
    (h20B : rB.x20 = (rb0.sp - 7408#64) + 0x348#64) (h21B : rB.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (h22B : rB.x22 = (rb0.sp - 7408#64) + 0xfe0#64) (h24B : rB.x24 = (rb0.sp - 7408#64) + 0x8b0#64)
    (h25B : rB.x25 = (rb0.sp - 7408#64) + 0x1600#64) (h28B : rB.x28 = ctLen)
    (h29B : rB.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdB : SimdCsEq rb0 rB)
    (hk : ∀ (padSpqr : List (BitVec 8)) (rAfterCp : MachineRegs),
      sendRk.length = 32 → padSpqr.length = 4 →
      rAfterCp.sp = (rb0.sp - 7408#64) + 0x10#64 →
      rAfterCp.x0 = (if selfS then 0xffffffff#64 else 25000#64) → rAfterCp.x1 = 2000#64 →
      rAfterCp.x19 = sretPtr → rAfterCp.x20 = (rb0.sp - 7408#64) + 0x348#64 →
      rAfterCp.x21 = (rb0.sp - 7408#64) + 0x3c8#64 → rAfterCp.x22 = (rb0.sp - 7408#64) + 0xfe0#64 →
      rAfterCp.x23 = (rb0.sp - 7408#64) + 0x1c40#64 → rAfterCp.x28 = ctLen →
      rAfterCp.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rAfterCp →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x121c#64)
        (ctx ∗ regsOwn rAfterCp ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
          ptsToU8 ((rb0.sp - 7408#64) + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗
          ChainKeyAt ((rb0.sp - 7408#64) + 0x920#64) .full sendCk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗
          ptsTo ((rb0.sp - 7408#64) + 0x1624#64) .full padSpqr ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗
          ptsTo ((rb0.sp - 7408#64) + 0x1c40#64) .full sendRk ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1188#64)
      (ctx ∗ regsOwn rB ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x8b0#64) 32 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0xc00 ∗
        CreateChainResultOwn m.Block ((rb0.sp - 7408#64) + 0x1600#64) .full (.ok (sendRk, sendCk)) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648 ∗ Rest) post := by
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by
    clear hk hproto hctx hpl hspB h19B h20B h21B h22B h24B h25B h28B h29B hsimdB; bv_omega
  have h920_36 : ((rb0.sp - 7408#64) + 0x920#64).toNat + 36 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hspB h19B h20B h21B h22B h24B h25B h28B h29B hsimdB; bv_omega
  have _ := hctx.initiate; have _ := hpl.no_veneers bug34InitiateAtom.id 0x1218
  have _ := hspF_al; have _ := hrem
  dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨_, hsrk32⟩
  obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ :=
    split_createChain_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x1c40#64)
      ((rb0.sp - 7408#64) + 0x920#64) sendCk hsrk32 h920_36
  refine reaches_apply_sub hsrc_cc (by sep_frame; exact Entails.rfl) ?_
  have hsp_cc : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8b0#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0xc00 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) ⊢
      ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x924#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x934#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x944#64) 0x7c ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x5f8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c40#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1c44#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c54#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1c5c#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1c60#64) 0x30 := by
    have s1 := uninit_seg ((rb0.sp - 7408#64) + 0x5f0#64) [0x2c0, 32] (N := 0x2e0)
    have s2 := uninit_seg ((rb0.sp - 7408#64) + 0x920#64) [4, 16, 16, 0x7c] (N := 0xa0)
    have s3 := uninit_seg ((rb0.sp - 7408#64) + 0xa00#64) [0x5e0, 32, 0x600] (N := 0xc00)
    have s4 := uninit_seg ((rb0.sp - 7408#64) + 0x1648#64) [0x5f8, 4, 16, 8, 4, 0x30] (N := 0x648)
    rw [s1, s2, s3, s4]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hsp_cc (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rB
    ({ rB with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x22 := (rb0.sp - 7408#64) + 0xfe0#64,
        x24 := (rb0.sp - 7408#64) + 0x8b0#64, x25 := (rb0.sp - 7408#64) + 0x1600#64,
        x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := h19B) (h20 := h20B) (h21 := h21B) (h22 := h22B) (h24 := h24B) (h25 := h25B)
    (h28 := h28B) (h29 := h29B) (hsp := hspB)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x1218; sym_bind_regs rCp
  rw [pack64_lo32 w28 ck0, pack64_hi32 w28 ck0]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_srk hdst_sck
  refine reaches_apply_sub hdst_srk (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hdst_sck (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 ((rb0.sp - 7408#64) + 0x1604#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1608#64) 16 rfl (by dsimp only [AtomSep.ptsToU128]; sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1618#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1620#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1628#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x1638#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm1600 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1604#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 16 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1638#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x5f8) =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1624#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618) := by
    have a := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [4, 4, 16, 8, 8, 16, 16, 0x5f8] (N := 0x640)
    have b := uninit_seg ((rb0.sp - 7408#64) + 0x1600#64) [8, 8, 4, 4, 8, 4, 4, 0x618] (N := 0x640)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b; exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq hm1600) (by sep_frame; exact Entails.rfl)
    (reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x1624#64) 4 (by sep_frame; exact Entails.rfl) fun padSpqr hpadSpqr => ?_)
  have hx0_cp : (BitVec.zeroExtend 32 (if selfS = true then 1#8 else 0#8) != 0#32) = selfS := by cases selfS <;> decide
  have _ := hx0_cp; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.spqr_chain_params_ok selfS); have hcsCp := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rAfterCp
  exact Reaches.mono_pre (by sep_perm)
    (hk padSpqr rAfterCp hsrk32 hpadSpqr rfl hx0_ret hx1_ret rfl rfl rfl rfl
      (by change rCp.x23 = _; dsimp only [rCp]; bv_omega) rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 hsimdB) hcsCp))

set_option maxHeartbeats 400000 in
private theorem bug34_spqr_init_121c_to_1260 {Rest : SepProp} {rb0 rAfterCp : MachineRegs}
    {rem pa5 sa5 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctLen : BitVec 64) (pqrKey padSpqr : List (BitVec 8)) (selfS : Bool)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpqr32 : pqrKey.length = 32) (hpadSpqr : padSpqr.length = 4)
    (hpa5 : pops.callPhys ≤ pa5) (hsa5 : pops.callSlots ≤ sa5)
    (hsp : rAfterCp.sp = (rb0.sp - 7408#64) + 0x10#64)
    (hx0 : rAfterCp.x0 = if selfS then 0xffffffff#64 else 25000#64) (hx1 : rAfterCp.x1 = 2000#64)
    (hx19 : rAfterCp.x19 = sretPtr) (hx20 : rAfterCp.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rAfterCp.x21 = (rb0.sp - 7408#64) + 0x3c8#64) (hx22 : rAfterCp.x22 = (rb0.sp - 7408#64) + 0xfe0#64)
    (hx23 : rAfterCp.x23 = (rb0.sp - 7408#64) + 0x1c40#64) (hx28 : rAfterCp.x28 = ctLen)
    (hx29 : rAfterCp.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rAfterCp)
    (hk : ∀ pa6 sa6 (rS : MachineRegs), pa5 - pops.callPhys ≤ pa6 → sa5 - pops.callSlots ≤ sa6 →
      rS.sp = (rb0.sp - 7408#64) + 0x10#64 → rS.x19 = sretPtr → rS.x20 = (rb0.sp - 7408#64) + 0x348#64 →
      rS.x21 = (rb0.sp - 7408#64) + 0x3c8#64 → rS.x22 = (rb0.sp - 7408#64) + 0xfe0#64 →
      rS.x23 = (rb0.sp - 7408#64) + 0x1c40#64 → rS.x24 = (rb0.sp - 7408#64) + 0x1600#64 →
      rS.x28 = ctLen → rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rS →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1260#64)
        (ctx ∗ regsOwn rS ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
          SpqrByteVecResultOwn m.Block ((rb0.sp - 7408#64) + 0xfe0#64) .full
            (spqrInitialStateRes F K (initSpqrParams pqrKey selfS)) ∗
          SpqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64) .full .full
            (initSpqrParams pqrKey selfS) ∗ m.Heap pa6 sa6 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x121c#64)
      (ctx ∗ regsOwn rAfterCp ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
        ptsTo ((rb0.sp - 7408#64) + 0x900#64) .full pqrKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1608#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1610#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1614#64) 4 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 4 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1624#64) .full padSpqr ∗ m.Heap pa5 sa5 ∗ Rest) post := by
  have hbnds : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 ∧
      ((rb0.sp - 7408#64) + 0x1600#64).toNat + 0x28 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x900#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0x900#64).toNat + 32 ≤ 2 ^ 64 ∧
      (rb0.sp - 7408#64) + 0x1600#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0x1600#64).toNat % 8 = 0 ∧
      (rb0.sp - 7408#64) + 0xfe0#64 ≠ 0#64 ∧ ((rb0.sp - 7408#64) + 0xfe0#64).toNat % 8 = 0 ∧
      ((rb0.sp - 7408#64) + 0xfe0#64).toNat + 32 ≤ 2 ^ 64 := by
    clear hk hproto hctx hpl hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx28 hx29 hsimd
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
      by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h1600_40, h900_ne, h900_32, h1600_ne, h1600_al, hfe0_ne, hfe0_al, hfe0_32⟩
  have hauth_lt : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  have _ := hctx.initiate; have _ := hpl.no_veneers bug34InitiateAtom.id 0x125c
  have _ := h1600_ne; have _ := h1600_al; have _ := hfe0_ne; have _ := hfe0_al
  have _ := hfe0_32; have _ := hauth_lt; have _ := hrem; have _ := hpa5; have _ := hsa5; have _ := hspF_al
  refine reaches_pers_extract (bug34_cst8_off48_u64 hctx) ?_
  rw [regs_eq_of_fields rAfterCp
    ({ rAfterCp with
        sp := (rb0.sp - 7408#64) + 0x10#64, x0 := if selfS then 0xffffffff#64 else 25000#64, x1 := 2000#64,
        x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x3c8#64,
        x22 := (rb0.sp - 7408#64) + 0xfe0#64, x23 := (rb0.sp - 7408#64) + 0x1c40#64,
        x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22)
    (h23 := hx23) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x125c
  rw [show BitVec.truncate 32 (if selfS then 0xffffffff#64 else 25000#64) =
    if selfS then 0xffffffff#32 else 25000#32 by cases selfS <;> rfl]
  have hfold_spqr := fold_spqrParamsOwn ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x900#64) selfS h1600_40 hpadSpqr h900_ne hpqr32 h900_32
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hfold_spqr)
    (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.spqr_initial_state_ok ((rb0.sp - 7408#64) + 0x1600#64) ((rb0.sp - 7408#64) + 0x900#64)
    ((rb0.sp - 7408#64) + 0xfe0#64) .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5)
  have hcsIs := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩; sym_bind_regs rS
  exact Reaches.mono_pre (by sep_perm)
    (hk pa6 sa6 rS hpa6 hsa6 rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsIs))

set_option maxHeartbeats 400000 in
private theorem bug34_post_spqr_ok_1260_to_12e4 {Rest : SepProp} {rb0 rS : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctLen : BitVec 64) (hctx : Bug34InitCtx pl ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rS.sp = (rb0.sp - 7408#64) + 0x10#64) (hx19 : rS.x19 = sretPtr)
    (hx20 : rS.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rS.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx23 : rS.x23 = (rb0.sp - 7408#64) + 0x1c40#64) (hx28 : rS.x28 = ctLen)
    (hx29 : rS.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rS)
    (hk : ∀ r9 : MachineRegs, r9.sp = (rb0.sp - 7408#64) + 0x10#64 → r9.x19 = sretPtr →
      r9.x20 = (rb0.sp - 7408#64) + 0x348#64 → r9.x21 = (rb0.sp - 7408#64) + 0x3c8#64 →
      r9.x23 = (rb0.sp - 7408#64) + 0x1c40#64 → r9.x28 = ctLen →
      r9.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x12e4#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x2c ∗
          ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0xc40 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1260#64)
      (ctx ∗ regsOwn rS ∗ StackBelow ((rb0.sp - 7408#64) + 0x10#64) rem ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x8f4#64) 0x0c ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x900#64) 32 ∗ ptsToU64 ((rb0.sp - 7408#64) + 0xfe0#64) .full 0#64 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 0x28 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1628#64) 0x618 ∗ Rest) post := by
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by
    clear hk hctx hsp hx19 hx20 hx21 hx23 hx28 hx29 hsimd; bv_omega
  have _ := hctx.initiate; have _ := hspF_al
  have hm8f4 := uninit_seg ((rb0.sp - 7408#64) + 0x8f4#64) [0x0c, 32] (N := 0x2c)
  have hm1000 := uninit_seg ((rb0.sp - 7408#64) + 0x1000#64) [0x600, 0x28, 0x618] (N := 0xc40)
  dsimp only [UninitSegments] at hm8f4 hm1000; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm8f4 hm1000
  sep_rw [Entails.of_eq hm8f4.symm]; sep_rw [Entails.of_eq hm1000.symm]
  rw [regs_eq_of_fields rS
    ({ rS with
        sp := (rb0.sp - 7408#64) + 0x10#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64,
        x21 := (rb0.sp - 7408#64) + 0x3c8#64, x23 := (rb0.sp - 7408#64) + 0x1c40#64,
        x28 := ctLen, x29 := (rb0.sp - 7408#64) + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h23 := hx23) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x12e4; sym_bind_regs r9
  exact Reaches.mono_pre (by sep_perm) (hk r9 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

end Private

/-! ## 3. Public Step 3 & Step 4 Theorems (`0xb60..0x1098`, `0x1098..0x12e4`) -/

set_option maxHeartbeats 400000 in
/-- Happy-path Step 3 (`0xb60..0x1098`) for Bug34's mutated `initiate`. -/
theorem bug34_step3_b60_to_1098 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r7 : MachineRegs}
    {rem pa3 sa3 : Nat} {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 dh1 dh2 dh3 : List (BitVec 8))
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (henc_ok : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hsp : r7.sp = rb0.sp - 7392#64) (hx19 : r7.x19 = sretPtr)
    (hx20 : r7.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r7.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx22 : r7.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx29 : r7.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r7)
    (hok : ∀ (ctPtr ctLen : BitVec 64) pa4 sa4 (r8 : MachineRegs),
      let spB := rb0.sp - 7408#64
      let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
      let tape2 := tape1.drop 128
      Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw →
      ctBs.length = 1568 → ssBs.length = 32 →
      pa3 - 623616 ≤ pa4 → sa3 - 96 ≤ sa4 →
      r8.sp = rb0.sp - 7392#64 → r8.x19 = sretPtr → r8.x20 = spB + 0x348#64 →
      r8.x21 = spB + 0x3c8#64 → r8.x28 = ctLen → r8.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1098#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
          ptsToU64 (spB + 0x70#64) .full ctPtr ∗ ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
          InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
          ptsToUninit (spB + 0x5f0#64) 0x340 ∗
          HandshakeKeysAt (spB + 0x930#64) .full rk ck pqrKey ∗
          ptsToUninit (spB + 0x994#64) 0x12fc ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
          CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Keep) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spB := rb0.sp - 7408#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0xb60#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x70 ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
        InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x1670 ∗
        ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗
        ptsToUninit (spB + 0x1c78#64) 0x18 ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have _ := hctx.initiate
  have _ := hpl.no_veneers bug34InitiateAtom.id 0xb7c
  have hspF_al : ((rb0.sp - 7408#64) + 0x10#64).toNat % 16 = 0 := by bv_omega
  have _ := hspF_al; intro spB secPrefix
  rw [stackBelow_spF_eq rb0.sp rem]
  have h10_sp : ptsToUninit (spB + 0x10#64) 0x70 =
      (ptsToUninit (spB + 0x10#64) 4 ∗ ptsToUninit (spB + 0x14#64) 0x60 ∗
        ptsToUninit (spB + 0x74#64) 4 ∗ ptsToUninit (spB + 0x78#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0x10#64) [4, 0x60, 4, 8]
  have h5f0_sp : ptsToUninit (spB + 0x5f0#64) 0x1670 =
      (ptsToUninit (spB + 0x5f0#64) 0x340 ∗ ptsToUninit (spB + 0x930#64) 100 ∗
        ptsToUninit (spB + 0x994#64) 0x2c ∗ ptsToUninit (spB + 0x9c0#64) 1568 ∗
        ptsToUninit (spB + 0xfe0#64) 32 ∗ ptsToUninit (spB + 0x1000#64) 0x600 ∗
        ptsToUninit (spB + 0x1600#64) 4 ∗ ptsToUninit (spB + 0x1604#64) 1596 ∗
        ptsToUninit (spB + 0x1c40#64) 32) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spB + 0x5f0#64) [0x340, 100, 0x2c, 1568, 32, 0x600, 4, 1596, 32]
  sep_rw [Entails.of_eq h10_sp]; sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_apply_sub (params75c_kpk_lens m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne
  rw [regs_eq_of_fields r7
    ({ r7 with
        sp := spB + 0x10#64, x19 := sretPtr, x20 := spB + 0x348#64, x21 := spB + 0x3c8#64,
        x22 := spB + 0x408#64, x29 := spB + 0x1c90#64 })
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29)
    (hsp := by rw [hsp]; dsimp only [spB]; bv_omega)]; dsimp only [spB]
  sym_steps to 0xb7c; sym_bind_regs rMc
  have hdst_mc0 : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    dsimp only [rMc]; simp [hkpk_len]; bv_omega
  have hsrc_mc0 : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    dsimp only [rMc]; simp [hkpk_len]; omega
  have hlen_mc0 : bundle.kyberPreKeyPublicRaw.length =
      (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
    (h2 := by dsimp only [rMc]; simp [hkpk_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (memcpy_uninit_ctx_ok .full bundle.kyberPreKeyPublicRaw hpl.sym_memcpy hctx.memcpy)
  have hcsM := ‹CalleeSavedPreserved _ _›; sym_bind_regs rB80
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 ((rb0.sp - 7408#64) + 0x428#64) .full kpkClonePtr ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x430#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw)
      (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spB, ptsToU64]; sep_perm)
    (bug34_coins_all_b80_to_fa0 (rb0 := rb0) (rb := rB80) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit (spB + 0x10#64) 4 ∗ ptsToUninit (spB + 0x74#64) 4 ∗
        ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
        InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x340 ∗ ptsToUninit (spB + 0x930#64) 100 ∗
        ptsToUninit (spB + 0x994#64) 0x2c ∗ ptsTo (spB + 0x9c0#64) .full bundle.kyberPreKeyPublicRaw ∗
        ptsToUninit (spB + 0x1000#64) 0x600 ∗ ptsToUninit (spB + 0x1604#64) 1596 ∗
        ptsToUninit (spB + 0x1c40#64) 32 ∗
        ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spB + 0x1c78#64) 0x18 ∗
        SavedRegs96 (spB + 0x1c90#64) rb0 ∗ ptsTo secBuf .full secPrefix ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le (by omega) rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsM)
      fun rFac hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd => ?_)
  have h10_eq : (ptsToUninit (spB + 0x10#64) 0x60 ∗ ptsToUninit (spB + 0x70#64) 8) =
      (ptsToUninit (spB + 0x10#64) 4 ∗ ptsToUninit (spB + 0x14#64) 0x60 ∗
        ptsToUninit (spB + 0x74#64) 4) := by
    have a := uninit_seg (spB + 0x10#64) [0x60, 8] (N := 0x68)
    have b := uninit_seg (spB + 0x10#64) [4, 0x60, 4] (N := 0x68)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b
    exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq h10_eq.symm) (by dsimp only [spB]; sep_frame; exact Entails.rfl) ?_
  let KeepShared := ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
    InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
    SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
    InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
    InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
    ptsToUninit (spB + 0x5f0#64) 0x340 ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
    CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep
  refine Reaches.mono_pre (by dsimp only [spB, KeepShared]; sep_perm)
    (bug34_encaps_fa0_to_1020 (rb0 := rb0) (rFac := rFac) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (KeepEnc := ptsToUninit (spB + 0x10#64) 0x60 ∗ ptsToUninit (spB + 0x70#64) 8 ∗
        ptsToUninit (spB + 0x930#64) 100 ∗ ptsToUninit (spB + 0x994#64) 0x2c ∗
        ptsTo (spB + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spB + 0x1c70#64) .full 128#64 ∗ ptsToUninit (spB + 0x1c78#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ KeepShared)
      sretPtr bundle.kyberPreKeyPublicRaw tape1 hpl hctx hm hproto hs hsp0 hf_le hrem hkpk_len henc_ok
      hpa3 hsa3 hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd
      (fun ctPtr ctLen ctBuf ssBuf paS saS rSer hterm hct_len hss_len hct_ne hss_ne hss_bnd hpaS hsaS
          hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd => ?_)
      hmlkem)
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  exact Reaches.mono_pre (by dsimp only [spB, KeepShared]; sep_perm)
    (bug34_post_serialize_1020_to_1098 (rb0 := rb0) (rSer := rSer) (rem := rem) (paS := paS) (saS := saS)
      (Rest := BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ KeepShared)
      sretPtr ctPtr ctLen ctBuf ssBuf secBuf bundle.kyberPreKeyPublicRaw ctBs ssBs dh1 dh2 dh3
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd
      hct_ne hss_ne hss_bnd hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd
      fun rEnd hspE h19E h20E h21E h28E h29E hsimdE =>
        Reaches.mono_pre (by rw [stackBelow_spF_eq rb0.sp rem]; dsimp only [spB, KeepShared]; sep_perm)
          (hok ctPtr ctLen paS saS rEnd hterm hct_len hss_len hpaS hsaS
            (by rw [hspE]; bv_omega) h19E h20E h21E h28E h29E hsimdE))

private lemma sp_sub_7392_eq (s : BitVec 64) : s - 7392#64 = (s - 7408#64) + 0x10#64 := by bv_omega
private lemma le_of_two_mul {a d : Nat} (h : 2 * d ≤ a) : d ≤ a := by omega
private lemma le_of_sub_two_mul {a b d : Nat} (h1 : 2 * d ≤ a) (h2 : a - d ≤ b) : d ≤ b := by omega
private lemma le_sub_two_mul {a b c d : Nat} (h1 : a - d ≤ b) (h2 : b - d ≤ c) : a - 2 * d ≤ c := by omega
private lemma le_128_of_rem {a b rem : Nat} (h : 128 + a + b ≤ rem) : 128 ≤ rem := by omega
private lemma le_callStack_of_rem {a b rem : Nat} (h : 128 + a + b ≤ rem) : b ≤ rem := by omega

/-- Happy-path Step 4 (`0x1098..0x12e4`) for Bug34's mutated `initiate`. -/
theorem bug34_step4_1098_to_12e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Frame : SepProp} {rb0 r8 : MachineRegs}
    {rem pa4 sa4 : Nat} {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np2 : BitVec 64)
    (ctBs rk pqrKey tape2 sendRk pqState : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (ck sendCk : ChainKey)
    (hpl : Bug34InitPlacement pl) (hctx : Bug34InitCtx pl ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hcc : pops.createChainEval rk bundle.signedPreKeyPublic
      (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).privateKey = .ok (sendRk, sendCk))
    (hspqr : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState)
    (hpa4 : 2 * pops.callPhys ≤ pa4) (hsa4 : 2 * pops.callSlots ≤ sa4)
    (hsp : r8.sp = rb0.sp - 7392#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x3c8#64)
    (hx28 : r8.x28 = ctLen) (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (hok : ∀ pa6 sa6 (r9 : MachineRegs), let spB := rb0.sp - 7408#64
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      sendRk.length = 32 → pa4 - 2 * pops.callPhys ≤ pa6 → sa4 - 2 * pops.callSlots ≤ sa6 →
      r9.sp = rb0.sp - 7392#64 → r9.x19 = sretPtr → r9.x20 = spB + 0x348#64 → r9.x21 = spB + 0x3c8#64 →
      r9.x23 = spB + 0x1c40#64 → r9.x28 = ctLen → r9.x29 = spB + 0x1c90#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x12e4#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
          ptsToU64 (spB + 0x70#64) .full ctPtr ∗ ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
          InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
          ptsToUninit (spB + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spB + 0x8d0#64) .full ck ∗
          ptsToUninit (spB + 0x8f4#64) 0x2c ∗ ChainKeyAt (spB + 0x920#64) .full sendCk ∗
          ptsToUninit (spB + 0x944#64) 0x7c ∗ KeyPairAt (spB + 0x9c0#64) .full sendKp ∗
          ptsToUninit (spB + 0xa00#64) 0x5e0 ∗ ptsToU64 (spB + 0xfe0#64) .full 0#64 ∗
          RustVecU8Own m.Block (spB + 0xfe8#64) .full pqState ∗ ptsToUninit (spB + 0x1000#64) 0xc40 ∗
          ptsTo (spB + 0x1c40#64) .full sendRk ∗ ptsToUninit (spB + 0x1c60#64) 0x30 ∗
          SavedRegs96 (spB + 0x1c90#64) rb0 ∗ CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Frame) post) :
    let spB := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr bug34InitiateAtom.id + 0x1098#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow (rb0.sp - 7392#64) rem ∗ ptsToUninit (spB + 0x10#64) 0x60 ∗
        ptsToU64 (spB + 0x70#64) .full ctPtr ∗ ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
        InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        ptsToUninit (spB + 0x5f0#64) 0x340 ∗ HandshakeKeysAt (spB + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spB + 0x994#64) 0x12fc ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
        CoinsState pl dqTape np2 tape2 ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  intro spB
  rw [stackBelow_spF_eq rb0.sp rem]
  refine Reaches.mono_pre (by dsimp only [spB]; sep_perm)
    (bug34_rearrange_keys_1098_to_1110 (rb0 := rb0) (r8 := r8) (rem := rem) (dqTape := dqTape)
      (Rest := ptsToUninit (spB + 0x10#64) 0x60 ∗ ptsToU64 (spB + 0x70#64) .full ctPtr ∗
        ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
        InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
        SavedRegs96 (spB + 0x1c90#64) rb0 ∗ m.Heap pa4 sa4 ∗ Frame)
      sretPtr ctLen np2 rk pqrKey tape2 ck hpl hctx hsp0 hf_le (Nat.le_trans (by decide) (le_128_of_rem hrem))
      (hsp.trans (sp_sub_7392_eq rb0.sp)) hx19 hx20 hx21 hx28 hx29 hsimd
      fun rA hrk32 hpqr32 hspA h19A h20A h21A h24A h28A h29A hsimdA => ?_)
  refine reaches_apply_sub (params75c_spk408_selfS_lens m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by dsimp only [spB]; sep_frame; exact Entails.rfl) ?_
  let KeepBase := ptsToUninit (spB + 0x10#64) 0x60 ∗ ptsToU64 (spB + 0x70#64) .full ctPtr ∗
    BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
    InitiateLocals pl spB remotePtr localPtr sessPtr idPtr bundlePtr ∗
    SessionRecordRawOwn m.Block (spB + 0x128#64) .full [] none ∗
    InitiateWakerSlotsAt (pl.atomAddr bug34WakerVtAtom.id) (spB + 0x5d8#64) ∗
    ChainKeyAt (spB + 0x8d0#64) .full ck ∗ SavedRegs96 (spB + 0x1c90#64) rb0 ∗
    CoinsState pl dqTape (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) ∗ Frame
  let RestSend := ptsToU8 (spB + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
    ((PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spB + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
      InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
    ptsToUninit (spB + 0x5f0#64) 0x2c0 ∗ ptsToUninit (spB + 0x8f4#64) 0x0c ∗
    ptsTo (spB + 0x900#64) .full pqrKey ∗ KeepBase
  refine reaches_mono_pre'
    (bug34_sendkp_derive_1110_to_1158 (rb0 := rb0) (rA := rA) (rem := rem)
      (Frame := ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsTo (spB + 0x8b0#64) .full rk ∗ ptsToUninit (spB + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ RestSend)
      sretPtr ctLen tape2 hpl hctx hproto hsp0 hf_le (le_callStack_of_rem hrem) hspA h19A h20A h21A h24A h28A h29A hsimdA
      fun rM hspM h19M h20M h21M h22M h23M h24M h25M h28M h29M hsimdM =>
        bug34_sendkp_drop_chain_1158_to_1188 (rb0 := rb0) (rM := rM) (rem := rem) (pa4 := pa4) (sa4 := sa4)
          (Rest := RestSend) sretPtr ctLen rk tape2 bundle.signedPreKeyPublic hpl hctx hproto hsp0 hf_le
          (le_callStack_of_rem hrem) hrk32 (le_of_two_mul hpa4) (le_of_two_mul hsa4)
          hspM h19M h20M h21M h22M h23M h24M h25M h28M h29M hsimdM
          fun pa5 sa5 rB hpa5 hsa5 hspB h19B h20B h21B h22B _ h24B h25B h28B h29B hsimdB => ?_)
    (by dsimp only [spB, RestSend, KeepBase]; sep_perm)
  dsimp only [RestSend]; rw [hcc]
  refine Reaches.mono_pre (by dsimp only [spB]; sep_perm)
    (bug34_cc_copy_1188_to_121c (rb0 := rb0) (rB := rB) (rem := rem)
      (Rest := ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
        PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ((PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗
            ptsToU8 (spB + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
          InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
        ptsToUninit (spB + 0x8f4#64) 0x0c ∗ ptsTo (spB + 0x900#64) .full pqrKey ∗
        KeyPairAt (spB + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)) ∗
        m.Heap pa5 sa5 ∗ KeepBase)
      sretPtr ctLen sendRk sendCk selfS hpl hctx hproto hsp0 hf_le (le_128_of_rem hrem)
      hspB h19B h20B h21B h22B h24B h25B h28B h29B hsimdB
      fun padSpqr rAfterCp hsrk32 hpadSpqr hspCp hx0Cp hx1Cp h19Cp h20Cp h21Cp h22Cp h23Cp h28Cp h29Cp hsimdCp => ?_)
  refine reaches_apply_sub (sepImp_mp_swap
      (PublicKeyAt (spB + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spB + 0x459#64) .full (if selfS then 1#8 else 0#8))
      (InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by dsimp only [spB]; sep_frame; exact Entails.rfl) ?_
  let KeepMid := ptsToU64 (spB + 0x78#64) .full (spB + 0x408#64) ∗
    InitiateParams75c m spB kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
    ptsToUninit (spB + 0x5f0#64) 0x2e0 ∗ ChainKeyAt (spB + 0x920#64) .full sendCk ∗
    ptsToUninit (spB + 0x944#64) 0x7c ∗
    KeyPairAt (spB + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)) ∗
    ptsToUninit (spB + 0xa00#64) 0x5e0 ∗ ptsTo (spB + 0x1c40#64) .full sendRk ∗
    ptsToUninit (spB + 0x1c60#64) 0x30 ∗ KeepBase
  refine Reaches.mono_pre (by dsimp only [spB, KeepMid]; sep_perm)
    (bug34_spqr_init_121c_to_1260 (rb0 := rb0) (rAfterCp := rAfterCp) (rem := rem) (pa5 := pa5) (sa5 := sa5)
      (Rest := ptsToUninit (spB + 0x8f4#64) 0x0c ∗ ptsToUninit (spB + 0x1000#64) 0x600 ∗
        ptsToUninit (spB + 0x1628#64) 0x618 ∗ KeepMid)
      sretPtr ctLen pqrKey padSpqr selfS hpl hctx hproto hsp0 hf_le (le_callStack_of_rem hrem) hpqr32 hpadSpqr
      (le_of_sub_two_mul hpa4 hpa5) (le_of_sub_two_mul hsa4 hsa5)
      hspCp hx0Cp hx1Cp h19Cp h20Cp h21Cp h22Cp h23Cp h28Cp h29Cp hsimdCp
      fun pa6 sa6 rS hpa6 hsa6 hspS h19S h20S h21S _ h23S _ h28S h29S hsimdS => ?_)
  refine reaches_forget_spqrParams (p := spB + 0x1600#64) (authPtr := spB + 0x900#64) selfS hpqr32
    (by dsimp only [spB]; sep_frame; exact Entails.rfl) ?_
  rw [hspqr]; dsimp only [SpqrByteVecResultOwn]; sym_open_inv as ⟨_⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by dsimp only [spB]; sep_perm)
    (bug34_post_spqr_ok_1260_to_12e4 (rb0 := rb0) (rS := rS) (rem := rem)
      (Rest := RustVecU8Own m.Block (spB + 0xfe8#64) .full pqState ∗ m.Heap pa6 sa6 ∗ KeepMid)
      sretPtr ctLen hctx hsp0 hf_le hspS h19S h20S h21S h23S h28S h29S hsimdS
      fun r9 hsp9 h19_9 h20_9 h21_9 h23_9 h28_9 h29_9 hsimd9 =>
        Reaches.mono_pre (by rw [stackBelow_spF_eq rb0.sp rem]; dsimp only [spB, KeepMid, KeepBase]; sep_perm)
          (hok pa6 sa6 r9 hsrk32 (le_sub_two_mul hpa5 hpa6) (le_sub_two_mul hsa5 hsa6)
            (hsp9.trans (sp_sub_7392_eq rb0.sp).symm) h19_9 h20_9 h21_9 h23_9 h28_9 h29_9 hsimd9))

end BugInjection.Proofs.Computational.NatTail.Bug34Initiate2a
