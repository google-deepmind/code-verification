/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb
import LibsignalBinary.Proofs.Cli.SpqrSendDropStates
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf

/-!
# ProofLib V5 Base Environment & Shared Exit Blocks for `spqr::send::<Coins>` (`Cli.SpqrSendVDecBase`)

Defines the unified `Arm64EnvCtx` (`cliSpqrSendEnvCtx`) for `cliSpqrSendCoins_l2`, proves
`Arm64AbiLowerSoundTermNoTpidr` once (`cliSpqrSendEnvCtx_lowerSound`), exports fast `bupd`-aware
V5 call/step helpers, proves shared exit/epilogue blocks (`B100..B103`), and provides shared
spatial/reclamation helpers for all `SpqrSendVDec*` shards in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans pers_dup
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error EncodingError MlKem Epoch Chunk PolyEncoder PolyDecoder Authenticator
  ChainEpoch Chain EpochSecret States Message spqrPolyApi spqrAuthApi
  VersionNegotiationPB ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB
  ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  PolynomialEncoder PolynomialDecoder V1State PqRatchetState
  protoPolyEncoderToPb protoPolyDecoderToPb
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (mlkemPk1Spec mlkemPk2Spec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF BOkTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx coinsFillUninitSpec coinsFillSpec coins_fill_uninit_sym_ok coins_fill_sym_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
  spqrSendCoinsAtom spqrSendCoinsJtAtom
  ratchetDoReserveAtom dropSliceChainEpochAtom dropOptPbCt1SentAtom dropPbChainAtom
  dropOptPbPolyEncoderAtom dropStatesAtom
  encLenPolyEncoderAtom encLenPolyDecoderAtom encLenKeysUnsampledAtom encLenHeaderSentAtom
  encLenEkSentAtom encLenEkSentCt1ReceivedAtom encLenNoHeaderReceivedAtom encLenHeaderReceivedAtom
  encLenCt1SentAtom encLenCt1SentEkReceivedAtom encLenCt2SentAtom encLenChunkedHeaderSentAtom
  encLenChunkedCt1SampledAtom encLenChainEpochAtom encLenChainAtom encLenV1StateAtom
  ratchetEncodeVarintAtom msgEncChainParamsAtom msgEncAuthenticatorAtom msgEncPolyDecoderAtom
  msgEncPolyEncoderAtom msgEncEpochDirectionAtom msgEncEkSentCt1ReceivedAtom msgEncCt1SentAtom
  mlkemFromSeedSym mlkemEncaps1Sym
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  EpochDirectionPBOwn ChainEpochPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
  OptPolyEncoderPBOwn OptUnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  spqrDecodeStateSpec statesFromPbSpec statesIntoPbSpec
  polyEncoderNextChunkPtrSpec sendChunkSingleSpec sendChunkBraidSpec
  authUpdateCallSpec authMacHdrCallSpec polyEncoderEncodeBytesCallSpec hkdfToVecCallSpec
  chainFromPbSpec chainIntoPbSpec chainFromVnCallSpec chainAddEpochCallSpec
  chainSendKeyCallSpec messageSerializeCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator NextChunkExtraPre NextChunkExtraPost
  mlkemFromSeedCallSpec mlkemEncaps1CallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec sendChunkBraidTag64Spec
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk deallocOk_of_runtime freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  drop_slice_chain_epoch_fixed_ok drop_slice_chain_epoch_empty_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (
  drop_opt_pb_ct1_sent_fixed_ok drop_pb_chain_fixed_ok drop_opt_pb_poly_encoder_fixed_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropStates (drop_states_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec ratchet_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  prostEncodedLenSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  msg_enc_chain_params_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (
  msg_enc_authenticator_cap_atom_ok msg_enc_epoch_direction_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (
  msg_enc_poly_decoder_cap_atom_ok msg_enc_proto_poly_decoder_cap_atom_ok
  msg_enc_poly_encoder_cap_atom_ok msg_enc_proto_poly_encoder_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode (
  msg_enc_ek_sent_ct1_received_cap_atom_ok msg_enc_ct1_sent_cap_atom_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (
  ratchetRawVecSubStackNeed ratchetDoReserveSpec ratchet_do_reserve_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  polyEncoder_encodedLen_eq polyDecoder_encodedLen_eq
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (
  enc_len_poly_encoder_ok enc_len_proto_poly_encoder_ok
  enc_len_poly_decoder_ok enc_len_proto_poly_decoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_no_header_recv_ok enc_len_uc_ct2_sent_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok
  enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok enc_len_uc_ct1_sent_ek_recv_ok
  enc_len_epoch_ok enc_len_chain_ok enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok
  enc_len_v1_state_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainSendKeyPanicSpec CliSpqrSendPanicExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainCalleeStack)
open ProofLib.V4 (AllocaId SymId CallConvId Op Val V4CallSpec wpBlockTerm wpFnTerm wpOps)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg Arm64AtomCalleeDesc FrameChunksAbLayout allocaRes arm64V4Arch
  callConvToCallSig? Arm64AbiLowerSoundTermNoTpidr
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (mkV4SretSpec aapcs64GprVals abiCallOk_bupd_pre)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (
  cliSpqrSendCoins_cc cliSpqrSendCoins_ccTable cliSpqrSendCoins_hints
  cliSpqrSendCoins_l2 cliSpqrSendCoins_lowerSoundWith
)

/-! ## 1. Stack-Alloca Bounds, GPR Adapters, & `bupd`-Aware Call Builders -/

/-- Pattern-matching list lookup so `dsimp only [regsOfGpr, listAt]` reduces cleanly. -/
@[expose] def listAt (xs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  match xs, i with
  | [], _ => 0#64
  | a :: _, 0 => a
  | _ :: t, n + 1 => listAt t n

/-- Populate GPRs `x0..x6` (and optional `x8` sret) from argument list `xs`. -/
@[expose] def regsOfGpr (xs : List (BitVec 64)) (x8 : BitVec 64 := 0#64) : MachineRegs :=
  { x0 := listAt xs 0, x1 := listAt xs 1, x2 := listAt xs 2,
    x3 := listAt xs 3, x4 := listAt xs 4, x5 := listAt xs 5,
    x6 := listAt xs 6, x8 := x8 }

/-- Wrap an `AbiSpec`'s precondition in `|==>` so call sites can reclaim dead stack slots before any call. -/
@[expose] def bupdAbi (abi : AbiSpec) : AbiSpec :=
  { abi with pre := fun rb => |==> abi.pre rb }

/-- Lift a void-return GPR `AbiSpec` (with `|==>`-enabled pre) into a `V4CallSpec SepProp`. -/
@[expose] def mkV4AbiVoid (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs 0
    (fun xs => |==> abi.pre (regsOfGpr xs))
    (fun xs _ => abi.post (regsOfGpr xs) {})

/-- Lift a 1-GPR-return (`x0`) `AbiSpec` (with `|==>`-enabled pre) into a `V4CallSpec SepProp`. -/
@[expose] def mkV4Abi1 (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs 1
    (fun xs => |==> abi.pre (regsOfGpr xs))
    (fun xs rs => abi.post (regsOfGpr xs) { x0 := rs.getD 0 0#64 })

/-- Lift an `x8`-sret `AbiSpec` (with `|==>`-enabled pre) into a `V4CallSpec SepProp`. -/
@[expose] def mkV4AbiSret (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs
    (fun x8 xs => |==> abi.pre (regsOfGpr xs x8))
    (fun x8 xs => abi.post (regsOfGpr xs x8) {})

/-- Pure stack-alloca bounds for `spqr::send::<Coins>` (`16`-byte aligned, non-wrapping over `0x1f20` B). -/
@[expose] def SpqrSendAbOk (ab : AllocaId → BitVec 64) : Prop :=
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 0x1f20 ≤ 2 ^ 64

theorem ab_mod16_of_layout {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout cliSpqrSendCoins_hints.frameSize cliSpqrSendCoins_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hAlign, rfl⟩
  have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 cliSpqrSendCoins_hints.frameSize
      cliSpqrSendCoins_hints.chunks 0 = sp0 - 0x1f80#64 := by
    change sp0 + BitVec.ofInt 64 (-8064) = sp0 - 0x1f80#64
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [h0, BitVec.toNat_sub]
  change (2 ^ 64 - 8064 + sp0.toNat) % 2 ^ 64 % 16 = 0
  omega

theorem hab_off {ab : AllocaId → BitVec 64} (hab : SpqrSendAbOk ab)
    (off n : Nat) (h : off + n ≤ 0x1f20) :
    (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hb := hab.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]
    omega

theorem hab_al8 {ab : AllocaId → BitVec 64} (hab : SpqrSendAbOk ab)
    (off : Nat) (h8 : off % 8 = 0) (hle : off < 0x1f20) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hal := hab.1; have hb := hab.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]
  omega

theorem hab_ne_zero {ab : AllocaId → BitVec 64} (hab : SpqrSendAbOk ab)
    (off : Nat) (hpos : 0 < off) (hle : off < 0x1f20) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hEq
  have hToNat := congrArg BitVec.toNat hEq
  have hb := hab.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)] at hToNat
  simp at hToNat; omega

theorem allocaRes_spqrSend_eq (ab : AllocaId → BitVec 64) :
    allocaRes cliSpqrSendCoins_l2.allocas ab =
      (⌜(ab 0).toNat + 0x1f20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 0x1f20 ∗ emp) := rfl

theorem ptsToUninit_to_allocaRes {ab : AllocaId → BitVec 64} (hab : SpqrSendAbOk ab) :
    ptsToUninit (ab 0) 0x1f20 ⊢ allocaRes cliSpqrSendCoins_l2.allocas ab := by
  rw [allocaRes_spqrSend_eq]
  exact pure_sepConj_intro_left hab.2 (by rw [sepConj_emp]; exact Entails.rfl)

/-! ## 2. Unified `Arm64EnvCtx` & Lowering Soundness (`cliSpqrSendEnvCtx`) -/

/-- Exact symbol address map matching every `callees`, `dataRefs`, and `syms` entry of `cliSpqrSendCoins_hints`. -/
@[expose] def cliSpqrSendSymAddr (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  match cliSpqrSendCoins_hints.callees.find? (fun d => d.sym == sym) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match cliSpqrSendCoins_hints.dataRefs.find? (fun d => d.sym == sym) with
    | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
    | none =>
      match cliSpqrSendCoins_hints.syms.find? (fun d => d.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

theorem cliSpqrSendSymAddr_dataRefs (pl : LinkPlacement) :
    ∀ desc ∈ cliSpqrSendCoins_hints.dataRefs,
      cliSpqrSendSymAddr pl desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hd
  have hcheck : cliSpqrSendCoins_hints.dataRefs.all (fun d =>
      (cliSpqrSendCoins_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      match cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == d.sym) with
      | some r => r.target == d.target &&
          (BitVec.ofInt 64 r.addend - BitVec.ofInt 64 r.symAddend ==
            BitVec.ofInt 64 d.addend - BitVec.ofInt 64 d.symAddend)
      | none => false) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck desc hd
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
  rcases h1 with ⟨hc, hmatch⟩
  cases hr : cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == desc.sym) with
  | none => rw [hr] at hmatch; simp at hmatch
  | some r =>
    rw [hr] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨htgt, hoff⟩
    simp only [cliSpqrSendSymAddr, hc, hr, htgt]
    cases desc.target <;> simp only [LinkPlacement.resolveTarget] <;> bv_omega

theorem cliSpqrSendSymAddr_syms (pl : LinkPlacement) :
    ∀ desc ∈ cliSpqrSendCoins_hints.syms,
      cliSpqrSendSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hs
  have hcheck : cliSpqrSendCoins_hints.syms.all (fun d =>
      (cliSpqrSendCoins_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      match cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == d.sym) with
      | some r => r.target == d.target &&
          (BitVec.ofInt 64 r.addend - BitVec.ofInt 64 r.symAddend == BitVec.ofInt 64 d.addend)
      | none => cliSpqrSendCoins_hints.syms.find? (fun s => s.sym == d.sym) == some d) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck desc hs
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
  rcases h1 with ⟨hc, hmatch⟩
  cases hr : cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == desc.sym) with
  | some r =>
    rw [hr] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨htgt, hoff⟩
    simp only [cliSpqrSendSymAddr, hc, hr, htgt]
    cases desc.target <;> simp only [LinkPlacement.resolveTarget] <;> bv_omega
  | none =>
    rw [hr] at hmatch
    simp only [beq_iff_eq] at hmatch
    simp only [cliSpqrSendSymAddr, hc, hr, hmatch]

theorem cliSpqrSendSymAddr_4 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 4 = pl.atomAddr spqrSendCoinsJtAtom.id := by
  have h := cliSpqrSendSymAddr_syms pl ⟨4, .atom spqrSendCoinsJtAtom.id 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

theorem cliSpqrSendSymAddr_5 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 5 = pl.atomAddr spqrSendCoinsAtom.id := by
  have h := cliSpqrSendSymAddr_dataRefs pl ⟨5, .atom spqrSendCoinsAtom.id 0, 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

theorem cliSpqrSendSymAddr_27 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 27 = pl.symAddr Protocol.Placement.maxLogLevelFilterSym := by
  have h := cliSpqrSendSymAddr_dataRefs pl ⟨27, .sym Protocol.Placement.maxLogLevelFilterSym false, 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget, LinkPlacement.resolveTarget_sym_zero] using h

/-- Unified `Arm64EnvCtx` for `cliSpqrSendCoins_l2`, enabling ML-KEM calls (`sym 7, 8, 11, 20`)
iff `useMlKem = true`. Every callee wraps its precondition in `|==>` (`bupdAbi`). -/
@[expose] def cliSpqrSendEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) : Arm64EnvCtx where
  symAddr := cliSpqrSendSymAddr pl
  calls := fun sym cc s =>
    let ncPre pa sa := NextChunkExtraPre pl m.Heap B pa sa
    let ncPost pa sa := NextChunkExtraPost pl m.Heap B pa sa
    let sendSingle (sz : Nat) : Prop :=
      ∃ TailOwn selfPtr sretPtr enc enc' chunk pa sa,
        Relocatable sz TailOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧
        PolyEncoder.nextChunk enc = .ok (enc', chunk) ∧
        s = mkV4AbiSret 1 1 (sendChunkSingleSpec m.Block sz 64 TailOwn selfPtr sretPtr enc enc' chunk
          (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)
    let dropFix (sz stk : Nat) {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) : Prop :=
      ∃ ptr v pa sa, s = mkV4AbiVoid 12 1 (dropGlueFixedSpec m.Heap ptr sz (own ptr .full v) pa sa stk)
    let msgFix {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) (enc : α → List (BitVec 8)) (stk : Nat) : Prop :=
      ∃ msgPtr vecPtr bufPtr dq v cap bs,
        s = mkV4Abi1 3 2 (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr (own msgPtr dq v) (enc v) cap bs stk)
    let msgDyn {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) (enc : BitVec 32 → α → List (BitVec 8)) (stk : Nat) : Prop :=
      ∃ tag msgPtr vecPtr bufPtr dq v cap bs,
        s = mkV4Abi1 2 3 (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr (own msgPtr dq v) (enc tag v) cap bs stk)
    let encLen {α : Type} (own : BitVec 64 → Dfrac → α → SepProp) (len : α → Nat) (stk : Nat) : Prop :=
      ∃ selfPtr dq v, s = mkV4Abi1 4 1 (prostEncodedLenSpec selfPtr (own selfPtr dq v) (len v) stk)
    match sym, cc with
    | 0, 1 => ∃ vh sr dq bs pa sa, bs.length ≤ 300000 ∧ TopStateTight F K bs ∧
        s = mkV4AbiSret 1 1 (spqrDecodeStateSpec m.Heap m.Block vh sr dq bs pa sa
          (B.decodeStatePhys bs.length) (B.decodeStateSlots bs.length) B.decodeStateStack)
    | 1, 2 => ∃ dq bs, s = mkV4Abi1 2 3 (memcpyUninitSpec dq bs)
    | 3, 1 => ∃ pp sr pb pa sa, (∃ st0, BOkTight (F := F) st0 ∧ pb = st0.into_pb) ∧
        s = mkV4AbiSret 1 1 (statesFromPbSpec F m.Heap m.Block pp sr pb pa sa
          B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack)
    | 6, 3 =>
        (∃ dq dst np len tape, s = mkV4Abi1 3 2 (coinsFillUninitSpec pl dq dst np len tape)) ∨
        (∃ dq dst np old tape, s = mkV4Abi1 3 2 (coinsFillSpec pl dq dst np old tape))
    | 7, 1 => useMlKem = true ∧ ∃ sp sr dq seed,
        s = mkV4AbiSret 1 1 (mlkemFromSeedCallSpec K sp sr dq seed B.mlkemFromSeedStack)
    | 8, 4 => useMlKem = true ∧ s = mkV4Abi1 4 1 mlkemPk1Spec
    | 9, 5 => s = mkV4AbiVoid 5 0 rustNoAllocShimSpec
    | 10, 3 => ∃ pa sa, s = mkV4Abi1 3 2 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
    | 11, 4 => useMlKem = true ∧ s = mkV4Abi1 4 1 mlkemPk2Spec
    | 12, 6 => ∃ sp hp sr dqs dqh auth ep hdr mac pa sa, hdr.length = 64 ∧
        s = mkV4AbiSret 6 4 (authMacHdrCallSpec F m.Heap m.Block sp hp sr dqs dqh auth ep hdr mac pa sa
          B.authMacHdrPhys B.authMacHdrSlots B.authMacHdrStack)
    | 14, 7 => ∃ ptr req pa sa, s = mkV4AbiVoid 7 3 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    | 15, 1 => ∃ UcOwn sp sr enc enc' dec ch pa sa,
        Relocatable 0x50 UcOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧
        PolyEncoder.nextChunk enc = .ok (enc', ch) ∧
        s = mkV4AbiSret 1 1 (sendChunkBraidSpec m.Block 0x50 64 UcOwn sp sr enc enc' dec ch
          (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)
    | 16, 1 => sendSingle 0x68
    | 17, 1 => ∃ UcOwn sp sr enc enc' dec ch pa sa,
        Relocatable 0x80 UcOwn ∧ (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧
        PolyEncoder.nextChunk enc = .ok (enc', ch) ∧
        s = mkV4AbiSret 1 1 (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn sp sr enc enc' dec ch
          (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)
    | 18, 1 => sendSingle 0x68
    | 19, 3 => ∃ pa sa, s = mkV4Abi1 3 2 (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack))
    | 20, 8 => useMlKem = true ∧ ∃ hp rp esp ssp sr dqh dqr hdr rand,
        s = mkV4AbiSret 8 7 (mlkemEncaps1CallSpec K hp rp esp ssp sr dqh dqr hdr rand B.mlkemEncaps1Stack)
    | 23, 8 => ∃ sp ip infp sr dqs dqi dqinf salt ikm info okmLen pa sa, okmLen ≤ 64 ∧
        s = mkV4AbiSret 8 7 (hkdfToVecCallSpec F m.Heap m.Block sp ip infp sr dqs dqi dqinf salt ikm info okmLen pa sa
          B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack)
    | 24, 9 => ∃ sp kp dq auth ep k pa sa, auth.rootKey.length = 32 ∧ k.length = 32 ∧
        s = mkV4AbiVoid 9 4 (authUpdateCallSpec F m.Heap m.Block sp kp dq auth ep k pa sa
          B.authUpdatePhys B.authUpdateSlots B.authUpdateStack)
    | 25, 10 =>
        (∃ sr mp dq msg res pa sa,
          s = mkV4AbiSret 10 2 (polyEncoderEncodeBytesCallSpec m.Heap m.Block sr mp dq msg res pa sa
            (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)) ∨
        (∃ sr mp dq msg res pa sa,
          s = mkV4AbiSret 10 2 (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sr mp dq msg res pa sa
            (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack))
    | 26, 1 =>
        (∃ ep cp enc enc' ch pa sa,
          (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', ch) ∧
          s = mkV4AbiSret 1 1 (polyEncoderNextChunkPtrSpec m.Block ep cp enc enc' ch
            (ncPre pa sa) (ncPost pa sa) B.nextChunkStack)) ∨
        (∃ ep cp enc enc' ch pa sa,
          (∃ len, len ≤ 1152 ∧ EncWF len enc) ∧ PolyEncoder.nextChunk enc = .ok (enc', ch) ∧
          s = mkV4AbiSret 1 1 (polyEncoderNextChunkTag64PtrSpec m.Block ep cp enc enc' ch
            (ncPre pa sa) (ncPost pa sa) B.nextChunkStack))
    | 36, 1 => sendSingle 0x38
    | 37, 1 => sendSingle 0x80
    | 40, 1 => ∃ pp sr pb pa sa,
        s = mkV4AbiSret 1 1 (chainFromPbSpec m.Heap m.Block pp sr pb pa sa m.freeStackNeed)
    | 41, 11 => ∃ sp ep ch ch' es pa sa,
        s = mkV4AbiVoid 11 2 (chainAddEpochCallSpec F m.Heap m.Block sp ep ch ch' es pa sa
          (B.chainAddEpochPhys ch.links.length) (B.chainAddEpochSlots ch.links.length) B.chainAddEpochStack)
    | 42, 10 =>
        (∃ sp sr ch ch' ep res pa sa,
          s = mkV4AbiSret 10 2 (chainSendKeyCallSpec F m.Heap m.Block sp sr ch ch' ep res pa sa
            B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)) ∨
        (∃ sp sr ch ep pa sa,
          s = mkV4AbiSret 10 2 (chainSendKeyPanicSpec F m.Heap m.Block sp sr ch ep .ctrOverflow abortPre pa sa
            B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack))
    | 43, 1 => ∃ vp sr dq vn pa sa,
        s = mkV4AbiSret 1 1 (chainFromVnCallSpec F m.Heap m.Block vp sr dq vn pa sa
          B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack)
    | 44, 1 => ∃ sp sr ch pa sa,
        s = mkV4AbiSret 1 1 (chainIntoPbSpec m.Heap m.Block sp sr ch pa sa m.mallocStackNeed m.freeStackNeed)
    | 45, 12 => dropFix 0x3a0 (64 + m.freeStackNeed) (StatesOwn (F := F) m.Block)
    | 46, 10 => ∃ mp sr dq msg i pa sa,
        s = mkV4AbiSret 10 2 (messageSerializeCallSpec m.Heap m.Block mp sr dq msg i pa sa
          B.msgSerializePhys B.msgSerializeSlots B.msgSerializeStack)
    | 47, 1 => ∃ sp sr, ∃ st : States spqrPolyApi (spqrAuthApi F), ∃ pa sa, BOkTight (F := F) st ∧
        s = mkV4AbiSret 1 1 (statesIntoPbSpec m.Heap m.Block sp sr st pa sa
          B.statesIntoPbPhys B.statesIntoPbSlots B.statesIntoPbStack)
    | 48, 11 =>
        (∃ bp es pa sa, s = mkV4AbiVoid 11 2 (dropSliceChainEpochFixedSpec m.Heap m.Block bp es pa sa (32 + m.freeStackNeed))) ∨
        (∃ bp pa sa, s = mkV4AbiVoid 11 2 (dropSliceChainEpochEmptySpec m.Heap bp pa sa (32 + m.freeStackNeed)))
    | 49, 12 => dropFix 0x50 (48 + m.freeStackNeed) (ChainPBOwn m.Block)
    | 50, 4 => encLen (ChainPBOwn m.Block) ChainPB.encodedLen 96
    | 51, 4 => encLen (V1StatePBOwn m.Block) V1State.encodedLen 80
    | 53, 2 => ∃ sp oc bs pa sa,
        s = mkV4Abi1 2 3 (ratchetDoReserveSpec m.Heap m.Block sp oc bs pa sa (ratchetRawVecSubStackNeed m))
    | 54, 3 => ∃ val vp bp cap bs, s = mkV4Abi1 3 2 (prostEncodeVarintCapSpec val vp bp cap bs)
    | 55, 14 => ∃ tag p vp bp cap bs, s = mkV4Abi1 14 4 (prostMsgEncodeChainParamsCapSpec tag p vp bp cap bs)
    | 56, 4 => encLen (ChainEpochPBOwn m.Block) ChainEpochPB.encodedLen 16
    | 57, 2 => msgDyn (EpochDirectionPBOwn m.Block) (encodeMessage EpochDirectionPB.encodeRaw) 112
    | 58, 12 => dropFix 0x38 (64 + m.freeStackNeed) (OptPolyEncoderPBOwn m.Block)
    | 59, 12 => dropFix 0x80 (32 + m.freeStackNeed) (OptUnchunkedCt1SentPBOwn m.Block)
    | 60, 4 => encLen (UnchunkedEkSentCt1ReceivedPBOwn m.Block) V1State.Unchunked.EkSentCt1Received.encodedLen 16
    | 61, 4 => encLen (UnchunkedCt1SentPBOwn m.Block) V1State.Unchunked.Ct1Sent.encodedLen 16
    | 62, 4 => encLen (ChunkedHeaderSentPBOwn m.Block) V1State.Chunked.HeaderSent.encodedLen 48
    | 63, 4 => encLen (UnchunkedEkSentPBOwn m.Block) V1State.Unchunked.EkSent.encodedLen 16
    | 64, 3 => msgFix (ProtoAuthenticatorOwn m.Block) (encodeMessage ProtoAuthenticator.encodeRaw 2#32) 112
    | 65, 3 =>
        msgFix (PolynomialEncoderPBOwn m.Block) (encodeMessage PolynomialEncoder.encodeRaw 2#32) 176 ∨
        msgFix (ProtoPolyEncoderOwn m.Block) (fun pb => encodeMessage PolynomialEncoder.encodeRaw 2#32 (protoPolyEncoderToPb pb)) 176
    | 66, 4 => encLen (ChunkedCt1SampledPBOwn m.Block) V1State.Chunked.Ct1Sampled.encodedLen 48
    | 67, 3 => msgFix (UnchunkedCt1SentPBOwn m.Block) (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32) 176
    | 68, 4 => encLen (UnchunkedHeaderSentPBOwn m.Block) V1State.Unchunked.HeaderSent.encodedLen 16
    | 69, 4 => encLen (UnchunkedHeaderReceivedPBOwn m.Block) V1State.Unchunked.HeaderReceived.encodedLen 16
    | 70, 4 => encLen (UnchunkedCt1SentEkReceivedPBOwn m.Block) V1State.Unchunked.Ct1SentEkReceived.encodedLen 16
    | 71, 4 => encLen (UnchunkedKeysUnsampledPBOwn m.Block) V1State.Unchunked.KeysUnsampled.encodedLen 16
    | 72, 4 => encLen (UnchunkedNoHeaderReceivedPBOwn m.Block) V1State.Unchunked.NoHeaderReceived.encodedLen 16
    | 73, 4 =>
        encLen (PolynomialDecoderPBOwn m.Block) PolynomialDecoder.encodedLen 16 ∨
        encLen (ProtoPolyDecoderOwn m.Block) (fun v => PolynomialDecoder.encodedLen (protoPolyDecoderToPb v)) 16
    | 74, 4 => encLen (UnchunkedCt2SentPBOwn m.Block) V1State.Unchunked.Ct2Sent.encodedLen 16
    | 75, 4 =>
        encLen (PolynomialEncoderPBOwn m.Block) PolynomialEncoder.encodedLen 16 ∨
        encLen (ProtoPolyEncoderOwn m.Block) (fun v => PolynomialEncoder.encodedLen (protoPolyEncoderToPb v)) 16
    | 78, 3 => msgFix (UnchunkedEkSentCt1ReceivedPBOwn m.Block) (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32) 176
    | 79, 2 =>
        msgDyn (PolynomialDecoderPBOwn m.Block) (encodeMessage PolynomialDecoder.encodeRaw) 176 ∨
        msgDyn (ProtoPolyDecoderOwn m.Block) (fun t pb => encodeMessage PolynomialDecoder.encodeRaw t (protoPolyDecoderToPb pb)) 176
    | _, _ => False
  callsInd := fun _ _ _ => False

private theorem callee_target_eq (sym : SymId) (tgt : TargetRef)
    (hcheck : cliSpqrSendCoins_hints.callees.all (fun d =>
      if d.sym == sym then decide (d.target = tgt ∧ d.addend = 0) else true) = true)
    {desc : Arm64AtomCalleeDesc} (hd : desc ∈ cliSpqrSendCoins_hints.callees) (hs : desc.sym = sym) :
    desc.target = tgt ∧ desc.addend = 0 := by
  have h1 := List.all_eq_true.mp hcheck desc hd
  simp only [hs, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
  exact h1

set_option hygiene false in
local macro "fnSpec_sret_bupd" hsn:term "," hok:term : tactic =>
  `(tactic| exact FnSpecAt.ofAbiCallOk_sret (abiSpec := bupdAbi _)
    (by dsimp only [bupdAbi]; exact $hsn)
    (fun _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
    (abiCallOk_bupd_pre $hok))

set_option hygiene false in
local macro "fnSpec_gpr1_bupd" hsn:term "," hok:term : tactic =>
  `(tactic| exact FnSpecAt.ofAbiCallOk (abiSpec := bupdAbi _)
    (by dsimp only [bupdAbi]; exact $hsn)
    (fun _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
    (abiCallOk_bupd_pre $hok))

set_option hygiene false in
local macro "fnSpec_void_bupd" hsn:term "," hok:term : tactic =>
  `(tactic| exact FnSpecAt.ofAbiCallOk (abiSpec := bupdAbi _)
    (by dsimp only [bupdAbi]; exact $hsn)
    (fun _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
    (abiCallOk_bupd_pre $hok))

set_option hygiene false in
local macro "ls_sym" n:num "," nm:term : tactic =>
  `(tactic| (
    obtain ⟨htgt, hadd⟩ := callee_target_eq $n (.sym $nm false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    simp only [cliSpqrSendCoins_ccTable] at hLk; cases hLk
    simp only [callConvToCallSig?] at hSig; cases hSig))

set_option hygiene false in
local macro "ls_atom" n:num "," atm:term : tactic =>
  `(tactic| (
    obtain ⟨htgt, hadd⟩ := callee_target_eq $n (.atom ($atm).id 0) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_atom_zero]
    simp only [cliSpqrSendCoins_ccTable] at hLk; cases hLk
    simp only [callConvToCallSig?] at hSig; cases hSig))

set_option maxHeartbeats 800000 in
/-- Proves `Arm64AbiLowerSoundTermNoTpidr` for `cliSpqrSendCoins_l2` under `cliSpqrSendEnvCtx`. -/
theorem cliSpqrSendEnvCtx_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (callocStack hookStack calleeStack : Nat) (abortPre : SepProp) (useMlKem : Bool)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hml : useMlKem = true → allowMlKem)
    (hs_dec : B.decodeStateStack ≤ calleeStack) (hs_fpb : B.statesFromPbStack ≤ calleeStack)
    (hs_nc : 64 + B.nextChunkStack ≤ calleeStack)
    (hs_ku : keysUnsampledArmStack m B ≤ calleeStack)
    (hs_hr : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hs_ch : sendChainCalleeStack m B ≤ calleeStack)
    (hs_mal : m.mallocStackNeed ≤ calleeStack) (hs_176 : 176 ≤ calleeStack) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
      cliSpqrSendCoins_cc (cliSpqrSendCoins_hints.frameSize + calleeStack) .sysv
      (FrameChunksAbLayout cliSpqrSendCoins_hints.frameSize cliSpqrSendCoins_hints.chunks)
      cliSpqrSendCoins_l2 := by
  have hdealloc : DeallocOk pl ctx m m.freeStackNeed := deallocOk_of_runtime m deps.runtime hrt_ctx hm_ctx
  unfold keysUnsampledArmStack at hs_ku; simp only [Nat.max_le] at hs_ku
  rcases hs_ku with ⟨_, hs_mfs, _, hs_mh, hs_re, hs_eb, hs_nc0, hs_free⟩
  unfold headerReceivedArmStack at hs_hr; simp only [Nat.max_le] at hs_hr
  rcases hs_hr with ⟨_, hs_cal, hs_me1, _, hs_hkdf, hs_au, _, _, _⟩
  have hs_cal' : Nat.max 48 callocStack ≤ calleeStack := Nat.max_le.mpr hs_cal
  unfold sendChainCalleeStack at hs_ch; simp only [Nat.max_le] at hs_ch
  rcases hs_ch with ⟨hs_cfp, hs_cip, hs_cvn, hs_cae, hs_csk, hs_ms, hs_sip⟩
  have hrv : 96 + ratchetRawVecSubStackNeed m ≤ calleeStack := by
    unfold ratchetRawVecSubStackNeed; simp only [Nat.max_eq_max] at hs_re ⊢; omega
  have hcoins_ctx : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hcode : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded spqrSendCoinsAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded spqrSendCoinsAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers spqrSendCoinsAtom.id))
  have hpd_ok := fun mp dq (pb : ProtoPolynomialDecoder) => by
    have hok := enc_len_proto_poly_decoder_ok (onExit := onExit) m.Block mp dq pb hctx
    have hlen : PolynomialDecoder.encodedLen (protoPolyDecoderToPb pb) =
        SpqrSendEncodedLenBridge.protoPolyDecoderEncodedLen pb := by rw [polyDecoder_encodedLen_eq]; rfl
    rwa [← hlen] at hok
  have hpe_ok := fun mp dq (pb : ProtoPolynomialEncoder) => by
    have hok := enc_len_proto_poly_encoder_ok (onExit := onExit) m.Block mp dq pb hctx
    have hlen : PolynomialEncoder.encodedLen (protoPolyEncoderToPb pb) =
        SpqrSendEncodedLenBridge.protoPolyEncoderEncodedLen pb := by rw [polyEncoder_encodedLen_eq]; rfl
    rwa [← hlen] at hok
  have hjt_ctx : ctx ⊢ ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes :=
    Entails.trans (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel) : ctx ⊢ AtomSep.RODataAtomLoaded spqrSendCoinsJtAtom pl)
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := spqrSendCoinsJtAtom) (pl := pl) rfl rfl)
  have hjt_sub : ∀ (off len : Nat), off + len ≤ spqrSendCoinsJtAtom.bytes.length →
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ⊢
        ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id + BitVec.ofNat 64 off) .discarded
          ((spqrSendCoinsJtAtom.bytes.drop off).take len) := by
    intro off len hlen
    have h64 : spqrSendCoinsJtAtom.bytes.length ≤ 2 ^ 64 := by decide
    have h1 := AtomSep.ptsTo_append (addr := pl.atomAddr spqrSendCoinsJtAtom.id) (dq := .discarded)
      (bs1 := spqrSendCoinsJtAtom.bytes.take off) (bs2 := spqrSendCoinsJtAtom.bytes.drop off) (by simp; omega)
    rw [List.take_append_drop, show (spqrSendCoinsJtAtom.bytes.take off).length = off by simp; omega] at h1
    have h2 := AtomSep.ptsTo_append (addr := pl.atomAddr spqrSendCoinsJtAtom.id + BitVec.ofNat 64 off) (dq := .discarded)
      (bs1 := (spqrSendCoinsJtAtom.bytes.drop off).take len) (bs2 := (spqrSendCoinsJtAtom.bytes.drop off).drop len) (by simp; omega)
    rw [List.take_append_drop] at h2
    rw [h1, h2]
    exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)
  have hjt_ext : ∀ d ∈ cliSpqrSendCoins_hints.jumpTablesExt,
      ctx ⊢ ptsTo ((cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend)
        .discarded (List.flatMap leBytes16 d.entries) := by
    intro d hd
    have hmem : d ∈ cliSpqrSendCoins_hints.jumpTablesExt := hd
    dsimp only [cliSpqrSendCoins_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hsub := hjt_sub 44 20 (by decide)
      have heq : (spqrSendCoinsJtAtom.bytes.drop 44).take 20 =
          List.flatMap leBytes16 [0xbb#16, 0x0#16, 0x7b#16, 0x0#16, 0x3c#16, 0xc8#16, 0xe7#16, 0xa4#16, 0x125#16, 0x66#16] := by
        decide +kernel
      rw [heq] at hsub
      dsimp only [cliSpqrSendEnvCtx]; rw [cliSpqrSendSymAddr_4 pl]
      exact Entails.trans hjt_ctx hsub
    · have hsub := hjt_sub 22 22 (by decide)
      have heq : (spqrSendCoinsJtAtom.bytes.drop 22).take 22 =
          List.flatMap leBytes16 [0x0#16, 0x1ef#16, 0x156#16, 0x1b3#16, 0x120#16, 0x20b#16, 0x21b#16, 0x1ce#16, 0x246#16, 0x13b#16, 0x236#16] := by
        decide +kernel
      rw [heq] at hsub
      dsimp only [cliSpqrSendEnvCtx]; rw [cliSpqrSendSymAddr_4 pl]
      exact Entails.trans hjt_ctx hsub
  refine cliSpqrSendCoins_lowerSoundWith onExit pl ctx
    (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
    calleeStack (fun _ => calleeStack) hcode hven (fun _ _ => Nat.le_refl _) ?_
    (cliSpqrSendSymAddr_syms pl) (cliSpqrSendSymAddr_dataRefs pl) hjt_ext
  intro desc calleeCc sig spec hd hLk hSig hCall
  have hWeak : pl.isUndefWeakTarget desc.target = false := by
    have hall : cliSpqrSendCoins_hints.callees.all (fun d =>
      match d.target with | .sym _ w => !w | .atom _ _ => true) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall desc hd
    cases ht : desc.target with
    | atom id off => simp [LinkPlacement.isUndefWeakTarget]
    | sym name w =>
      simp only [ht, Bool.not_eq_true'] at h1
      subst h1; simp [LinkPlacement.isUndefWeakTarget]
  have hFlav : desc.flavor = .sysv := by
    have hall : cliSpqrSendCoins_hints.callees.all (fun d => d.flavor == .sysv) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall desc hd
    cases hf : desc.flavor
    · rfl
    · rw [hf] at h1; exact absurd h1 (by decide)
    · rw [hf] at h1; exact absurd h1 (by decide)
  rw [hFlav] at hSig
  refine ⟨hWeak, ?_⟩
  rcases desc with ⟨dsym, dtarget, daddend, dccId, dstack, dflav, dpres⟩
  dsimp only [cliSpqrSendEnvCtx] at hCall
  split at hCall
  · ls_sym 0, "_RNvCs9vWyNfiRYgx_4spqr12decode_state"
    rcases hCall with ⟨vh, sr, dq, bs, pa, sa, hlen, htight, rfl⟩
    fnSpec_sret_bupd hs_dec, (deps.decode_state_ok vh sr dq bs pa sa hlen htight)
  · ls_sym 1, "memcpy"
    rcases hCall with ⟨dq, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [memcpyUninitSpec]; omega),
      (AbiCallOk.mono_ctx (Entails.trans hcoins_ctx (by unfold CoinsCodeCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq bs hpl.sym_memcpy))
  · ls_sym 3, "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb"
    rcases hCall with ⟨pp, sr, pb, pa, sa, hst, rfl⟩
    fnSpec_sret_bupd hs_fpb, (deps.states_from_pb_ok pp sr pb pa sa hst)
  · ls_sym 6, "signal_session_coins_fill"
    rcases hCall with ⟨dq, dst, np, len, tape, rfl⟩ | ⟨dq, dst, np, old, tape, rfl⟩
    · fnSpec_gpr1_bupd (by dsimp [coinsFillUninitSpec]; omega), (coins_fill_uninit_sym_ok dq dst np len tape hpl.coins hcoins_ctx)
    · fnSpec_gpr1_bupd (by dsimp [coinsFillSpec]; omega), (coins_fill_sym_ok dq dst np old tape hpl.coins hcoins_ctx)
  · ls_sym 7, mlkemFromSeedSym
    rcases hCall with ⟨hu, sp, sr, dq, seed, rfl⟩
    fnSpec_sret_bupd hs_mfs, (deps.mlkem_from_seed_ok (hml hu) sp sr dq seed)
  · ls_sym 8, "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1"
    rcases hCall with ⟨hu, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [mlkemPk1Spec]; omega), (pdeps.arms_extra.mlkem_pk1_ok (hml hu))
  · ls_sym 9, "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
    subst hCall
    fnSpec_void_bupd (by dsimp [rustNoAllocShimSpec]; omega), (deps.runtime.rust_no_alloc_shim_ok hrt_ctx)
  · ls_sym 10, "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    rcases hCall with ⟨pa, sa, rfl⟩
    fnSpec_gpr1_bupd hs_mal, (deps.runtime.rust_alloc_ok m pa sa hrt_ctx hm_ctx)
  · ls_sym 11, "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2"
    rcases hCall with ⟨hu, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [mlkemPk2Spec]; omega), (pdeps.arms_extra.mlkem_pk2_ok (hml hu))
  · ls_sym 12, "_RNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator7mac_hdr"
    rcases hCall with ⟨sp, hp, sr, dqs, dqh, auth, ep, hdr, mac, pa, sa, hlen, rfl⟩
    fnSpec_sret_bupd hs_mh, (deps.auth_mac_hdr_ok sp hp sr dqs dqh auth ep hdr mac pa sa hlen)
  · ls_sym 14, "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
    rcases hCall with ⟨ptr, req, pa, sa, rfl⟩
    fnSpec_void_bupd (by dsimp [freeBlockNoRefundSpec]; omega), (dealloc_no_refund_ok m ptr req pa sa m.freeStackNeed hdealloc)
  · ls_sym 15, "_RNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent13send_ek_chunk"
    rcases hCall with ⟨uc, sp, sr, enc, enc', dec, ch, pa, sa, hrel, hwf, hnc, rfl⟩
    fnSpec_sret_bupd (by dsimp [sendChunkBraidSpec]; exact hs_nc),
      (deps.header_sent_send_ek_chunk_ok uc sp sr enc enc' dec ch pa sa hrel hwf hnc)
  · ls_sym 16, "_RNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received13send_ek_chunk"
    rcases hCall with ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, rfl⟩
    fnSpec_sret_bupd (by dsimp [sendChunkSingleSpec]; exact hs_nc),
      (deps.ct1_recv_send_ek_chunk_ok tl sp sr enc enc' ch pa sa hrel hwf hnc)
  · ls_sym 17, "_RNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct1Sampled14send_ct1_chunk"
    rcases hCall with ⟨uc, sp, sr, enc, enc', dec, ch, pa, sa, hrel, hwf, hnc, rfl⟩
    fnSpec_sret_bupd (by dsimp [sendChunkBraidTag64Spec]; exact hs_nc),
      (pdeps.arms_extra.ct1_sampled_send_ct1_chunk_tag64_ok uc sp sr enc enc' dec ch pa sa hrel hwf hnc)
  · ls_sym 18, "_RNvMs_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB4_11KeysSampled14send_hdr_chunk"
    rcases hCall with ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, rfl⟩
    fnSpec_sret_bupd (by dsimp [sendChunkSingleSpec]; exact hs_nc),
      (pdeps.arms_extra.keys_sampled_send_hdr_chunk_68_ok tl sp sr enc enc' ch pa sa hrel hwf hnc)
  · ls_sym 19, "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"
    rcases hCall with ⟨pa, sa, rfl⟩
    fnSpec_gpr1_bupd hs_cal',
      (deps.runtime.rust_alloc_zeroed_ok m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa callocStack hrt_ctx (pdeps.calloc_ok pa sa))
  · ls_sym 20, mlkemEncaps1Sym
    rcases hCall with ⟨hu, hp, rp, esp, ssp, sr, dqh, dqr, hdr, rand, rfl⟩
    fnSpec_sret_bupd hs_me1, (deps.mlkem_encaps1_ok (hml hu) hp rp esp ssp sr dqh dqr hdr rand)
  · ls_sym 23, "_RNvNtCs9vWyNfiRYgx_4spqr3kdf11hkdf_to_vec"
    rcases hCall with ⟨sp, ip, infp, sr, dqs, dqi, dqinf, salt, ikm, info, len, pa, sa, hlen, rfl⟩
    fnSpec_sret_bupd hs_hkdf, (deps.hkdf_to_vec_ok sp ip infp sr dqs dqi dqinf salt ikm info len pa sa hlen)
  · ls_sym 24, "_RNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator6update"
    rcases hCall with ⟨sp, kp, dq, auth, ep, k, pa, sa, hr, hk, rfl⟩
    fnSpec_void_bupd hs_au, (deps.auth_update_ok sp kp dq auth ep k pa sa hr hk)
  · ls_sym 25, "_RNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder12encode_bytes"
    rcases hCall with ⟨sr, mp, dq, msg, res, pa, sa, rfl⟩ | ⟨sr, mp, dq, msg, res, pa, sa, rfl⟩
    · fnSpec_sret_bupd hs_eb, (deps.poly_encode_bytes_ok sr mp dq msg res pa sa)
    · fnSpec_sret_bupd hs_eb, (pdeps.arms_extra.poly_encode_bytes_tag64_ok sr mp dq msg res pa sa)
  · ls_sym 26, "_RNvXsl_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoderNtB7_7Encoder10next_chunk"
    rcases hCall with ⟨ep, cp, enc, enc', ch, pa, sa, hwf, hnc, rfl⟩ | ⟨ep, cp, enc, enc', ch, pa, sa, hwf, hnc, rfl⟩
    · fnSpec_sret_bupd hs_nc0, (deps.poly_next_chunk_ok ep cp enc enc' ch pa sa hwf hnc)
    · fnSpec_sret_bupd hs_nc0, (pdeps.arms_extra.poly_next_chunk_tag64_ok ep cp enc enc' ch pa sa hwf hnc)
  · ls_sym 36, "_RNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled14send_ct2_chunk"
    rcases hCall with ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, rfl⟩
    fnSpec_sret_bupd (by dsimp [sendChunkSingleSpec]; exact hs_nc),
      (deps.ct2_sampled_send_ct2_chunk_ok tl sp sr enc enc' ch pa sa hrel hwf hnc)
  · ls_sym 37, "_RNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled14send_ct1_chunk"
    rcases hCall with ⟨tl, sp, sr, enc, enc', ch, pa, sa, hrel, hwf, hnc, rfl⟩
    fnSpec_sret_bupd (by dsimp [sendChunkSingleSpec]; exact hs_nc),
      (deps.ek_recv_ct1_sampled_send_ct1_chunk_ok tl sp sr enc enc' ch pa sa hrel hwf hnc)
  · ls_sym 40, "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7from_pb"
    rcases hCall with ⟨pp, sr, pb, pa, sa, rfl⟩
    fnSpec_sret_bupd hs_cfp, (deps.chain_from_pb_ok pp sr pb pa sa)
  · ls_sym 41, "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain9add_epoch"
    rcases hCall with ⟨sp, ep, ch, ch', es, pa, sa, rfl⟩
    fnSpec_void_bupd hs_cae, (deps.chain_add_epoch_ok sp ep ch ch' es pa sa)
  · ls_sym 42, "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8send_key"
    rcases hCall with ⟨sp, sr, ch, ch', ep, res, pa, sa, rfl⟩ | ⟨sp, sr, ch, ep, pa, sa, rfl⟩
    · fnSpec_sret_bupd hs_csk, (deps.chain_send_key_ok sp sr ch ch' ep res pa sa)
    · fnSpec_sret_bupd hs_csk, (pdeps.chain_send_key_panic sp sr ch ep pa sa)
  · ls_sym 43, "_RNvCs9vWyNfiRYgx_4spqr30chain_from_version_negotiation"
    rcases hCall with ⟨vp, sr, dq, vn, pa, sa, rfl⟩
    fnSpec_sret_bupd hs_cvn, (deps.chain_from_vn_ok vp sr dq vn pa sa)
  · ls_sym 44, "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7into_pb"
    rcases hCall with ⟨sp, sr, ch, pa, sa, rfl⟩
    fnSpec_sret_bupd hs_cip, (deps.chain_into_pb_ok sp sr ch pa sa)
  · ls_atom 45, dropStatesAtom
    rcases hCall with ⟨ptr, v, pa, sa, rfl⟩
    fnSpec_void_bupd (by dsimp [dropGlueFixedSpec]; omega), (drop_states_fixed_ok m ptr v pa sa m.freeStackNeed hpl hctx hdealloc)
  · ls_sym 46, "_RNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message9serialize"
    rcases hCall with ⟨mp, sr, dq, msg, i, pa, sa, rfl⟩
    fnSpec_sret_bupd hs_ms, (deps.message_serialize_ok mp sr dq msg i pa sa)
  · ls_sym 47, "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pb"
    rcases hCall with ⟨sp, sr, st, pa, sa, hbok, rfl⟩
    fnSpec_sret_bupd hs_sip, (deps.states_into_pb_ok sp sr st pa sa hbok)
  · ls_atom 48, dropSliceChainEpochAtom
    rcases hCall with ⟨bp, es, pa, sa, rfl⟩ | ⟨bp, pa, sa, rfl⟩
    · fnSpec_void_bupd (by dsimp [dropSliceChainEpochFixedSpec]; omega),
        (drop_slice_chain_epoch_fixed_ok m bp es pa sa m.freeStackNeed hpl hctx hdealloc)
    · fnSpec_void_bupd (by dsimp [dropSliceChainEpochEmptySpec]; omega),
        (drop_slice_chain_epoch_empty_ok m bp pa sa m.freeStackNeed hpl hctx hdealloc)
  · ls_atom 49, dropPbChainAtom
    rcases hCall with ⟨ptr, v, pa, sa, rfl⟩
    fnSpec_void_bupd (by dsimp [dropGlueFixedSpec]; omega), (drop_pb_chain_fixed_ok m ptr v pa sa m.freeStackNeed hpl hctx hdealloc)
  · ls_atom 50, encLenChainAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_chain_ok m.Block sp dq v hpl hctx)
  · ls_atom 51, encLenV1StateAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_v1_state_ok m.Block sp dq v hpl hctx)
  · ls_atom 53, ratchetDoReserveAtom
    rcases hCall with ⟨sp, oc, bs, pa, sa, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [ratchetDoReserveSpec]; exact hrv),
      (ratchet_do_reserve_ok m sp oc bs pa sa hpl hctx hrt_ctx hm_ctx deps.runtime)
  · ls_atom 54, ratchetEncodeVarintAtom
    rcases hCall with ⟨val, vp, bp, cap, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [prostEncodeVarintCapSpec]; omega),
      (ratchet_encode_varint_cap_atom_ok val vp bp cap bs hctx)
  · ls_atom 55, msgEncChainParamsAtom
    rcases hCall with ⟨tag, p, vp, bp, cap, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeChainParamsCapSpec]; omega),
      (msg_enc_chain_params_cap_atom_ok tag p vp bp cap bs hpl hctx)
  · ls_atom 56, encLenChainEpochAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_epoch_ok m.Block sp dq v hctx)
  · ls_atom 57, msgEncEpochDirectionAtom
    rcases hCall with ⟨tag, mp, vp, bp, dq, ed, cap, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeDynTagCapSpec]; omega),
      (msg_enc_epoch_direction_cap_atom_ok m.Block tag mp vp bp dq ed cap bs hpl hctx)
  · ls_atom 58, dropOptPbPolyEncoderAtom
    rcases hCall with ⟨ptr, v, pa, sa, rfl⟩
    fnSpec_void_bupd (by dsimp [dropGlueFixedSpec]; omega), (drop_opt_pb_poly_encoder_fixed_ok m ptr v pa sa m.freeStackNeed hpl hctx hdealloc)
  · ls_atom 59, dropOptPbCt1SentAtom
    rcases hCall with ⟨ptr, v, pa, sa, rfl⟩
    fnSpec_void_bupd (by dsimp [dropGlueFixedSpec]; omega), (drop_opt_pb_ct1_sent_fixed_ok m ptr v pa sa m.freeStackNeed hpl hctx hdealloc)
  · ls_atom 60, encLenEkSentCt1ReceivedAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_ek_sent_ct1_recv_ok m.Block sp dq v hctx)
  · ls_atom 61, encLenCt1SentAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_ct1_sent_ok m.Block sp dq v hctx)
  · ls_atom 62, encLenChunkedHeaderSentAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_ch_header_sent_ok m.Block sp dq v hpl hctx)
  · ls_atom 63, encLenEkSentAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_ek_sent_ok m.Block sp dq v hctx)
  · ls_atom 64, msgEncAuthenticatorAtom
    rcases hCall with ⟨mp, vp, bp, dq, a, cap, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeFixedTagCapSpec]; omega),
      (msg_enc_authenticator_cap_atom_ok m.Block mp vp bp dq a cap bs hpl hctx)
  · ls_atom 65, msgEncPolyEncoderAtom
    rcases hCall with ⟨mp, vp, bp, dq, pb, cap, bs, rfl⟩ | ⟨mp, vp, bp, dq, pb, cap, bs, rfl⟩
    · fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeFixedTagCapSpec]; omega),
        (msg_enc_poly_encoder_cap_atom_ok m.Block mp vp bp dq pb cap bs hpl hctx (enc_len_poly_encoder_ok m.Block mp dq pb hctx))
    · fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeFixedTagCapSpec]; omega),
        (msg_enc_proto_poly_encoder_cap_atom_ok m.Block mp vp bp dq pb cap bs hpl hctx (hpe_ok mp dq pb))
  · ls_atom 66, encLenChunkedCt1SampledAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_ch_ct1_sampled_ok m.Block sp dq v hpl hctx)
  · ls_atom 67, msgEncCt1SentAtom
    rcases hCall with ⟨mp, vp, bp, dq, u, cap, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeFixedTagCapSpec]; omega),
      (msg_enc_ct1_sent_cap_atom_ok m.Block mp vp bp dq u cap bs hpl hctx (enc_len_uc_ct1_sent_ok m.Block mp dq u hctx))
  · ls_atom 68, encLenHeaderSentAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_header_sent_ok m.Block sp dq v hctx)
  · ls_atom 69, encLenHeaderReceivedAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_header_recv_ok m.Block sp dq v hctx)
  · ls_atom 70, encLenCt1SentEkReceivedAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_ct1_sent_ek_recv_ok m.Block sp dq v hctx)
  · ls_atom 71, encLenKeysUnsampledAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_keys_unsampled_ok m.Block sp dq v hctx)
  · ls_atom 72, encLenNoHeaderReceivedAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_no_header_recv_ok m.Block sp dq v hctx)
  · ls_atom 73, encLenPolyDecoderAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩ | ⟨sp, dq, v, rfl⟩
    · fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_poly_decoder_ok m.Block sp dq v hctx)
    · fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (hpd_ok sp dq v)
  · ls_atom 74, encLenCt2SentAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_uc_ct2_sent_ok m.Block sp dq v hctx)
  · ls_atom 75, encLenPolyEncoderAtom
    rcases hCall with ⟨sp, dq, v, rfl⟩ | ⟨sp, dq, v, rfl⟩
    · fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (enc_len_poly_encoder_ok m.Block sp dq v hctx)
    · fnSpec_gpr1_bupd (by dsimp [SpqrSendEncodedLenBridge.prostEncodedLenSpec]; omega), (hpe_ok sp dq v)
  · ls_atom 78, msgEncEkSentCt1ReceivedAtom
    rcases hCall with ⟨mp, vp, bp, dq, u, cap, bs, rfl⟩
    fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeFixedTagCapSpec]; omega),
      (msg_enc_ek_sent_ct1_received_cap_atom_ok m.Block mp vp bp dq u cap bs hpl hctx (enc_len_uc_ek_sent_ct1_recv_ok m.Block mp dq u hctx))
  · ls_atom 79, msgEncPolyDecoderAtom
    rcases hCall with ⟨tag, mp, vp, bp, dq, pb, cap, bs, rfl⟩ | ⟨tag, mp, vp, bp, dq, pb, cap, bs, rfl⟩
    · fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeDynTagCapSpec]; omega),
        (msg_enc_poly_decoder_cap_atom_ok m.Block tag mp vp bp dq pb cap bs hpl hctx (enc_len_poly_decoder_ok m.Block mp dq pb hctx))
    · fnSpec_gpr1_bupd (by dsimp [prostMsgEncodeDynTagCapSpec]; omega),
        (msg_enc_proto_poly_decoder_cap_atom_ok m.Block tag mp vp bp dq pb cap bs hpl hctx (hpd_ok mp dq pb))
  · exact False.elim hCall

/-! ## 3. Fast V5 Call, Relocatable, & Jump-Table Stepping Helpers -/

theorem frame_pure_pre {φ : Prop} {P A Frame : SepProp}
    (hφ : φ) (h : P ⊢ A ∗ Frame) : P ⊢ (⌜φ⌝ ∗ A) ∗ Frame :=
  Entails.trans (pure_sepConj_intro_left hφ h) (Entails.of_eq (sepConj_assoc _ _ _).symm)

theorem wp_reloc_open {Q : SepProp} {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {rest : SepProp} (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      (ptsTo ptr .full bs ∗ H ∗ rest) ⊢ Q) :
    (P ptr ∗ rest) ⊢ Q := by
  refine Entails.trans (sepConj_mono (hrel ptr hbnd) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hlen, hclose⟩ => ?_
  rw [sepConj_assoc]
  exact hk bs H hlen hclose

theorem ptsTo_discarded_subslice (addr : BitVec 64) (bs : List (BitVec 8))
    (off len : Nat) (hlen : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo addr .discarded bs ⊢
      ptsTo (addr + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  have h1 := ptsTo_append (addr := addr) (dq := .discarded)
    (bs1 := bs.take off) (bs2 := bs.drop off) (by simp; omega)
  rw [List.take_append_drop, show (bs.take off).length = off by simp; omega] at h1
  have h2 := ptsTo_append (addr := addr + BitVec.ofNat 64 off) (dq := .discarded)
    (bs1 := (bs.drop off).take len) (bs2 := (bs.drop off).drop len) (by simp; omega)
  rw [List.take_append_drop] at h2
  rw [h1, h2]
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)

theorem call_sret_bupd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Pre1 Frame : SepProp}
    {abi : AbiSpec} {x8 : BitVec 64} {xs : List (BitVec 64)}
    (hSplit : Pre ⊢ Pre1 ∗ Frame)
    (hPre : Pre1 ⊢ |==> abi.pre (regsOfGpr xs x8))
    (hCall : envCtx.calls sym cc (mkV4AbiSret cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64) ++ [.int .w64 x8])
    (hCont : (abi.post (regsOfGpr xs x8) {} ∗ Frame) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx)
    (cfg := cfg) (ab := ab) (onExit := onExit) (F := Frame) (hCall := hCall) ?_ ?_
  · refine Entails.trans hSplit (sepConj_mono (Entails.trans hPre ?_) Entails.rfl)
    rw [hArgs, show xs.map (Val.int .w64) ++ [.int .w64 x8] = (xs ++ [x8]).map (Val.int .w64) by simp]
    dsimp only [mkV4AbiSret, mkV4SretSpec, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 (by simp),
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    dsimp only; rw [List.reverse_reverse]; exact Entails.rfl
  · intro rets
    rw [hArgs, show xs.map (Val.int .w64) ++ [.int .w64 x8] = (xs ++ [x8]).map (Val.int .w64) by simp]
    dsimp only [mkV4AbiSret, mkV4SretSpec, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 (by simp)]
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim0
      (Q := fun rs => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k)
      (by rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; dsimp only
          rw [List.reverse_reverse]; exact hCont)

theorem call_sret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    {abi : AbiSpec} {x8 : BitVec 64} {xs : List (BitVec 64)}
    (hPre : Pre ⊢ abi.pre (regsOfGpr xs x8) ∗ Frame)
    (hCall : envCtx.calls sym cc (mkV4AbiSret cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64) ++ [.int .w64 x8])
    (hCont : (abi.post (regsOfGpr xs x8) {} ∗ Frame) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  call_sret_bupd hPre (bupd_intro _) hCall hArgs hCont

theorem call_gpr1_bupd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Pre1 Frame : SepProp}
    {abi : AbiSpec} {xs : List (BitVec 64)}
    (hSplit : Pre ⊢ Pre1 ∗ Frame)
    (hPre : Pre1 ⊢ |==> abi.pre (regsOfGpr xs))
    (hCall : envCtx.calls sym cc (mkV4Abi1 cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hCont : ∀ r0 : BitVec 64, (abi.post (regsOfGpr xs) { x0 := r0 } ∗ Frame) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx)
    (cfg := cfg) (ab := ab) (onExit := onExit) (F := Frame) (hCall := hCall) ?_ ?_
  · refine Entails.trans hSplit (sepConj_mono (Entails.trans hPre ?_) Entails.rfl)
    rw [hArgs]; dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]; exact Entails.rfl
  · intro rets
    rw [hArgs]; dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1
      (Q := fun rs => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k)
      (fun r0 => hCont r0)

theorem call_gpr1 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    {abi : AbiSpec} {xs : List (BitVec 64)}
    (hPre : Pre ⊢ abi.pre (regsOfGpr xs) ∗ Frame)
    (hCall : envCtx.calls sym cc (mkV4Abi1 cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hCont : ∀ r0 : BitVec 64, (abi.post (regsOfGpr xs) { x0 := r0 } ∗ Frame) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  call_gpr1_bupd hPre (bupd_intro _) hCall hArgs hCont

theorem call_void_bupd {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Pre1 Frame : SepProp}
    {abi : AbiSpec} {xs : List (BitVec 64)}
    (hSplit : Pre ⊢ Pre1 ∗ Frame)
    (hPre : Pre1 ⊢ |==> abi.pre (regsOfGpr xs))
    (hCall : envCtx.calls sym cc (mkV4AbiVoid cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hCont : (abi.post (regsOfGpr xs) {} ∗ Frame) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx)
    (cfg := cfg) (ab := ab) (onExit := onExit) (F := Frame) (hCall := hCall) ?_ ?_
  · refine Entails.trans hSplit (sepConj_mono (Entails.trans hPre ?_) Entails.rfl)
    rw [hArgs]; dsimp only [mkV4AbiVoid, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]; exact Entails.rfl
  · intro rets
    rw [hArgs]; dsimp only [mkV4AbiVoid, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim0
      (Q := fun rs => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k)
      hCont

theorem call_void {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    {abi : AbiSpec} {xs : List (BitVec 64)}
    (hPre : Pre ⊢ abi.pre (regsOfGpr xs) ∗ Frame)
    (hCall : envCtx.calls sym cc (mkV4AbiVoid cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hCont : (abi.post (regsOfGpr xs) {} ∗ Frame) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  call_void_bupd hPre (bupd_intro _) hCall hArgs hCont

theorem v4_w128_rt {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 16)]
  exact ProofLib.V4.Val.encodeLE_decodeLE .w128 h

theorem v4_w64_rt {bs : List (BitVec 8)} (h : bs.length = 8) :
    Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 0 bs))) = bs := by
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 8)]
  exact ProofLib.V4.Val.encodeLE_decodeLE .w64 h

/-! ## 4. Shared Epilogue & Exit Block Lemmas (`B100..B103`) -/

/-- `B103`: empty return block (`term = ret []`). -/
theorem b103_ret_ok {onExit : ProcessOutcome → Prop} (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp) (P : SepProp)
    (hP : P ⊢ retQ []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg cliSpqrSendCoins_l2 ab retQ tailQ
      (fun out _ => onExit out) 103 [] := by
  prog_steps 3
  exact hP

/-- `B101`: drop optional `ChainPB` at `ab 0 + 0x60` (calling `B102` `dropPbChainAtom` if `some`) then return via `B103`. -/
theorem b101_drop_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret : (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ []) :
    (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
        cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) 101 [] := by
  cases optCh with
  | none =>
    dsimp only [OptChainPBOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail_len⟩ => ?_
    prog_steps 5
    split
    · refine Entails.trans ?_ (b103_ret_ok _ _ _ _ _ (retQ []) Entails.rfl)
      have h1 : ptsToU64 (ab 0 + 0x60#64) .full Protocol.DefsLayout.vecNoneNicheWord ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 8 := by
        unfold ptsToU64; simpa [leBytes64] using ptsTo_uninit_of_full (ab 0 + 0x60#64) (leBytes64 Protocol.DefsLayout.vecNoneNicheWord)
      have h2 : ptsTo (ab 0 + 0x60#64 + 8#64) .full tail ⊢ |==> ptsToUninit (ab 0 + 0x60#64 + 8#64) 72 := by
        simpa [htail_len] using ptsTo_uninit_of_full (ab 0 + 0x60#64 + 8#64) tail
      have hjoin : (ptsToU64 (ab 0 + 0x60#64) .full Protocol.DefsLayout.vecNoneNicheWord ∗
          ptsTo (ab 0 + 0x60#64 + 8#64) .full tail) ⊢ |==> ptsToUninit (ab 0 + 0x60#64) 0x50 := by
        refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
        exact AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 0x60#64) (addr2 := ab 0 + 0x60#64 + 8#64) (m := 8) (n := 72) rfl
      refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono hjoin Entails.rfl)) ?_
      exact Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (bupd_mono (Entails.trans (by sep_perm) hret)) (Entails.trans (Entails.of_eq (bupd_trans _)) hElim))
    · rename_i hbr; exfalso; simp [Protocol.DefsLayout.vecNoneNicheWord] at hbr
  | some ch =>
    dsimp only [OptChainPBOwn, ChainPBOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hch => ?_
    generalize hbuf_eq : (if cap = 0 then emp else
      SpqrSendDefs.ChainEpochPBSliceOwn m.Block bufPtr .full ch.links ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (ch.links.length * 112)) ((cap - ch.links.length) * 112) ∗
         m.Block bufPtr (cap * 112)
       else emp)) = Hbuf
    prog_steps 5
    split
    · rename_i hbr; exfalso
      have hlt : cap < 2 ^ 63 := by have := hch.2.2.1; omega
      have hne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by bv_omega
      exact hne (by simpa [beq_iff_eq] using hbr)
    · subst hbuf_eq
      prog_steps 3
      have hpack :
          (ptsToU64 (ab 0 + 0x60#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (ab 0 + 0x60#64 + 8#64) .full bufPtr ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x10#64) .full (BitVec.ofNat 64 ch.links.length) ∗
           (if cap = 0 then emp else
             SpqrSendDefs.ChainEpochPBSliceOwn m.Block bufPtr .full ch.links ∗
             (if Dfrac.full = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 (ch.links.length * 112)) ((cap - ch.links.length) * 112) ∗
                m.Block bufPtr (cap * 112)
              else emp)) ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x60#64 + 0x18#64) .full ch.nextRoot ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x30#64) .full ch.currentEpoch ∗
           ptsToU64 (ab 0 + 0x60#64 + 0x38#64) .full ch.sendEpoch ∗
           SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x60#64 + 0x40#64) .full ch.params ∗
           ptsToU32 (ab 0 + 0x60#64 + 0x4c#64) .full ch.direction) ⊢
          ChainPBOwn m.Block (ab 0 + 0x60#64) .full ch := by
        unfold ChainPBOwn
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left hch Entails.rfl
      apply call_void (xs := [ab 0 + 0x60#64])
        (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x60#64) 0x50 (ChainPBOwn m.Block (ab 0 + 0x60#64) .full ch) pa sa (48 + m.freeStackNeed))
      · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
        refine Entails.trans (by sep_perm) (frame_pure_pre rfl (sepConj_mono (sepConj_mono hpack Entails.rfl) Entails.rfl))
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x60#64, ch, pa, sa, rfl⟩
      · rfl
      · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
        prog_steps 2
        exact b103_ret_ok _ _ _ _ _ _ (Entails.trans (Entails.trans (by sep_perm) hret) hElim)

/-- `B100`: if `x23 + 1 ≠ 0` return directly (`B103`), else drop optional `ChainPB` via `B101`. -/
theorem b100_check_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (x23 : BitVec 64) (optCh : Option ChainPB) (pa sa : Nat) (R : SepProp)
    (hret_skip : x23 + 1#64 ≠ 0#64 → (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hret_drop : x23 + 1#64 = 0#64 → (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ [])
    (hElim : (|==> retQ []) ⊢ retQ []) :
    (OptChainPBOwn m.Block (ab 0 + 0x60#64) .full optCh ∗ m.Heap pa sa ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
        cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) 100 [.int .w64 x23] := by
  prog_steps 5
  split
  · rename_i hbr
    exact b103_ret_ok _ _ _ _ _ _ (Entails.trans (hret_skip (by simpa [bne_iff_ne] using hbr)) hElim)
  · rename_i hbr
    exact b101_drop_chain_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optCh pa sa R
      (hret_drop (by simpa [bne_iff_ne] using hbr)) hElim

/-! ## 5. Shared Memory, Packing, Reclamation, & Arithmetic Helpers -/

theorem ptsToUninit_split_at (p q : BitVec 64) (m n : Nat)
    (hq : p + BitVec.ofNat 64 m = q) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit q n) := by
  subst hq; exact ptsToUninit_add h

theorem ptsToUninit_split2 (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add h

theorem ptsToUninit_join2 (p q : BitVec 64) (m n : Nat)
    (hq : p + BitVec.ofNat 64 m = q) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add h).symm

theorem ptsTo_split2_dq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) dq (bs.drop n0)) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rw [List.take_append_drop] at h
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

theorem ptsTo_split2 (p : BitVec 64) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) .full (bs.drop n0)) :=
  ptsTo_split2_dq p .full bs n0 n1 hlen hbnd

theorem ptsTo_join2_dq (p q : BitVec 64) (dq : Dfrac) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p dq b0 ∗ ptsTo q dq b1) = ptsTo p dq (b0 ++ b1) := by
  subst hq
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

theorem ptsTo_join2 (p q : BitVec 64) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p .full b0 ∗ ptsTo q .full b1) = ptsTo p .full (b0 ++ b1) :=
  ptsTo_join2_dq p q .full b0 b1 n0 n1 hq h0 h1 hbnd

theorem q16_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

theorem w64_roundtrip {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

theorem ptsToU64_pair_eq_ptsTo16 (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) =
      ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) := by
  unfold ptsToU64
  exact ptsTo_join2 p q (leBytes64 v0) (leBytes64 v1) 8 8 hq (by simp [leBytes64])
    (by simp [leBytes64]) hbnd

theorem ptsTo16_eq_ptsToU64_pair (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) :=
  (ptsToU64_pair_eq_ptsTo16 p q v0 v1 hq hbnd).symm

theorem repack_3x16_q16 (p p1 p2 : BitVec 64) (bs : List (BitVec 8))
    (h1 : p + 16#64 = p1) (h2 : p + 32#64 = p2) (hlen : bs.length = 48)
    (hbd : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
     ptsTo p1 .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
     ptsTo p2 .full (leBytes128 (word128OfBytesLE ((bs.drop 16).drop 16) 0))) =
    ptsTo p .full bs := by
  rw [q16_roundtrip (by simp [hlen]), q16_roundtrip (by simp [hlen]), q16_roundtrip (by simp [hlen])]
  have j1 := ptsTo_join2 p1 p2 ((bs.drop 16).take 16) ((bs.drop 16).drop 16) 16 16
    (by rw [← h1, ← h2, BitVec.add_assoc]; rfl) (by simp [hlen]) (by simp [hlen])
    (by rw [← h1]; bv_omega)
  rw [List.take_append_drop] at j1
  have j2 := ptsTo_join2 p p1 (bs.take 16) (bs.drop 16) 16 32 h1 (by simp [hlen])
    (by simp [hlen]) hbd
  rw [List.take_append_drop] at j2; rw [j1, j2]

theorem ptsTo_join_5x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 80) (hbd : p.toNat + 80 ≤ 2 ^ 64) :
    (ptsTo p .full ((((bs.take 64).take 48).take 32).take 16) ∗
     ptsTo (p + 16#64) .full ((((bs.take 64).take 48).take 32).drop 16) ∗
     ptsTo (p + 32#64) .full (((bs.take 64).take 48).drop 32) ∗
     ptsTo (p + 48#64) .full ((bs.take 64).drop 48) ∗
     ptsTo (p + 64#64) .full (bs.drop 64)) = ptsTo p .full bs := by
  have j1 := ptsTo_join2 p (p + 16#64) ((((bs.take 64).take 48).take 32).take 16)
    ((((bs.take 64).take 48).take 32).drop 16) 16 16 rfl (by simp [hlen]) (by simp [hlen]) (by omega)
  rw [List.take_append_drop] at j1
  have j2 := ptsTo_join2 p (p + 32#64) (((bs.take 64).take 48).take 32)
    (((bs.take 64).take 48).drop 32) 32 16 rfl (by simp [hlen]) (by simp [hlen]) (by omega)
  rw [List.take_append_drop] at j2
  have j3 := ptsTo_join2 p (p + 48#64) ((bs.take 64).take 48) ((bs.take 64).drop 48)
    48 16 rfl (by simp [hlen]) (by simp [hlen]) (by omega)
  rw [List.take_append_drop] at j3
  have j4 := ptsTo_join2 p (p + 64#64) (bs.take 64) (bs.drop 64)
    64 16 rfl (by simp [hlen]) (by simp [hlen]) hbd
  rw [List.take_append_drop] at j4
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, j4]

theorem chunk_idx_ext (idx : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 idx) = idx := by bv_omega

theorem ncExtraPre_intro (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) {pa sa : Nat}
    (hp : B.nextChunkPhys ≤ pa) (hs : B.nextChunkSlots ≤ sa) :
    (SpqrOnceStorageInv pl ∗ heap pa sa) ⊢ NextChunkExtraPre pl heap B pa sa :=
  pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl

theorem optEs_none_intro (block : BitVec 64 → Nat → SepProp) (sp x27 : BitVec 64) :
    ptsToUninit (sp + 0x580#64) 16 ⊢
      SpqrSendCutPoints.OptEsSlotAt0c00 block sp Protocol.DefsLayout.vecNoneNicheWord x27 none :=
  pure_sepConj_intro_left rfl Entails.rfl

theorem spqrByteVecOwn_unfold (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full bs ∗
           (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
             block bufPtr cap))) := by
  unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own; simp only [ite_true]

theorem pack_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp) (slot bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hc : slot.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (slot + 8#64) .full bufPtr ∗
     ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     (if cap = 0 then emp
      else ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap)) ⊢ SpqrByteVecOwn block slot .full bs := by
  rw [spqrByteVecOwn_unfold]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hc Entails.rfl

theorem pack_spqrByteVecOwn_exact (block : BitVec 64 → Nat → SepProp) (slot bufPtr : BitVec 64)
    (n : Nat) (bs : List (BitVec 8)) (hlen : bs.length = n) (hnz : n ≠ 0) (h63 : n < 2 ^ 63)
    (hsb : slot.toNat + 24 ≤ 2 ^ 64) (hbnz : bufPtr ≠ 0#64) (hbb : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 slot .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (slot + 8#64) .full bufPtr ∗
     ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢ SpqrByteVecOwn block slot .full bs := by
  refine Entails.trans ?_ (pack_spqrByteVecOwn block slot bufPtr n bs ⟨hsb, by omega, h63, hbnz, hbb⟩)
  simp only [hnz, ite_false, hlen, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

theorem ptsTo_full_to_uninit_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← h]; exact ptsTo_uninit_of_full p bs

theorem ptsToU64_to_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

theorem ptsToU32_to_uninit (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; simpa [leBytes32] using ptsTo_uninit_of_full p (leBytes32 v)

theorem ptsToU8_to_uninit (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  unfold ptsToU8; simpa using ptsTo_uninit_of_full p [v]

theorem byteVec_buf_to_uninit (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full ptr bs) Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  conv => rhs; rw [show cap = bs.length + (cap - bs.length) by omega, ptsToUninit_add (by omega)]
  exact Entails.rfl

theorem uninit_pair (p : BitVec 64) (n k : Nat) (h : n + k ≤ 2 ^ 64) :
    (ptsToUninit p n ∗ ptsToUninit (p + BitVec.ofNat 64 n) k) = ptsToUninit p (n + k) :=
  (@ptsToUninit_add p n k h).symm

theorem optNiche_to_uninit (p v : BitVec 64) (tail : List (BitVec 8)) (sz : Nat)
    (hlen : tail.length = sz) (h : 8 + sz ≤ 2 ^ 64) :
    (ptsToU64 p .full v ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p (8 + sz) := by
  refine Entails.trans (sepConj_mono (ptsToU64_to_uninit p v) (ptsTo_full_to_uninit_len (p + 8#64) tail sz hlen))
    (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
  exact Entails.of_eq (uninit_pair p 8 sz h)

theorem vecHdr_to_uninit (p c ptr l : BitVec 64) :
    (ptsToU64 p .full c ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full l) ⊢
      |==> ptsToUninit p 24 := by
  refine Entails.trans (sepConj_mono (ptsToU64_to_uninit p c)
      (sepConj_mono (ptsToU64_to_uninit (p + 8#64) ptr) (ptsToU64_to_uninit (p + 16#64) l)))
    (Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))
      (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)))
  have h1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit (p + 8#64) 16 :=
    ptsToUninit_join2 (p + 8#64) (p + 16#64) 8 8 (by simp only [BitVec.add_assoc]; rfl) (by decide)
  rw [h1]
  exact Entails.of_eq (uninit_pair p 8 16 (by decide))

theorem polyDecFields_to_uninit (p : BitVec 64) (ptsN polys : BitVec 32) (ic : BitVec 8)
    (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (ptsToUninit p 24 ∗ ptsToU32 (p + 0x18#64) .full ptsN ∗ ptsToU32 (p + 0x1c#64) .full polys ∗
      ptsToU8 (p + 0x20#64) .full ic ∗ ptsTo (p + 0x21#64) .full pad) ⊢
      |==> ptsToUninit p 0x28 := by
  refine Entails.trans (sepConj_mono (bupd_intro _)
      (sepConj_mono (ptsToU32_to_uninit (p + 0x18#64) ptsN)
        (sepConj_mono (ptsToU32_to_uninit (p + 0x1c#64) polys)
          (sepConj_mono (ptsToU8_to_uninit (p + 0x20#64) ic)
            (ptsTo_full_to_uninit_len (p + 0x21#64) pad 7 hpad))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
  have h1 : (ptsToUninit (p + 0x20#64) 1 ∗ ptsToUninit (p + 0x21#64) 7) = ptsToUninit (p + 0x20#64) 8 :=
    ptsToUninit_join2 _ _ 1 7 (by simp only [BitVec.add_assoc]; rfl) (by decide)
  have h2 : (ptsToUninit (p + 0x1c#64) 4 ∗ ptsToUninit (p + 0x20#64) 8) = ptsToUninit (p + 0x1c#64) 12 :=
    ptsToUninit_join2 _ _ 4 8 (by simp only [BitVec.add_assoc]; rfl) (by decide)
  have h3 : (ptsToUninit (p + 0x18#64) 4 ∗ ptsToUninit (p + 0x1c#64) 12) = ptsToUninit (p + 0x18#64) 16 :=
    ptsToUninit_join2 _ _ 4 12 (by simp only [BitVec.add_assoc]; rfl) (by decide)
  have h4 : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 16) = ptsToUninit p 0x28 :=
    ptsToUninit_join2 _ _ 24 16 rfl (by decide)
  rw [h1, h2, h3, h4]; exact Entails.rfl

theorem optChainParams_to_uninit (p : BitVec 64)
    (opt : Option ChainParamsPB) :
    SpqrSendDefs.OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    dsimp only [SpqrSendDefs.OptChainParamsPBOwn]
    refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    refine Entails.trans (sepConj_mono (ptsToU32_to_uninit p 0#32) (ptsTo_full_to_uninit_len (p + 4#64) t 8 ht))
      (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
    exact Entails.of_eq (ptsToUninit_join2 p (p + 4#64) 4 8 rfl (by decide))
  | some cp =>
    dsimp only [SpqrSendDefs.OptChainParamsPBOwn]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (sepConj_mono (ptsToU32_to_uninit p 1#32)
        (sepConj_mono (ptsToU32_to_uninit (p + 4#64) cp.maxJump) (ptsToU32_to_uninit (p + 8#64) cp.maxOooKeys)))
      (Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))
        (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)))
    have h1 : (ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 4) = ptsToUninit (p + 4#64) 8 :=
      ptsToUninit_join2 _ _ 4 4 (by simp only [BitVec.add_assoc]; rfl) (by decide)
    rw [h1]; exact Entails.of_eq (ptsToUninit_join2 p (p + 4#64) 4 8 rfl (by decide))

theorem cap_mul24_bv (cap : Nat) (hcap : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 3 = BitVec.ofNat 64 (cap * 24) :=
  SpqrSendDropBase.bv_cap_mul24 hcap

theorem xor_msb_ge_of_lt (n : Nat) (hn : n < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64 < 0xb#64) := by
  intro hlt
  have h1 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    have hbit : n.testBit 63 = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]; rfl
    simp [hbit]
  have h2 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat < 11 := by
    simpa [BitVec.lt_def] using hlt
  have h3 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = false := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (by omega : _ < 2 ^ 63)]; rfl
  rw [h3] at h1; cases h1

end LibsignalBinary.Proofs.Cli.SpqrSendVDecBase
