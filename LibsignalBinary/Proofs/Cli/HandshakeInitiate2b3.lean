/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5.Arm64Bridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli_handshake::initiate` Stage 2b3 (`b128..b153`) (`Cli.HandshakeInitiate2b3`)

Proves the KEM encapsulation + `HandshakeKeys::derive` + `sendKp` keygen + `RootKey::create_chain`
+ `spqr::initial_state` stage (`b128..b153` → `b154` or error cleanup via `b150`) of
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Qp Dfrac SepProp SepPersistent Entails emp sepConj sepImp sepExists sepForall pure
  AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left
  sepImp_intro sepImp_mp
  ptsTo_append ptsTo_nil ptsTo_halve ptsTo_agree ptsToUninit_add extract_pers
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.IPM (ptsTo_reclaim_len)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsInitiateDecomp (cliHsInitiate_hints cliHsInitiate_l1)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error)
open LibsignalBinary.Generated.Cli (cst8_off48Atom str1_1_off3d5Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own RustBoxSliceOwn
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ChainKeyAt
  SignalProtocolErrorAnyOwn ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSym)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptPreKeyIdAt PreKeyBundleData HandshakeKeysAt PollReadyUnitResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  kemCiphertextSerializeSym spqrErrorFmtSym
  BoxSliceRegsOwn CreateChainResultOwn SpqrErrorOwn SpqrParamsOwn SpqrByteVecResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemCiphertextSerializeSpec privateKeyDerivePubBytesSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec kyber1024EncapsulateSpec kyber1024EncapsStuckSpec
  rootKeyCreateChainSpec x25519Drop32CallSpec
  spqrChainParamsSpec spqrInitialStateRes spqrInitialStateSpec allocFmtFormatInnerErrSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  SpqrErrorRest spqrErrorOwn_to_chunks spqrErrorOwn_of_chunks
)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrInitialState_not_invalidParams)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 split_ptsTo_word128 relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (speOwn_to_any spe_withString_own)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  CliHandshakeInitLoadedCtx hrm_ctx_cst8_off48_u64
  initKeyPairFromRaw32 initKemCoins initKemCoins_length initBuildSecrets initSpqrParams
  coinsFillUninitDropSpec hrm_coins_fill_uninit_drop_ok clampScalar_toList_eq
  mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
  InitiateLocals InitiateWakerSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  HsHab HsEnv hsEnvCtx hsMcs hsSymAddr hsWpBlock hsWpOps hsRegsOfGprs hsRegsOfSret hs_envs_rhs
  hs_wp_abi_0 hs_wp_abi_1 hs_wp_abi_2 hs_wp_abi_sret hsAllocSpec
  ab_add ab0_bound ab0_ne_zero ab0_mod8 u_split u_split_ab u_merge u_merge_ab
  u_reclaim1 u_reclaim4 u_reclaim8 u_reclaim16 u_reclaim_enc
  hs_materialize_post hs_reclaim_ptsTo_post hs_pack_sep hs_wpBlock_elimBupd_of_pures_load
  reclaim_alloca_from_stage1 sepForall1_elim sepForall2_elim
  split_ptsTo_word64_dq split_ptsTo_word128_dq split_ptsTo_40_5x64 pack_leBytes64_5
  hs_blk150_err_cleanup
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq clampScalarBytes_split32 OptPublicKeyUninitAt InitiateParams75c
  reclaim_optPreKeyId reclaim_optPublicKeyUninit reclaim_pubKey reclaim_keyPair reclaim_identityKeyPair
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (secBytesOfDh)

/-! ## 1. Budget Constants & Pure/Separation-Logic Helpers -/

@[expose] def stage2b3OkPhys (pops : CliProtocolModelOps) : Nat := 623616 + 2 * pops.callPhys
@[expose] def stage2b3OkSlots (pops : CliProtocolModelOps) : Nat := 96 + 2 * pops.callSlots
@[expose] def stage2b3ErrPhys (pops : CliProtocolModelOps) : Nat := 623616 + 3 * pops.callPhys
@[expose] def stage2b3ErrSlots (pops : CliProtocolModelOps) : Nat := 96 + 3 * pops.callSlots

private theorem enc128_to_u128 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 w)) = ptsToU128 p .full w := rfl

private theorem enc64_to_u64 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 w)) = ptsToU64 p .full w := rfl

private theorem enc32_to_u32 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 w)) = ptsToU32 p .full w := rfl

private theorem enc8_to_u8 (p : BitVec 64) (w : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 w)) = ptsToU8 p .full w := rfl

private theorem trunc32_zext64_32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem trunc8_zext64_32 (w : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 w) = w.truncate 8 := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem adrp_lo12_add (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by
  have h1 : (a &&& 18446744073709547520#64).toNat = (a.toNat / 4096) * 4096 := by
    have heq : a &&& 18446744073709547520#64 = (a >>> 12) <<< 12 := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
      by_cases h12 : i < 12
      · have hm : (18446744073709547520#64 : BitVec 64)[i]'hi = false := by revert i hi h12; decide
        simp [hm, h12]
      · have hm : (18446744073709547520#64 : BitVec 64)[i]'hi = true := by revert i hi h12; decide
        have hlt : ¬ (i < 12) := h12
        simp [hm, hlt, show 12 + (i - 12) = i by omega, BitVec.getLsbD_eq_getElem hi]
    rw [heq]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have ha := a.isLt; rw [Nat.mod_eq_of_lt]; omega
  have h2 : (a &&& 4095#64).toNat = a.toNat % 4096 := by
    have heq : a &&& 4095#64 = (a.truncate 12).zeroExtend 64 := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.truncate_eq_setWidth]
      by_cases h12 : i < 12
      · have hm : (4095#64 : BitVec 64)[i]'hi = true := by revert i hi h12; decide
        simp [hm, h12, BitVec.getLsbD_eq_getElem hi]
      · have hm : (4095#64 : BitVec 64)[i]'hi = false := by revert i hi h12; decide
        simp [hm, h12]
    rw [heq]; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1, h2]
  have ha := a.isLt; omega

private theorem hsSymAddr_20 (pl : LinkPlacement) :
    hsSymAddr pl 20 = pl.atomAddr cst8_off48Atom.id := by
  dsimp only [hsSymAddr, cliHsInitiate_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem hsSymAddr_22 (pl : LinkPlacement) :
    hsSymAddr pl 22 = pl.atomAddr str1_1_off3d5Atom.id := by
  dsimp only [hsSymAddr, cliHsInitiate_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem hsSymAddr_23 (pl : LinkPlacement) :
    hsSymAddr pl 23 = pl.symAddr spqrErrorFmtSym := by
  dsimp only [hsSymAddr, cliHsInitiate_hints, List.find?]
  simp only [Nat.reduceBEq, beq_self_eq_true]
  exact LinkPlacement.resolveTarget_sym_zero _ _ _

private def drawWord (tape1 : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  word32OfBytesLE (coinsDraw (tape1.drop (4 * k)) 4).1 0

private def npAfter (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : BitVec 64 :=
  np1 + BitVec.ofNat 64 (min tape1.length (4 * k))

private def coins4StepSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1 = 4#64 ∧ dstPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr 4 ∗ CoinsState pl dqTape (npAfter np1 tape1 k) (tape1.drop (4 * k))
  post := fun _ _ =>
    ptsToU32 dstPtr .full (drawWord tape1 k) ∗
    CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1)))

private theorem hrm_coins4_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx (coins4StepSpec pl dqTape dstPtr np1 tape1 k) := by
  have hraw := hrm_coins_fill_uninit_drop_ok (onExit := onExit) dqTape dstPtr
    (npAfter np1 tape1 k) 4 (tape1.drop (4 * k)) hpl hctx
  have hp : ptsTo dstPtr .full (coinsDraw (tape1.drop (4 * k)) 4).1 = ptsToU32 dstPtr .full (drawWord tape1 k) := by
    dsimp only [ptsToU32, drawWord]
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := (coinsDraw (tape1.drop (4 * k)) 4).1) (off := 0) (by simp [coinsDraw_fst_length]),
      List.drop_zero, List.take_of_length_le (by simp [coinsDraw_fst_length])]
  have hc : CoinsState pl dqTape (npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4))
      ((tape1.drop (4 * k)).drop (min (tape1.drop (4 * k)).length 4)) =
      CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1))) := by
    rw [drop_min_length_eq, List.drop_drop, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hmin : min tape1.length (4 * k) + min (tape1.drop (4 * k)).length 4 = min tape1.length (4 * (k + 1)) := by
      simp [List.length_drop]; omega
    have hnp : npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4) = npAfter np1 tape1 (k + 1) := by
      dsimp only [npAfter]; rw [← hmin]; bv_omega
    rw [hnp]
  refine AbiCallOk.conseq
    (spec := coinsFillUninitDropSpec pl dqTape dstPtr (npAfter np1 tape1 k) 4 (tape1.drop (4 * k)))
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hraw
  · dsimp only [coins4StepSpec, coinsFillUninitDropSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, hb⟩ => ?_
    have h1' : rb.x1.toNat = 4 := by rw [h1]; rfl
    rw [pure_eq_emp ⟨h0, h1', hb⟩, emp_sepConj]; exact Entails.rfl
  · dsimp only [coins4StepSpec, coinsFillUninitDropSpec]
    rw [hp, hc]; exact Entails.rfl

private theorem drawWord_trunc8 (tape1 : List (BitVec 8)) (i : Nat) :
    (drawWord tape1 i).truncate 8 = (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8 := by
  dsimp only [drawWord]
  have hd : (coinsDraw (tape1.drop (4 * i)) 4).1.length = 4 := coinsDraw_fst_length _ 4
  rcases hcs : (coinsDraw (tape1.drop (4 * i)) 4).1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    <;> try (exfalso; rw [hcs] at hd; simp at hd; done)
  have hle := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes32 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

private theorem join_ptsToU8_8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1 ∗ ptsToU8 (p + 2#64) .full b2 ∗ ptsToU8 (p + 3#64) .full b3 ∗
      ptsToU8 (p + 4#64) .full b4 ∗ ptsToU8 (p + 5#64) .full b5 ∗ ptsToU8 (p + 6#64) .full b6 ∗ ptsToU8 (p + 7#64) .full b7) =
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [ptsToU8]
  have s7 := (ptsTo_append (addr := p + 6#64) (dq := .full) (bs1 := [b6]) (bs2 := [b7]) (by simp)).symm
  have s6 := (ptsTo_append (addr := p + 5#64) (dq := .full) (bs1 := [b5]) (bs2 := [b6, b7]) (by simp)).symm
  have s5 := (ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := [b4]) (bs2 := [b5, b6, b7]) (by simp)).symm
  have s4 := (ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := [b4, b5, b6, b7]) (by simp)).symm
  have s3 := (ptsTo_append (addr := p + 2#64) (dq := .full) (bs1 := [b2]) (bs2 := [b3, b4, b5, b6, b7]) (by simp)).symm
  have s2 := (ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := [b1]) (bs2 := [b2, b3, b4, b5, b6, b7]) (by simp)).symm
  have s1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2, b3, b4, b5, b6, b7]) (by simp)).symm
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] at s7 s6 s5 s4 s3 s2 s1
  rw [s7, s6, s5, s4, s3, s2, s1]

private theorem join_kem_coins_32 (p : BitVec 64) (tape1 : List (BitVec 8)) :
    (ptsToU8 p .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (p + 1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (p + 2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (p + 3#64) .full ((drawWord tape1 3).truncate 8) ∗
      ptsToU8 (p + 4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (p + 5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (p + 6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (p + 7#64) .full ((drawWord tape1 7).truncate 8) ∗
      ptsToU8 (p + 8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (p + 9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (p + 10#64) .full ((drawWord tape1 10).truncate 8) ∗ ptsToU8 (p + 11#64) .full ((drawWord tape1 11).truncate 8) ∗
      ptsToU8 (p + 12#64) .full ((drawWord tape1 12).truncate 8) ∗ ptsToU8 (p + 13#64) .full ((drawWord tape1 13).truncate 8) ∗ ptsToU8 (p + 14#64) .full ((drawWord tape1 14).truncate 8) ∗ ptsToU8 (p + 15#64) .full ((drawWord tape1 15).truncate 8) ∗
      ptsToU8 (p + 16#64) .full ((drawWord tape1 16).truncate 8) ∗ ptsToU8 (p + 17#64) .full ((drawWord tape1 17).truncate 8) ∗ ptsToU8 (p + 18#64) .full ((drawWord tape1 18).truncate 8) ∗ ptsToU8 (p + 19#64) .full ((drawWord tape1 19).truncate 8) ∗
      ptsToU8 (p + 20#64) .full ((drawWord tape1 20).truncate 8) ∗ ptsToU8 (p + 21#64) .full ((drawWord tape1 21).truncate 8) ∗ ptsToU8 (p + 22#64) .full ((drawWord tape1 22).truncate 8) ∗ ptsToU8 (p + 23#64) .full ((drawWord tape1 23).truncate 8) ∗
      ptsToU8 (p + 24#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (p + 25#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (p + 26#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (p + 27#64) .full ((drawWord tape1 27).truncate 8) ∗
      ptsToU8 (p + 28#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (p + 29#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (p + 30#64) .full ((drawWord tape1 30).truncate 8) ∗ ptsToU8 (p + 31#64) .full ((drawWord tape1 31).truncate 8)) ⊢
    ptsTo p .full (initKemCoins tape1) := by
  let b := fun i => (drawWord tape1 i).truncate 8
  have g0 := join_ptsToU8_8 p (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  have g1 := join_ptsToU8_8 (p + 8#64) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) (b 15)
  have g2 := join_ptsToU8_8 (p + 16#64) (b 16) (b 17) (b 18) (b 19) (b 20) (b 21) (b 22) (b 23)
  have g3 := join_ptsToU8_8 (p + 24#64) (b 24) (b 25) (b 26) (b 27) (b 28) (b 29) (b 30) (b 31)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at g1 g2 g3
  let l0 := [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]; let l1 := [b 8, b 9, b 10, b 11, b 12, b 13, b 14, b 15]
  let l2 := [b 16, b 17, b 18, b 19, b 20, b 21, b 22, b 23]; let l3 := [b 24, b 25, b 26, b 27, b 28, b 29, b 30, b 31]
  have hgroup : (ptsTo p .full l0 ∗ ptsTo (p + 8#64) .full l1 ∗ ptsTo (p + 16#64) .full l2 ∗ ptsTo (p + 24#64) .full l3) =
      ptsTo p .full (initKemCoins tape1) := by
    have a3 := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := l2) (bs2 := l3) (by simp [l2, l3])).symm
    have a2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := l1) (bs2 := l2 ++ l3) (by simp [l1, l2, l3])).symm
    have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := l0) (bs2 := l1 ++ (l2 ++ l3)) (by simp [l0, l1, l2, l3])).symm
    simp only [l0, l1, l2, l3, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] at a3 a2 a1 ⊢
    rw [a3, a2, a1]; congr 1
    have hr : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
    unfold initKemCoins; rw [hr]; simp only [b, drawWord_trunc8]; rfl
  dsimp only [b, l0, l1, l2, l3] at g0 g1 g2 g3 hgroup
  rw [← hgroup, ← g0, ← g1, ← g2, ← g3]; sep_perm

private def kemCtSerializeBorrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64) (ct : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64 ∧
      mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗ ptsTo bufPtr .full ct ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗ ptsTo bufPtr .full ct ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗ m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)

private theorem kem_ct_serialize_borrowed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortP : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (selfPtr bufPtr : BitVec 64) {ct : List (BitVec 8)} (hlen : ct.length = 1568) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa) := by
  let qh : Qp := Qp.full.div2
  have hnot_full : ¬ (Dfrac.own qh = Dfrac.full) := fun h => by
    have hv := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
    dsimp only [qh, Dfrac.full, Qp.div2, Qp.full] at hv; grind
  let Rhalf : SepProp := ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗ ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct
  refine AbiCallOk.conseq (spec := (kemCiphertextSerializeSpec m selfPtr (.own qh) ct pa sa).frame Rhalf)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) (AbiCallOk.frame Rhalf (hproto.kem_ct_serialize_ok selfPtr (.own qh) ct pa sa))
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, kemCiphertextSerializeSpec, Rhalf, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hs16, hne, hbnd, hpa, hsa⟩ => ?_
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 bufPtr), ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve bufPtr Qp.full ct]
    have hbox : (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗ ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct) ⊢
        RustBoxSliceOwn m.Block selfPtr (.own qh) ct := by
      dsimp only [RustBoxSliceOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hs16, by omega, hne, by omega⟩, emp_sepConj]
      simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]; sep_perm
    rw [pure_eq_emp ⟨hx0, hlen, hpa, hsa⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hbox)); sep_perm
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, kemCiphertextSerializeSpec, RustBoxSliceOwn, Rhalf, ptsToU64]
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_agree rfl))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hle_eq => ?_
    have hb_eq : b' = bufPtr := by simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle_eq
    subst hb_eq
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 b'), ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve b' Qp.full ct]; sep_perm

private theorem split32_8_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hl, split_ptsTo_word128 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 16).drop 8).length = 0), ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split32_16_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 16).length = 0), ptsTo_nil, sepConj_emp]

private theorem split24_3x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word64 p (n := 16) hl, split_ptsTo_word64 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 8).drop 8).length = 0), ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split16_2x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 16) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0)) := by
  rw [split_ptsTo_word64 p (n := 8) hl, split_ptsTo_word64 (p + 8#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 8).drop 8).length = 0), ptsTo_nil, sepConj_emp]

private theorem pack_leBytes64_3 {bs : List (BitVec 8)} (hl : bs.length = 24) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++
      leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs := by
  have e0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have e1 : leBytes64 (word64OfBytesLE (bs.drop 8) 0) = (bs.drop 8).take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [hl])
  have e2 : leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl]), List.drop_zero, List.take_of_length_le (by simp [hl])]
  rw [e0, e1, e2, List.append_assoc,
    show (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 8),
    List.take_append_drop]

private theorem pack_leBytes64_2 {bs : List (BitVec 8)} (hl : bs.length = 16) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE (bs.drop 8) 0) = bs := by
  have e0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have e1 : leBytes64 (word64OfBytesLE (bs.drop 8) 0) = bs.drop 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [hl]), List.drop_zero, List.take_of_length_le (by simp [hl])]
  rw [e0, e1, List.take_append_drop]

private theorem pack64_lo32 (a b : BitVec 32) : (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)).truncate 32 = a := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem pack64_hi32 (a b : BitVec 32) : ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = b := by
  ext i hi; simp [BitVec.truncate_eq_setWidth, show 32 + i < 64 by omega]; simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]

private theorem leBytes64_pack32 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have hb : ∀ (k : Nat), k < 4 → ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (8 * k)).truncate 8 = (a >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    simp [BitVec.truncate_eq_setWidth, show 8 * k + i < 64 by omega, show 8 * k + i < 32 by omega]
  have hc : ∀ (k : Nat), k < 4 → ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (32 + 8 * k)).truncate 8 = (b >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    have ha0 : a.getLsbD (32 + 8 * k + i) = false := by
      have hlt : a.toNat < 2 ^ (32 + 8 * k + i) := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    simp [BitVec.truncate_eq_setWidth, show 32 + 8 * k + i < 64 by omega, show ¬(32 + 8 * k + i < 32) by omega,
      ha0, show 32 + 8 * k + i - 32 = 8 * k + i by omega]
  unfold leBytes64 leBytes32
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide); have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  have h4 := hc 0 (by decide); have h5 := hc 1 (by decide); have h6 := hc 2 (by decide); have h7 := hc 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.ushiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 (congrArg₂ List.cons h3
    (congrArg₂ List.cons h4 (congrArg₂ List.cons h5 (congrArg₂ List.cons h6 (congrArg₂ List.cons h7 rfl)))))))

private theorem split_createChain_ok (sret dstRk dstCk : BitVec 64) {sendRk : List (BitVec 8)} (sendCk : ChainKey)
    (hrk32 : sendRk.length = 32) (hdstCk : dstCk.toNat + 36 ≤ 2 ^ 64) :
    ∃ (w0 w28 ck0 : BitVec 32) (x20 : BitVec 64) (q4 ck4 qTail : BitVec 128),
      ((ptsTo (sret + 4#64) .full sendRk ∗ ChainKeyAt (sret + 0x24#64) .full sendCk) ⊢
        ptsToU32 (sret + 4#64) .full w0 ∗ ptsToU128 (sret + 8#64) .full q4 ∗ ptsToU64 (sret + 0x18#64) .full x20 ∗
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
        ptsToU128 (sret + 0x28#64) .full ck4 ∗ ptsToU128 (sret + 0x38#64) .full qTail) ∧
      ((ptsToU32 dstRk .full w0 ∗ ptsToU128 (dstRk + 4#64) .full q4 ∗
          ptsToU64 (dstRk + 0x14#64) .full x20 ∗ ptsToU32 (dstRk + 0x1c#64) .full w28) ⊢
        ptsTo dstRk .full sendRk) ∧
      ((ptsToU32 dstCk .full ck0 ∗ ptsToU128 (dstCk + 4#64) .full ck4 ∗
          ptsToU128 (dstCk + 0x14#64) .full qTail) ⊢ ChainKeyAt dstCk .full sendCk) := by
  let ckBs := keyToBytes32 sendCk.key; have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  let w0 := word32OfBytesLE sendRk 0; let q4 := word128OfBytesLE (sendRk.drop 4) 0
  let x20 := word64OfBytesLE (sendRk.drop 20) 0; let w28 := word32OfBytesLE (sendRk.drop 28) 0
  let ck0 := word32OfBytesLE ckBs 0; let ck4 := word128OfBytesLE (ckBs.drop 4) 0
  let qTail := word128OfBytesLE (ckBs.drop 20 ++ leBytes32 sendCk.index) 0
  have ew0 : leBytes32 w0 = sendRk.take 4 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk) (off := 0) (by omega)
  have eq4 : leBytes128 q4 = (sendRk.drop 4).take 16 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sendRk.drop 4) (off := 0) (by simp [hrk32])
  have ex20 : leBytes64 x20 = (sendRk.drop 20).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sendRk.drop 20) (off := 0) (by simp [hrk32])
  have ew28 : leBytes32 w28 = sendRk.drop 28 := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk.drop 28) (off := 0) (by simp [hrk32]), List.drop_zero, List.take_of_length_le (by simp [hrk32])]
  have hrk_eq : leBytes32 w0 ++ (leBytes128 q4 ++ (leBytes64 x20 ++ leBytes32 w28)) = sendRk := by
    rw [ew0, eq4, ex20, ew28, show (sendRk.drop 20).take 8 ++ sendRk.drop 28 = sendRk.drop 20 by simpa [List.drop_drop] using List.take_append_drop 8 (sendRk.drop 20),
      show (sendRk.drop 4).take 16 ++ sendRk.drop 20 = sendRk.drop 4 by simpa [List.drop_drop] using List.take_append_drop 16 (sendRk.drop 4), List.take_append_drop]
  have eck0 : leBytes32 ck0 = ckBs.take 4 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := ckBs) (off := 0) (by omega)
  have eck4 : leBytes128 ck4 = (ckBs.drop 4).take 16 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 4) (off := 0) (by simp [hck32])
  have eqTail : leBytes128 qTail = ckBs.drop 20 ++ leBytes32 sendCk.index := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 20 ++ leBytes32 sendCk.index) (off := 0) (by simp [hck32]), List.drop_zero, List.take_of_length_le (by simp [hck32])]
  have hck_eq : leBytes32 ck0 ++ (leBytes128 ck4 ++ ckBs.drop 20) = ckBs := by
    rw [eck0, eck4, show (ckBs.drop 4).take 16 ++ ckBs.drop 20 = ckBs.drop 4 by simpa [List.drop_drop] using List.take_append_drop 16 (ckBs.drop 4), List.take_append_drop]
  have hrk_pts : ∀ p : BitVec 64, ptsTo p .full sendRk =
      (ptsToU32 p .full w0 ∗ ptsToU128 (p + 4#64) .full q4 ∗ ptsToU64 (p + 0x14#64) .full x20 ∗ ptsToU32 (p + 0x1c#64) .full w28) := fun p => by
    dsimp only [ptsToU32, ptsToU64, ptsToU128]
    conv_lhs => rw [← hrk_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 w0) (by simp), show BitVec.ofNat 64 (leBytes32 w0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 q4) (by simp), show BitVec.ofNat 64 (leBytes128 q4).length = 16#64 from rfl,
      ptsTo_append (addr := (p + 4#64) + 16#64) (bs1 := leBytes64 x20) (by simp), show BitVec.ofNat 64 (leBytes64 x20).length = 8#64 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_pts : ∀ p : BitVec 64, (ptsTo p .full ckBs ∗ ptsToU32 (p + 0x20#64) .full sendCk.index) =
      (ptsToU32 p .full ck0 ∗ ptsToU128 (p + 4#64) .full ck4 ∗ ptsToU128 (p + 0x14#64) .full qTail) := fun p => by
    dsimp only [ptsToU32, ptsToU128]; conv_lhs => rw [← hck_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 ck0) (by simp [hck32]), show BitVec.ofNat 64 (leBytes32 ck0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 ck4) (by simp [hck32]), show BitVec.ofNat 64 (leBytes128 ck4).length = 16#64 from rfl,
      eqTail, ptsTo_append (addr := p + 0x14#64) (bs1 := ckBs.drop 20) (bs2 := leBytes32 sendCk.index) (by simp [hck32]),
      show BitVec.ofNat 64 (ckBs.drop 20).length = 12#64 by simp [hck32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine ⟨w0, w28, ck0, x20, q4, ck4, qTail, ?_, by rw [hrk_pts dstRk]; sep_perm, by dsimp only [ChainKeyAt]; rw [pure_eq_emp hdstCk, emp_sepConj, hck_pts dstCk]; sep_perm⟩
  dsimp only [ChainKeyAt]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ (ptsTo (sret + 4#64) .full sendRk ∗ (ptsTo (sret + 0x24#64) .full ckBs ∗ ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [hrk_pts (sret + 4#64), hck_pts (sret + 0x24#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hstrad : (ptsToU32 (sret + 0x20#64) .full w28 ∗ ptsToU32 (sret + 0x24#64) .full ck0) =
      ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) := by
    dsimp only [ptsToU32, ptsToU64]
    rw [leBytes64_pack32, ptsTo_append (addr := sret + 0x20#64) (bs1 := leBytes32 w28) (bs2 := leBytes32 ck0) (by simp),
      show BitVec.ofNat 64 (leBytes32 w28).length = 4#64 from rfl, show (sret + 0x20#64) + 4#64 = sret + 0x24#64 by bv_omega]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU32 (sret + 0x20#64) .full w28 ∗ ptsToU32 (sret + 0x24#64) .full ck0) ∗ _) ?_
  rw [hstrad]; sep_perm

private theorem fold_spqrParamsOwn (p authPtr : BitVec 64) {pqrKey pad4 : List (BitVec 8)} (selfS : Bool)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hauth_ne : authPtr ≠ 0#64)
    (hpqr32 : pqrKey.length = 32) (hauth_bnd : authPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 p .full authPtr ∗ ptsToU64 (p + 8#64) .full 32#64 ∗
      ptsToU32 (p + 0x10#64) .full (if selfS then 0xffffffff#32 else 25000#32) ∗
      ptsToU32 (p + 0x14#64) .full 2000#32 ∗ ptsToU64 (p + 0x18#64) .full 0x0000000100000000#64 ∗
      ptsToU32 (p + 0x20#64) .full 1#32 ∗ ptsTo (p + 0x24#64) .full pad4 ∗ ptsTo authPtr .full pqrKey) ⊢
      SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) := by
  have hd0 : ptsToU64 (p + 0x18#64) .full 0x0000000100000000#64 = (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 1#32) := by
    dsimp only [ptsToU64, ptsToU32]
    have ha := ptsTo_append (addr := p + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 1#32) (by decide)
    rw [show leBytes32 0#32 ++ leBytes32 1#32 = leBytes64 0x0000000100000000#64 from rfl,
      show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, show (p + 0x18#64) + 4#64 = p + 0x1c#64 by bv_omega] at ha; exact ha
  rw [hd0]; unfold SpqrParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad4); dsimp only [initSpqrParams]
  rw [pure_eq_emp ⟨hp, hpad, hauth_ne, by omega, by omega⟩, emp_sepConj, show BitVec.ofNat 64 pqrKey.length = 32#64 by simp [hpqr32]]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Direction.toI32, CryptoVerification.LibsignalSpqrV1.Version.toI32]; sep_perm

private theorem reclaim_chainKey (p : BitVec 64) (ck : ChainKey) :
    ChainKeyAt p .full ck ⊢ |==> ptsToUninit p 36 := by
  ipm enter as [h]; dsimp only [ChainKeyAt] at *
  ipm have [pure _, hk, hi] from hyp h
  ipm update uk consuming [hk] by ptsTo_reclaim_len (bs := keyToBytes32 ck.key) 32 (by simp [keyToBytes32])
  ipm update ui consuming [hi] by u_reclaim4 (p + 32#64) ck.index
  ipm have u36 consuming [uk, ui] by u_merge (p := p) (q := p + 32#64) (m := 32) (n := 4) (k := 36) rfl rfl
  ipm update intro; ipm frame

private theorem reclaim_spqrParams (p authPtr : BitVec 64) {pqrKey : List (BitVec 8)}
    (selfS : Bool) (hpqr32 : pqrKey.length = 32) :
    SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) ⊢
      |==> (ptsToUninit p 40 ∗ ptsToUninit authPtr 32) := by
  dsimp only [SpqrParamsOwn, initSpqrParams]
  refine sepExists_elim fun pad => ?_
  ipm enter as [[pure hP, h0, h1, h2, h3, h4, h5, h6, h7, ha]]
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim4 _ _
  ipm update u3 consuming [h3] by u_reclaim4 _ _
  ipm update u4 consuming [h4] by u_reclaim4 _ _
  ipm update u5 consuming [h5] by u_reclaim4 _ _
  ipm update u6 consuming [h6] by u_reclaim4 _ _
  ipm update u7 consuming [h7] by ptsTo_reclaim_len 4 hP.2.1
  ipm update ua consuming [ha] by ptsTo_reclaim_len 32 hpqr32
  ipm have m01 consuming [u0, u1] by u_merge (m := 8) (n := 8) (k := 16) rfl rfl
  ipm have m02 consuming [m01, u2] by u_merge (m := 16) (n := 4) (k := 20) rfl rfl
  ipm have m03 consuming [m02, u3] by u_merge (m := 20) (n := 4) (k := 24) rfl rfl
  ipm have m04 consuming [m03, u4] by u_merge (m := 24) (n := 4) (k := 28) rfl rfl
  ipm have m05 consuming [m04, u5] by u_merge (m := 28) (n := 4) (k := 32) rfl rfl
  ipm have m06 consuming [m05, u6] by u_merge (m := 32) (n := 4) (k := 36) rfl rfl
  ipm have m07 consuming [m06, u7] by u_merge (m := 36) (n := 4) (k := 40) rfl rfl
  ipm update intro; ipm frame

private theorem reclaim_spqrErrorOwn (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢ |==> ptsToUninit ptr 24 := by
  dsimp only [SpqrErrorOwn]
  refine sepExists_elim fun errBs => ?_
  ipm enter as [[pure hP, hpts, hrest]]
  ipm ctx clear [hrest]
  ipm update u24 consuming [hpts] by ptsTo_reclaim_len 24 hP.2.1
  ipm update intro; ipm frame

private theorem split32_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid : List (BitVec 8)) (b31 : BitVec 8)
    (hmid : mid.length = 30) :
    ptsTo p .full ([b0] ++ mid ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid ∗ ptsToU8 (p + 31#64) .full b31) := by
  dsimp only [ptsToU8]
  rw [List.append_assoc,
    ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid ++ [b31]) (by simp [hmid]),
    show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl,
    ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid) (bs2 := [b31]) (by simp [hmid]),
    show BitVec.ofNat 64 mid.length = 30#64 by simp [hmid],
    show (p + 1#64) + 30#64 = p + 31#64 by bv_omega]

private theorem clamp_lo_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) &&& 248#32)) =
      (b &&& 0xf8#8) := by
  revert b; decide

private theorem clamp_hi_eq (b31 : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (bvInsertBits 0 6 (64#32) (BitVec.truncate 32 (BitVec.zeroExtend 64 b31)))) =
      (b31 &&& 0x7f#8) ||| 0x40#8 := by
  revert b31; decide

private theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)} (h32 : raw.length = 32)
    (hp64 : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗
     ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
      KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hc := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, initKeyPairFromRaw32]
  rw [pure_eq_emp hp64, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, hc]; exact Entails.rfl

private theorem params75c_kpk_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (spF + 1064#64) .full kpkClonePtr ∗ ptsToU64 (spF + 1072#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) ∗
      ((ptsToU64 (spF + 1064#64) .full kpkClonePtr ∗ ptsToU64 (spF + 1072#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c]
  ipm enter as [[pure hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, hkptr, hklen, h11, h12, h13, hkbs, hkblk]]
  ipm goal split left []; · ipm goal pure; exact hk
  ipm goal split left [hkptr, hklen, hkbs]; · ipm frame
  ipm intro [a, b, c]
  ipm goal split left []; · ipm goal pure; exact hk
  ipm frame

private theorem params75c_spk408_selfS_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PublicKeyAt (spF + 1032#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 1113#64) .full (if selfS then 1#8 else 0#8)) ∗
      ((PublicKeyAt (spF + 1032#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 1113#64) .full (if selfS then 1#8 else 0#8)) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c]
  ipm enter as [[pure hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, hkptr, hklen, h11, h12, h13, hkbs, hkblk]]
  ipm goal split left [h8, h12]; · ipm frame
  ipm intro [a, b]
  ipm goal split left []; · ipm goal pure; exact hk
  ipm frame

private theorem params75c_err_open {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      |==> (⌜kpkClonePtr ≠ 0#64⌝ ∗
        ptsToUninit (spF + 664#64) 400 ∗
        ptsToU64 (spF + 1064#64) .full kpkClonePtr ∗
        ptsToU64 (spF + 1072#64) .full 1568#64 ∗
        ptsToUninit (spF + 1080#64) 385 ∗
        ptsToUninit (spF + 1465#64) 1 ∗
        ptsToUninit (spF + 1466#64) 30 ∗
        ptsToUninit kpkClonePtr 1568 ∗ m.Block kpkClonePtr 1568) := by
  ipm enter as [hp]
  dsimp only [InitiateParams75c] at *
  ipm have [pure hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, hkptr, hklen, h11, h12, h13, hkbs, hkblk] from hyp hp
  ipm update u0 consuming [h0] by reclaim_keyPair _ _
  ipm update u2 consuming [h2] by reclaim_optPreKeyId _ _
  ipm update u4 consuming [h4] by reclaim_identityKeyPair _ _ _
  ipm update u5 consuming [h5] by reclaim_keyPair _ _
  ipm update u6 consuming [h6] by reclaim_pubKey _ _
  ipm update u7 consuming [h7] by reclaim_pubKey _ _
  ipm update u8 consuming [h8] by reclaim_pubKey _ _
  ipm update u11 consuming [h11] by reclaim_optPublicKeyUninit _ _
  ipm update u12 consuming [h12] by u_reclaim1 (spF + 1113#64) (if selfS then 1#8 else 0#8)
  ipm update hku consuming [hkbs] by ptsTo_reclaim_len 1568 hkpkLen
  ipm have m01 consuming [u0, h1] by u_merge_ab spF 664 64 40 728
  ipm have m02 consuming [m01, u2] by u_merge_ab spF 664 104 8 768
  ipm have m03 consuming [m02, h3] by u_merge_ab spF 664 112 64 776
  ipm have m04 consuming [m03, u4] by u_merge_ab spF 664 176 64 840
  ipm have m05 consuming [m04, u5] by u_merge_ab spF 664 240 64 904
  ipm have m06 consuming [m05, u6] by u_merge_ab spF 664 304 32 968
  ipm have m07 consuming [m06, u7] by u_merge_ab spF 664 336 32 1000
  ipm have m08 consuming [m07, u8] by u_merge_ab spF 664 368 32 1032
  ipm have m11 consuming [u11, u12] by u_merge_ab spF 1080 33 1 1113
  ipm have [h13a, h13b] consuming [h13] by u_split_ab spF 1114 351 31 1465
  ipm have [h1465, h1466] consuming [h13b] by u_split_ab spF 1465 1 30 1466
  ipm have m1080 consuming [m11, h13a] by u_merge_ab spF 1080 34 351 1114
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact hk.1
  ipm frame

private theorem boxSliceRegsOwn_open {block : BitVec 64 → Nat → SepProp}
    (ctPtr ctLen : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 1569) :
    BoxSliceRegsOwn block ctPtr ctLen bs ⊢
      |==> (⌜ctPtr ≠ 0#64 ∧ ctLen = 1569#64⌝ ∗ ptsToUninit ctPtr 1569 ∗ block ctPtr 1569) := by
  dsimp only [BoxSliceRegsOwn]
  rw [hl, ite_eq_right (by decide : ¬ (1569 = 0))]
  ipm enter as [[pure hP, hpts, hblk]]
  ipm update hu consuming [hpts] by ptsTo_reclaim_len 1569 hl
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact ⟨hP.2.1, hP.2.2.2⟩
  ipm frame

private theorem hs_blk150_reclaim_rest (pl : LinkPlacement)
    (ab0 remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) :
    (ptsToUninit ab0 96 ∗
      ptsToUninit (ab0 + 96#64) 16 ∗
      ptsToUninit (ab0 + 112#64) 16 ∗
      InitiateLocals pl ab0 remotePtr localPtr sessPtr idPtr bundlePtr ∗
      ptsToUninit (ab0 + 296#64) 368 ∗
      ptsToUninit (ab0 + 664#64) 400 ∗
      ptsToUninit (ab0 + 1064#64) 16 ∗
      ptsToUninit (ab0 + 1080#64) 385 ∗
      ptsToUninit (ab0 + 1465#64) 1 ∗
      ptsToUninit (ab0 + 1466#64) 30 ∗
      InitiateWakerSlots pl ab0 ∗
      ptsToUninit (ab0 + 1520#64) 5792) ⊢
      |==> ptsToUninit ab0 7312 := by
  ipm enter as [hu0, hu96, hu112, hloc, hu296, hu664, hu1064, hu1080, hu1465, hu1466, hwk, hu1520]
  ipm have hu0_112 consuming [hu0, hu96] by u_merge (m := 96) (n := 16) (k := 112) rfl rfl
  ipm have hu0_128 consuming [hu0_112, hu112] by u_merge (m := 112) (n := 16) (k := 128) rfl rfl
  ipm have hu664_1080 consuming [hu664, hu1064] by u_merge_ab ab0 664 400 16 1064
  ipm have hu664_1465 consuming [hu664_1080, hu1080] by u_merge_ab ab0 664 416 385 1080
  ipm have hu664_1466 consuming [hu664_1465, hu1465] by u_merge_ab ab0 664 801 1 1465
  ipm have hu664_1496 consuming [hu664_1466, hu1466] by u_merge_ab ab0 664 802 30 1466
  ipm update huAll consuming [hu0_128, hloc, hu296, hu664_1496, hwk, hu1520] by
    reclaim_alloca_from_stage1 pl ab0 remotePtr localPtr sessPtr idPtr bundlePtr
  ipm update intro; ipm frame

/-! ## 2. Isolated 32-Draw `coins_fill(4)` & Byte Packing (`b128..b136 → b137`) -/

private theorem hs_blk129_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr kpkClonePtr np1 : BitVec 64) {dqTape : Dfrac}
    (kpkRaw tape1 : List (BitVec 8))
    (hkpkLen : kpkRaw.length = 1568) (hkpkBnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64) :
    (ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗
      ptsTo kpkClonePtr .full kpkRaw ∗
      ptsToUninit (ab 0 + 2496#64) 1568 ∗
      ptsToUninit (ab 0 + 92#64) 4 ∗
      ptsToUninit (ab 0 + 96#64) 4 ∗
      ptsToUninit (ab 0 + 104#64) 4 ∗
      ptsToUninit (ab 0 + 5632#64) 4 ∗
      CoinsState pl dqTape np1 tape1 ∗
      ((ptsToU64 (ab 0 + 1064#64) .full kpkClonePtr ∗
        ptsTo kpkClonePtr .full kpkRaw ∗
        ptsTo (ab 0 + 2496#64) .full kpkRaw ∗
        ptsToU32 (ab 0 + 104#64) .full (drawWord tape1 0) ∗
        ptsToU32 (ab 0 + 96#64) .full (drawWord tape1 1) ∗
        ptsToU32 (ab 0 + 92#64) .full (drawWord tape1 2) ∗
        ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 3) ∗
        CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 130
         [.int .w64 ((drawWord tape1 3).zeroExtend 64), .int .w64 (ab 0 + 4096#64),
          .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 129
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  ipm enter as [hkptr, hkbs, hu2496, hu92, hu96, hu104, hu5632, hcoins, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h2496_1568 : (ab 0 + 2496#64).toNat + 1568 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have hcoins0 consuming [hcoins] by
    Entails.of_eq (show CoinsState pl dqTape np1 tape1 = CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) by
      dsimp only [npAfter]; simp)
  v5_ipm_do prog_enter
  hs_step_ops
  hs_exec 6, 10, 3, 1, (E.memcpyOk .full kpkRaw), memcpyUninitSpec, [hu2496, hkbs] by
    ipm goal split left []; · ipm goal pure; exact ⟨by rw [hkpkLen]; rfl, h2496_1568, hkpkBnd⟩
    rw [show (1568#64).toNat = 1568 from rfl]; ipm frame
  ipm intro _mcRet; ipm intro [h2496, hkbs', pure _mcEq]
  hs_step_ops
  ipm update hu5632_0 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 0 E.hpl E.hctx),
    coins4StepSpec, [hu5632_0, hcoins0] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r0; ipm intro [hd0, hcoins1]
  hs_step_ops
  ipm update hu5632_1 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h104 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 1 E.hpl E.hctx),
    coins4StepSpec, [hu5632_1, hcoins1] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r1; ipm intro [hd1, hcoins2]
  hs_step_ops
  ipm update hu5632_2 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h96 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 2 E.hpl E.hctx),
    coins4StepSpec, [hu5632_2, hcoins2] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r2; ipm intro [hd2, hcoins3]
  hs_step_ops
  ipm update hu5632_3 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h92 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 3 E.hpl E.hctx),
    coins4StepSpec, [hu5632_3, hcoins3] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r3; ipm intro [hd3, hcoins4]
  hs_step_ops
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk130_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np1 : BitVec 64) {dqTape : Dfrac} (tape1 : List (BitVec 8)) :
    (ptsToUninit (ab 0 + 72#64) 20 ∗
      ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 3) ∗
      CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗
      ((ptsToU32 (ab 0 + 88#64) .full (drawWord tape1 3) ∗
        ptsToU32 (ab 0 + 84#64) .full (drawWord tape1 4) ∗
        ptsToU32 (ab 0 + 80#64) .full (drawWord tape1 5) ∗
        ptsToU32 (ab 0 + 76#64) .full (drawWord tape1 6) ∗
        ptsToU32 (ab 0 + 72#64) .full (drawWord tape1 7) ∗
        ptsToUninit (ab 0 + 5632#64) 4 ∗
        CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 131
         [.int .w64 (ab 0 + 5632#64), .int .w64 4#64, .int .w64 sretPtr,
          .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 130
      [.int .w64 ((drawWord tape1 3).zeroExtend 64), .int .w64 (ab 0 + 4096#64),
       .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  ipm enter as [hu72, hd3, hcoins4, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have [hu72_4, hu76] consuming [hu72] by u_split_ab (ab 0) 72 4 16 76
  ipm have [hu76_4, hu80] consuming [hu76] by u_split_ab (ab 0) 76 4 12 80
  ipm have [hu80_4, hu84] consuming [hu80] by u_split_ab (ab 0) 80 4 8 84
  ipm have [hu84_4, hu88_4] consuming [hu84] by u_split_ab (ab 0) 84 4 4 88
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update hu5632_4 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h88 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 4 E.hpl E.hctx),
    coins4StepSpec, [hu5632_4, hcoins4] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r4; ipm intro [hd4, hcoins5]
  hs_step_ops
  ipm update hu5632_5 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h84 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 5 E.hpl E.hctx),
    coins4StepSpec, [hu5632_5, hcoins5] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r5; ipm intro [hd5, hcoins6]
  hs_step_ops
  ipm update hu5632_6 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h80 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 6 E.hpl E.hctx),
    coins4StepSpec, [hu5632_6, hcoins6] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r6; ipm intro [hd6, hcoins7]
  hs_step_ops
  ipm update hu5632_7 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h76 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 7 E.hpl E.hctx),
    coins4StepSpec, [hu5632_7, hcoins7] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r7; ipm intro [hd7, hcoins8]
  hs_step_ops
  ipm have h72 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  -- Note: block 131 starts with Op.call 7 11 (call-headed → absorbs |==>!)
  ipm update hu5632_8 consuming [H1] by u_reclaim_enc _ _ _
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk131_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np1 : BitVec 64) {dqTape : Dfrac} (tape1 : List (BitVec 8)) :
    (ptsToUninit (ab 0 + 56#64) 16 ∗
      ptsToUninit (ab 0 + 5632#64) 4 ∗
      CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗
      ((ptsToU32 (ab 0 + 68#64) .full (drawWord tape1 8) ∗
        ptsToU32 (ab 0 + 64#64) .full (drawWord tape1 9) ∗
        ptsToU32 (ab 0 + 60#64) .full (drawWord tape1 10) ∗
        ptsToU32 (ab 0 + 56#64) .full (drawWord tape1 11) ∗
        ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 12) ∗
        CoinsState pl dqTape (npAfter np1 tape1 13) (tape1.drop (4 * 13))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 132
         [.int .w64 ((drawWord tape1 12).zeroExtend 64), .int .w64 (ab 0 + 4096#64), .int .w64 4#64,
          .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 131
      [.int .w64 (ab 0 + 5632#64), .int .w64 4#64, .int .w64 sretPtr,
       .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  ipm enter as [hu56, hu5632_8, hcoins8, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have [hu56_4, hu60] consuming [hu56] by u_split_ab (ab 0) 56 4 12 60
  ipm have [hu60_4, hu64] consuming [hu60] by u_split_ab (ab 0) 60 4 8 64
  ipm have [hu64_4, hu68_4] consuming [hu64] by u_split_ab (ab 0) 64 4 4 68
  v5_ipm_do prog_enter
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 8 E.hpl E.hctx),
    coins4StepSpec, [hu5632_8, hcoins8] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h5632_4⟩
    ipm frame
  ipm intro _r8; ipm intro [hd8, hcoins9]
  hs_step_ops
  ipm update hu5632_9 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h68 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 9 E.hpl E.hctx),
    coins4StepSpec, [hu5632_9, hcoins9] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r9; ipm intro [hd9, hcoins10]
  hs_step_ops
  ipm update hu5632_10 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h64 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 10 E.hpl E.hctx),
    coins4StepSpec, [hu5632_10, hcoins10] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r10; ipm intro [hd10, hcoins11]
  hs_step_ops
  ipm update hu5632_11 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h60 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 11 E.hpl E.hctx),
    coins4StepSpec, [hu5632_11, hcoins11] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r11; ipm intro [hd11, hcoins12]
  hs_step_ops
  ipm update hu5632_12 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h56 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 12 E.hpl E.hctx),
    coins4StepSpec, [hu5632_12, hcoins12] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r12; ipm intro [hd12, hcoins13]
  hs_step_ops
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk132_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np1 : BitVec 64) {dqTape : Dfrac} (tape1 : List (BitVec 8)) :
    (ptsToUninit (ab 0 + 36#64) 20 ∗
      ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 12) ∗
      CoinsState pl dqTape (npAfter np1 tape1 13) (tape1.drop (4 * 13)) ∗
      ((ptsToU32 (ab 0 + 52#64) .full (drawWord tape1 12) ∗
        ptsToU32 (ab 0 + 48#64) .full (drawWord tape1 13) ∗
        ptsToU32 (ab 0 + 44#64) .full (drawWord tape1 14) ∗
        ptsToU32 (ab 0 + 40#64) .full (drawWord tape1 15) ∗
        ptsToU32 (ab 0 + 36#64) .full (drawWord tape1 16) ∗
        ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 17) ∗
        CoinsState pl dqTape (npAfter np1 tape1 18) (tape1.drop (4 * 18))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 133
         [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 132
      [.int .w64 ((drawWord tape1 12).zeroExtend 64), .int .w64 (ab 0 + 4096#64), .int .w64 4#64,
       .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  ipm enter as [hu36, hd12, hcoins13, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have [hu36_4, hu40] consuming [hu36] by u_split_ab (ab 0) 36 4 16 40
  ipm have [hu40_4, hu44] consuming [hu40] by u_split_ab (ab 0) 40 4 12 44
  ipm have [hu44_4, hu48] consuming [hu44] by u_split_ab (ab 0) 44 4 8 48
  ipm have [hu48_4, hu52_4] consuming [hu48] by u_split_ab (ab 0) 48 4 4 52
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update hu5632_13 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h52 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 13 E.hpl E.hctx),
    coins4StepSpec, [hu5632_13, hcoins13] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r13; ipm intro [hd13, hcoins14]
  hs_step_ops
  ipm update hu5632_14 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h48 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 14 E.hpl E.hctx),
    coins4StepSpec, [hu5632_14, hcoins14] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r14; ipm intro [hd14, hcoins15]
  hs_step_ops
  ipm update hu5632_15 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h44 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 15 E.hpl E.hctx),
    coins4StepSpec, [hu5632_15, hcoins15] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r15; ipm intro [hd15, hcoins16]
  hs_step_ops
  ipm update hu5632_16 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h40 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 16 E.hpl E.hctx),
    coins4StepSpec, [hu5632_16, hcoins16] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r16; ipm intro [hd16, hcoins17]
  hs_step_ops
  ipm update hu5632_17 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h36 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 17 E.hpl E.hctx),
    coins4StepSpec, [hu5632_17, hcoins17] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r17; ipm intro [hd17, hcoins18]
  hs_step_ops
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk133_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np1 : BitVec 64) {dqTape : Dfrac} (tape1 : List (BitVec 8)) :
    (ptsToUninit (ab 0 + 20#64) 16 ∗
      ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 17) ∗
      CoinsState pl dqTape (npAfter np1 tape1 18) (tape1.drop (4 * 18)) ∗
      ((ptsToU32 (ab 0 + 32#64) .full (drawWord tape1 17) ∗
        ptsToU32 (ab 0 + 28#64) .full (drawWord tape1 18) ∗
        ptsToU32 (ab 0 + 24#64) .full (drawWord tape1 19) ∗
        ptsToU32 (ab 0 + 20#64) .full (drawWord tape1 20) ∗
        ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 21) ∗
        CoinsState pl dqTape (npAfter np1 tape1 22) (tape1.drop (4 * 22))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 134
         [.int .w64 ((drawWord tape1 21).zeroExtend 64), .int .w64 (ab 0 + 5632#64), .int .w64 4#64,
          .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 133
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  ipm enter as [hu20, hd17, hcoins18, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have [hu20_4, hu24] consuming [hu20] by u_split_ab (ab 0) 20 4 12 24
  ipm have [hu24_4, hu28] consuming [hu24] by u_split_ab (ab 0) 24 4 8 28
  ipm have [hu28_4, hu32_4] consuming [hu28] by u_split_ab (ab 0) 28 4 4 32
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update hu5632_18 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h32 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 18 E.hpl E.hctx),
    coins4StepSpec, [hu5632_18, hcoins18] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r18; ipm intro [hd18, hcoins19]
  hs_step_ops
  ipm update hu5632_19 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h28 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 19 E.hpl E.hctx),
    coins4StepSpec, [hu5632_19, hcoins19] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r19; ipm intro [hd19, hcoins20]
  hs_step_ops
  ipm update hu5632_20 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h24 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 20 E.hpl E.hctx),
    coins4StepSpec, [hu5632_20, hcoins20] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r20; ipm intro [hd20, hcoins21]
  hs_step_ops
  ipm update hu5632_21 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h20 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 21 E.hpl E.hctx),
    coins4StepSpec, [hu5632_21, hcoins21] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r21; ipm intro [hd21, hcoins22]
  hs_step_ops
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk134_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np1 : BitVec 64) {dqTape : Dfrac} (tape1 : List (BitVec 8)) :
    (ptsToUninit (ab 0 + 8#64) 12 ∗
      ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 21) ∗
      CoinsState pl dqTape (npAfter np1 tape1 22) (tape1.drop (4 * 22)) ∗
      ((ptsToU32 (ab 0 + 16#64) .full (drawWord tape1 21) ∗
        ptsToU32 (ab 0 + 12#64) .full (drawWord tape1 22) ∗
        ptsToU32 (ab 0 + 8#64) .full (drawWord tape1 23) ∗
        ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 26) ∗
        CoinsState pl dqTape (npAfter np1 tape1 27) (tape1.drop (4 * 27))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 135
         [.int .w64 (ab 0 + 4096#64), .int .w64 4#64, .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
          .int .w64 ((drawWord tape1 26).zeroExtend 64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
          .int .w64 ((drawWord tape1 25).zeroExtend 64), .int .w64 ((drawWord tape1 24).zeroExtend 64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 134
      [.int .w64 ((drawWord tape1 21).zeroExtend 64), .int .w64 (ab 0 + 5632#64), .int .w64 4#64,
       .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  ipm enter as [hu8, hd21, hcoins22, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have [hu8_4, hu12] consuming [hu8] by u_split_ab (ab 0) 8 4 8 12
  ipm have [hu12_4, hu16_4] consuming [hu12] by u_split_ab (ab 0) 12 4 4 16
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update hu5632_22 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h16 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 22 E.hpl E.hctx),
    coins4StepSpec, [hu5632_22, hcoins22] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h5632_4⟩
    ipm frame
  ipm intro _r22; ipm intro [hd22, hcoins23]
  hs_step_ops
  ipm update hu5632_23 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h12 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 23 E.hpl E.hctx),
    coins4StepSpec, [hu5632_23, hcoins23] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r23; ipm intro [hd23, hcoins24]
  hs_step_ops
  ipm update hu5632_24 consuming [H1] by u_reclaim_enc _ _ _
  ipm have h8 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 24 E.hpl E.hctx),
    coins4StepSpec, [hu5632_24, hcoins24] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r24; ipm intro [hd24, hcoins25]
  hs_step_ops
  ipm update hu5632_25 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 25 E.hpl E.hctx),
    coins4StepSpec, [hu5632_25, hcoins25] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r25; ipm intro [hd25, hcoins26]
  hs_step_ops
  ipm update hu5632_26 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 26 E.hpl E.hctx),
    coins4StepSpec, [hu5632_26, hcoins26] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r26; ipm intro [hd26, hcoins27]
  hs_step_ops
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk135_coins {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np1 : BitVec 64) {dqTape : Dfrac} (tape1 : List (BitVec 8)) :
    (ptsToU32 (ab 0 + 104#64) .full (drawWord tape1 0) ∗
      ptsToUninit (ab 0 + 4064#64) 1 ∗
      ptsToUninit (ab 0 + 4088#64) 1 ∗
      ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 26) ∗
      CoinsState pl dqTape (npAfter np1 tape1 27) (tape1.drop (4 * 27)) ∗
      ((ptsToU32 (ab 0 + 104#64) .full (drawWord tape1 0) ∗
        ptsToU8 (ab 0 + 4064#64) .full ((drawWord tape1 0).truncate 8) ∗
        ptsToU8 (ab 0 + 4088#64) .full ((drawWord tape1 24).truncate 8) ∗
        ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 31) ∗
        CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32))) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 136
         [.int .w64 (ab 0 + 2496#64), .int .w64 (ab 0 + 4064#64), .int .w64 sretPtr,
          .int .w64 (ab 0 + 7312#64), .int .w64 ((drawWord tape1 26).zeroExtend 64),
          .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
          .int .w64 ((drawWord tape1 25).zeroExtend 64), .int .w64 ((drawWord tape1 30).zeroExtend 64),
          .int .w64 ((drawWord tape1 28).zeroExtend 64), .int .w64 ((drawWord tape1 29).zeroExtend 64),
          .int .w64 ((drawWord tape1 27).zeroExtend 64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 135
      [.int .w64 (ab 0 + 4096#64), .int .w64 4#64, .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
       .int .w64 ((drawWord tape1 26).zeroExtend 64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
       .int .w64 ((drawWord tape1 25).zeroExtend 64), .int .w64 ((drawWord tape1 24).zeroExtend 64)] := by
  ipm enter as [h104, hu4064, hu4088, hd26, hcoins27, hcont]
  have h5632_4 : (ab 0 + 5632#64).toNat + 4 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update hu5632_27 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 27 E.hpl E.hctx),
    coins4StepSpec, [hu5632_27, hcoins27] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r27; ipm intro [hd27, hcoins28]
  hs_step_ops
  ipm update hu5632_28 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 28 E.hpl E.hctx),
    coins4StepSpec, [hu5632_28, hcoins28] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r28; ipm intro [hd28, hcoins29]
  hs_step_ops
  ipm update hu5632_29 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 29 E.hpl E.hctx),
    coins4StepSpec, [hu5632_29, hcoins29] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r29; ipm intro [hd29, hcoins30]
  hs_step_ops
  ipm update hu5632_30 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 30 E.hpl E.hctx),
    coins4StepSpec, [hu5632_30, hcoins30] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r30; ipm intro [hd30, hcoins31]
  hs_step_ops
  ipm update hu5632_31 consuming [H] by u_reclaim_enc _ _ _
  hs_exec 7, 11, 2, 1, (hrm_coins4_step_ok dqTape (ab 0 + 5632#64) np1 tape1 31 E.hpl E.hctx),
    coins4StepSpec, [hu5632_31, hcoins31] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, rfl, h5632_4⟩
    ipm frame
  ipm intro _r31; ipm intro [hd31, hcoins32]
  hs_step_ops
  ipm have h4088 consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have h4064 consuming [H] by Entails.of_eq (enc8_to_u8 _ _)
  ipm goal apply hyp hcont; ipm frame

private theorem hs_blk136_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} (retPost tailPost : List Val → SepProp)
    (sretPtr : BitVec 64) (tape1 : List (BitVec 8)) :
    (ptsToU32 (ab 0 + 96#64) .full (drawWord tape1 1) ∗
      ptsToU32 (ab 0 + 92#64) .full (drawWord tape1 2) ∗
      ptsToU32 (ab 0 + 88#64) .full (drawWord tape1 3) ∗
      ptsToU32 (ab 0 + 84#64) .full (drawWord tape1 4) ∗
      ptsToU32 (ab 0 + 80#64) .full (drawWord tape1 5) ∗
      ptsToU32 (ab 0 + 76#64) .full (drawWord tape1 6) ∗
      ptsToU32 (ab 0 + 72#64) .full (drawWord tape1 7) ∗
      ptsToU32 (ab 0 + 68#64) .full (drawWord tape1 8) ∗
      ptsToU32 (ab 0 + 64#64) .full (drawWord tape1 9) ∗
      ptsToU32 (ab 0 + 60#64) .full (drawWord tape1 10) ∗
      ptsToU32 (ab 0 + 56#64) .full (drawWord tape1 11) ∗
      ptsToU32 (ab 0 + 52#64) .full (drawWord tape1 12) ∗
      ptsToU32 (ab 0 + 48#64) .full (drawWord tape1 13) ∗
      ptsToU32 (ab 0 + 44#64) .full (drawWord tape1 14) ∗
      ptsToU32 (ab 0 + 40#64) .full (drawWord tape1 15) ∗
      ptsToU32 (ab 0 + 36#64) .full (drawWord tape1 16) ∗
      ptsToU32 (ab 0 + 32#64) .full (drawWord tape1 17) ∗
      ptsToU32 (ab 0 + 28#64) .full (drawWord tape1 18) ∗
      ptsToUninit (ab 0 + 4065#64) 17 ∗
      ptsToUninit (ab 0 + 4089#64) 6 ∗
      ((ptsToU32 (ab 0 + 96#64) .full (drawWord tape1 1) ∗
        ptsToU32 (ab 0 + 92#64) .full (drawWord tape1 2) ∗
        ptsToU32 (ab 0 + 88#64) .full (drawWord tape1 3) ∗
        ptsToU32 (ab 0 + 84#64) .full (drawWord tape1 4) ∗
        ptsToU32 (ab 0 + 80#64) .full (drawWord tape1 5) ∗
        ptsToU32 (ab 0 + 76#64) .full (drawWord tape1 6) ∗
        ptsToU32 (ab 0 + 72#64) .full (drawWord tape1 7) ∗
        ptsToU32 (ab 0 + 68#64) .full (drawWord tape1 8) ∗
        ptsToU32 (ab 0 + 64#64) .full (drawWord tape1 9) ∗
        ptsToU32 (ab 0 + 60#64) .full (drawWord tape1 10) ∗
        ptsToU32 (ab 0 + 56#64) .full (drawWord tape1 11) ∗
        ptsToU32 (ab 0 + 52#64) .full (drawWord tape1 12) ∗
        ptsToU32 (ab 0 + 48#64) .full (drawWord tape1 13) ∗
        ptsToU32 (ab 0 + 44#64) .full (drawWord tape1 14) ∗
        ptsToU32 (ab 0 + 40#64) .full (drawWord tape1 15) ∗
        ptsToU32 (ab 0 + 36#64) .full (drawWord tape1 16) ∗
        ptsToU32 (ab 0 + 32#64) .full (drawWord tape1 17) ∗
        ptsToU32 (ab 0 + 28#64) .full (drawWord tape1 18) ∗
        ptsToU8 (ab 0 + 4065#64) .full ((drawWord tape1 1).truncate 8) ∗
        ptsToU8 (ab 0 + 4066#64) .full ((drawWord tape1 2).truncate 8) ∗
        ptsToU8 (ab 0 + 4067#64) .full ((drawWord tape1 3).truncate 8) ∗
        ptsToU8 (ab 0 + 4068#64) .full ((drawWord tape1 4).truncate 8) ∗
        ptsToU8 (ab 0 + 4069#64) .full ((drawWord tape1 5).truncate 8) ∗
        ptsToU8 (ab 0 + 4070#64) .full ((drawWord tape1 6).truncate 8) ∗
        ptsToU8 (ab 0 + 4071#64) .full ((drawWord tape1 7).truncate 8) ∗
        ptsToU8 (ab 0 + 4072#64) .full ((drawWord tape1 8).truncate 8) ∗
        ptsToU8 (ab 0 + 4073#64) .full ((drawWord tape1 9).truncate 8) ∗
        ptsToU8 (ab 0 + 4074#64) .full ((drawWord tape1 10).truncate 8) ∗
        ptsToU8 (ab 0 + 4075#64) .full ((drawWord tape1 11).truncate 8) ∗
        ptsToU8 (ab 0 + 4076#64) .full ((drawWord tape1 12).truncate 8) ∗
        ptsToU8 (ab 0 + 4077#64) .full ((drawWord tape1 13).truncate 8) ∗
        ptsToU8 (ab 0 + 4078#64) .full ((drawWord tape1 14).truncate 8) ∗
        ptsToU8 (ab 0 + 4079#64) .full ((drawWord tape1 15).truncate 8) ∗
        ptsToU8 (ab 0 + 4080#64) .full ((drawWord tape1 16).truncate 8) ∗
        ptsToU8 (ab 0 + 4081#64) .full ((drawWord tape1 17).truncate 8) ∗
        ptsToU8 (ab 0 + 4089#64) .full ((drawWord tape1 25).truncate 8) ∗
        ptsToU8 (ab 0 + 4090#64) .full ((drawWord tape1 26).truncate 8) ∗
        ptsToU8 (ab 0 + 4091#64) .full ((drawWord tape1 27).truncate 8) ∗
        ptsToU8 (ab 0 + 4092#64) .full ((drawWord tape1 28).truncate 8) ∗
        ptsToU8 (ab 0 + 4093#64) .full ((drawWord tape1 29).truncate 8) ∗
        ptsToU8 (ab 0 + 4094#64) .full ((drawWord tape1 30).truncate 8)) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 137
         [.int .w64 ((drawWord tape1 18).zeroExtend 64), .int .w64 (ab 0 + 2496#64),
          .int .w64 (ab 0 + 4064#64), .int .w64 sretPtr,
          .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 136
      [.int .w64 (ab 0 + 2496#64), .int .w64 (ab 0 + 4064#64), .int .w64 sretPtr,
       .int .w64 (ab 0 + 7312#64), .int .w64 ((drawWord tape1 26).zeroExtend 64),
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
       .int .w64 ((drawWord tape1 25).zeroExtend 64), .int .w64 ((drawWord tape1 30).zeroExtend 64),
       .int .w64 ((drawWord tape1 28).zeroExtend 64), .int .w64 ((drawWord tape1 29).zeroExtend 64),
       .int .w64 ((drawWord tape1 27).zeroExtend 64)] := by
  ipm enter as [h96, h92, h88, h84, h80, h76, h72, h68, h64, h60, h56, h52, h48, h44, h40, h36, h32, h28, hu4065, hu4089, hcont]
  ipm have [u4065, hu4066] consuming [hu4065] by u_split_ab (ab 0) 4065 1 16 4066
  ipm have [u4066, hu4067] consuming [hu4066] by u_split_ab (ab 0) 4066 1 15 4067
  ipm have [u4067, hu4068] consuming [hu4067] by u_split_ab (ab 0) 4067 1 14 4068
  ipm have [u4068, hu4069] consuming [hu4068] by u_split_ab (ab 0) 4068 1 13 4069
  ipm have [u4069, hu4070] consuming [hu4069] by u_split_ab (ab 0) 4069 1 12 4070
  ipm have [u4070, hu4071] consuming [hu4070] by u_split_ab (ab 0) 4070 1 11 4071
  ipm have [u4071, hu4072] consuming [hu4071] by u_split_ab (ab 0) 4071 1 10 4072
  ipm have [u4072, hu4073] consuming [hu4072] by u_split_ab (ab 0) 4072 1 9 4073
  ipm have [u4073, hu4074] consuming [hu4073] by u_split_ab (ab 0) 4073 1 8 4074
  ipm have [u4074, hu4075] consuming [hu4074] by u_split_ab (ab 0) 4074 1 7 4075
  ipm have [u4075, hu4076] consuming [hu4075] by u_split_ab (ab 0) 4075 1 6 4076
  ipm have [u4076, hu4077] consuming [hu4076] by u_split_ab (ab 0) 4076 1 5 4077
  ipm have [u4077, hu4078] consuming [hu4077] by u_split_ab (ab 0) 4077 1 4 4078
  ipm have [u4078, hu4079] consuming [hu4078] by u_split_ab (ab 0) 4078 1 3 4079
  ipm have [u4079, hu4080] consuming [hu4079] by u_split_ab (ab 0) 4079 1 2 4080
  ipm have [u4080, u4081] consuming [hu4080] by u_split_ab (ab 0) 4080 1 1 4081
  ipm have [u4089, hu4090] consuming [hu4089] by u_split_ab (ab 0) 4089 1 5 4090
  ipm have [u4090, hu4091] consuming [hu4090] by u_split_ab (ab 0) 4090 1 4 4091
  ipm have [u4091, hu4092] consuming [hu4091] by u_split_ab (ab 0) 4091 1 3 4092
  ipm have [u4092, hu4093] consuming [hu4092] by u_split_ab (ab 0) 4092 1 2 4093
  ipm have [u4093, u4094] consuming [hu4093] by u_split_ab (ab 0) 4093 1 1 4094
  v5_ipm_do prog_enter
  hs_step_ops
  ipm goal apply hyp hcont
  ipm exit
  simp only [enc8_to_u8, trunc8_zext64_32]
  sep_perm

/-! ## 3. KEM Encaps + `kem_ct_serialize` + `HandshakeKeys::derive` (`b137..b141 → b142`) -/

private theorem hs_blk137_to_140_kem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr : BitVec 64)
    (kpkRaw tape1 secAll : List (BitVec 8))
    {pa3 sa3 : Nat}
    (hkpkLen : kpkRaw.length = 1568)
    (hencOk : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates kpkRaw)
    (hsecLen : secAll.length = 128 ∨ secAll.length = 160)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3) :
    let kemCoins := initKemCoins tape1
    let (ctBs, ssBs) := pops.kyberEncaps kpkRaw kemCoins
    (ptsToU32 (ab 0 + 24#64) .full (drawWord tape1 19) ∗
      ptsToU32 (ab 0 + 20#64) .full (drawWord tape1 20) ∗
      ptsToU32 (ab 0 + 16#64) .full (drawWord tape1 21) ∗
      ptsToU32 (ab 0 + 12#64) .full (drawWord tape1 22) ∗
      ptsToU32 (ab 0 + 8#64) .full (drawWord tape1 23) ∗
      ptsToU32 (ab 0 + 5632#64) .full (drawWord tape1 31) ∗
      ptsToU32 (ab 0 + 96#64) .full (drawWord tape1 1) ∗
      ptsToUninit (ab 0 + 100#64) 4 ∗
      ptsToU32 (ab 0 + 104#64) .full (drawWord tape1 0) ∗
      ptsToUninit (ab 0 + 108#64) 4 ∗
      ptsTo (ab 0 + 2496#64) .full kpkRaw ∗
      ptsToU8 (ab 0 + 4064#64) .full ((drawWord tape1 0).truncate 8) ∗
      ptsToU8 (ab 0 + 4065#64) .full ((drawWord tape1 1).truncate 8) ∗
      ptsToU8 (ab 0 + 4066#64) .full ((drawWord tape1 2).truncate 8) ∗
      ptsToU8 (ab 0 + 4067#64) .full ((drawWord tape1 3).truncate 8) ∗
      ptsToU8 (ab 0 + 4068#64) .full ((drawWord tape1 4).truncate 8) ∗
      ptsToU8 (ab 0 + 4069#64) .full ((drawWord tape1 5).truncate 8) ∗
      ptsToU8 (ab 0 + 4070#64) .full ((drawWord tape1 6).truncate 8) ∗
      ptsToU8 (ab 0 + 4071#64) .full ((drawWord tape1 7).truncate 8) ∗
      ptsToU8 (ab 0 + 4072#64) .full ((drawWord tape1 8).truncate 8) ∗
      ptsToU8 (ab 0 + 4073#64) .full ((drawWord tape1 9).truncate 8) ∗
      ptsToU8 (ab 0 + 4074#64) .full ((drawWord tape1 10).truncate 8) ∗
      ptsToU8 (ab 0 + 4075#64) .full ((drawWord tape1 11).truncate 8) ∗
      ptsToU8 (ab 0 + 4076#64) .full ((drawWord tape1 12).truncate 8) ∗
      ptsToU8 (ab 0 + 4077#64) .full ((drawWord tape1 13).truncate 8) ∗
      ptsToU8 (ab 0 + 4078#64) .full ((drawWord tape1 14).truncate 8) ∗
      ptsToU8 (ab 0 + 4079#64) .full ((drawWord tape1 15).truncate 8) ∗
      ptsToU8 (ab 0 + 4080#64) .full ((drawWord tape1 16).truncate 8) ∗
      ptsToU8 (ab 0 + 4081#64) .full ((drawWord tape1 17).truncate 8) ∗
      ptsToUninit (ab 0 + 4082#64) 6 ∗
      ptsToU8 (ab 0 + 4088#64) .full ((drawWord tape1 24).truncate 8) ∗
      ptsToU8 (ab 0 + 4089#64) .full ((drawWord tape1 25).truncate 8) ∗
      ptsToU8 (ab 0 + 4090#64) .full ((drawWord tape1 26).truncate 8) ∗
      ptsToU8 (ab 0 + 4091#64) .full ((drawWord tape1 27).truncate 8) ∗
      ptsToU8 (ab 0 + 4092#64) .full ((drawWord tape1 28).truncate 8) ∗
      ptsToU8 (ab 0 + 4093#64) .full ((drawWord tape1 29).truncate 8) ∗
      ptsToU8 (ab 0 + 4094#64) .full ((drawWord tape1 30).truncate 8) ∗
      ptsToUninit (ab 0 + 4095#64) 1 ∗
      ptsToUninit (ab 0 + 4096#64) 1536 ∗
      ptsToUninit (ab 0 + 5636#64) 1628 ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗
      ptsToU64 (ab 0 + 7280#64) .full (BitVec.ofNat 64 secAll.length) ∗
      m.Heap pa3 sa3 ∗
      (∀ₛ (ssPtr ctPtr ctLen : BitVec 64) (pa4 sa4 : Nat),
        (⌜ssPtr ≠ 0#64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ pa3 - 623616 ≤ pa4 ∧ sa3 - 96 ≤ sa4⌝ ∗
          ptsToUninit (ab 0 + 8#64) 20 ∗
          ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
          ptsToU64 (ab 0 + 104#64) .full ctLen ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          ptsToU128 ssPtr .full (word128OfBytesLE ssBs 0) ∗
          ptsToU128 (ssPtr + 16#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
          m.Block ssPtr 32 ∗
          ptsToUninit (ab 0 + 2496#64) 4768 ∗
          ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗
          ptsToU64 (ab 0 + 7280#64) .full (BitVec.ofNat 64 secAll.length) ∗
          m.Heap pa4 sa4) -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 140
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 ssPtr,
           .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
           .int .w64 192#64, .int .w64 (BitVec.ofNat 64 secAll.length)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 137
      [.int .w64 ((drawWord tape1 18).zeroExtend 64), .int .w64 (ab 0 + 2496#64),
       .int .w64 (ab 0 + 4064#64), .int .w64 sretPtr,
       .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  dsimp only
  ipm enter as [h24, h20, h16, h12, h8, hd31, h96, hu100, h104, hu108, hk2496,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    hu4082, b24, b25, b26, b27, b28, b29, b30, u4095, hu4096, hu5636, hcap192, hsecLen64, hheap, hcont]
  ipm have [u4082, hu4083] consuming [hu4082] by u_split_ab (ab 0) 4082 1 5 4083
  ipm have [u4083, hu4084] consuming [hu4083] by u_split_ab (ab 0) 4083 1 4 4084
  ipm have [u4084, hu4085] consuming [hu4084] by u_split_ab (ab 0) 4084 1 3 4085
  ipm have [u4085, hu4086] consuming [hu4085] by u_split_ab (ab 0) 4085 1 2 4086
  ipm have [u4086, u4087] consuming [hu4086] by u_split_ab (ab 0) 4086 1 1 4087
  v5_ipm_do prog_enter
  hs_step_ops
  -- Reclaim hd31 at 5632 and merge with 5636..7232 into 1600-byte sret for kyber_encaps
  ipm update hu5632_4 consuming [hd31] by u_reclaim4 _ _
  ipm have [hu5636_a, hu7232] consuming [hu5636] by u_split_ab (ab 0) 5636 1596 32 7232
  ipm have hu5632_1600 consuming [hu5632_4, hu5636_a] by u_merge_ab (ab 0) 5632 4 1596 5636
  -- Join all 32 bytes at 4064..4096 into initKemCoins tape1
  ipm have b18u consuming [H111111] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b18 consuming [b18u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4082#64) .full) (trunc8_zext64_32 _))
  ipm have b19u consuming [H11111] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b19 consuming [b19u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4083#64) .full) (trunc8_zext64_32 _))
  ipm have b20u consuming [H1111] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b20 consuming [b20u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4084#64) .full) (trunc8_zext64_32 _))
  ipm have b21u consuming [H11] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b21 consuming [b21u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4085#64) .full) (trunc8_zext64_32 _))
  ipm have b22u consuming [H111] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b22 consuming [b22u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4086#64) .full) (trunc8_zext64_32 _))
  ipm have b23u consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b23 consuming [b23u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4087#64) .full) (trunc8_zext64_32 _))
  ipm have b31u consuming [H] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have b31 consuming [b31u] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 4095#64) .full) (trunc8_zext64_32 _))
  ipm have hcoins32 consuming [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] by
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using join_kem_coins_32 (ab 0 + 4064#64) tape1)
  have h2496_1568 : (ab 0 + 2496#64).toNat + 1568 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h4064_32 : (ab 0 + 4064#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h5632_1600 : (ab 0 + 5632#64).toNat + 1600 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  by_cases hterm : Kyber1024EncapsTerminates kpkRaw
  · -- Terminating KEM encapsulation
    hs_sret 15, 16, 2,
      (E.hproto.kyber_encaps_ok E.hmlkem (ab 0 + 5632#64) (ab 0 + 2496#64) (ab 0 + 4064#64) .full .full kpkRaw (initKemCoins tape1)),
      kyber1024EncapsulateSpec, [hu5632_1600, hk2496, hcoins32] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, rfl, hkpkLen, initKemCoins_length tape1, hterm, h2496_1568, h4064_32, h5632_1600⟩
      ipm frame
    ipm intro [hctss, hk2496', hcoins32']
    have ⟨hctLen, hssLen⟩ := E.hproto.encaps_len kpkRaw (initKemCoins tape1) hkpkLen (initKemCoins_length tape1)
    set ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1
    set ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
    -- Split ctBs ++ ssBs into ctBs @ 5632 (1568) and ssBs @ 7200 (16 + 16)
    ipm have [hct5632, hss7200, hss7216] consuming [hctss] by
      Entails.of_eq (show ptsTo (ab 0 + 5632#64) .full (ctBs ++ ssBs) =
          (ptsTo (ab 0 + 5632#64) .full ctBs ∗
           ptsToU128 (ab 0 + 7200#64) .full (word128OfBytesLE ssBs 0) ∗
           ptsToU128 (ab 0 + 7216#64) .full (word128OfBytesLE (ssBs.drop 16) 0)) by
        rw [ptsTo_append (addr := ab 0 + 5632#64) (bs1 := ctBs) (bs2 := ssBs) (by omega),
            show BitVec.ofNat 64 ctBs.length = 1568#64 by rw [hctLen],
            ab_add (ab 0) (a := 5632) (b := 1568) (c := 7200) rfl,
            split32_16_16 (ab 0 + 7200#64) hssLen,
            ab_add (ab 0) (a := 7200) (b := 16) (c := 7216) rfl])
    -- Step pure ops up to memcpy(4064, 5632, 1568), then reclaim initKemCoins @ 4064
    hs_step_ops
    ipm update hu4064_32 consuming [hcoins32'] by ptsTo_reclaim_len 32 (initKemCoins_length tape1)
    ipm have hu4064_1568 consuming [hu4064_32, hu4096] by u_merge_ab (ab 0) 4064 32 1536 4096
    have h4064_1568 : (ab 0 + 4064#64).toNat + 1568 ≤ 2 ^ 64 := ab0_bound hab (by omega)
    have h5632_1568 : (ab 0 + 5632#64).toNat + 1568 ≤ 2 ^ 64 := ab0_bound hab (by omega)
    hs_exec 6, 10, 3, 1, (E.memcpyOk .full ctBs), memcpyUninitSpec, [hu4064_1568, hct5632] by
      ipm goal split left []; · ipm goal pure; exact ⟨by rw [hctLen]; rfl, h4064_1568, h5632_1568⟩
      rw [show (1568#64).toNat = 1568 from rfl]; ipm frame
    ipm intro _mcCt; ipm intro [hct4064, hct5632', pure _mcCtEq]
    -- Split 7232..7264 into 16 + 16 for ssBs spill, step to noAllocShim + alloc(32, 1)
    ipm have [hu7232_16, hu7248_16] consuming [hu7232] by u_split_ab (ab 0) 7232 16 16 7248
    hs_step_ops
    hs_exec 11, 14, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by ipm frame
    ipm intro _
    hs_step_ops
    have hmp32 : mallocPhysCost 32 ≤ pa3 := Nat.le_trans (mallocPhysCost_le_of_le_1600 (by omega)) (by omega)
    have hms32 : mallocSlotsCost 32 ≤ sa3 := Nat.le_trans (mallocSlotsCost_le_32 32) (by omega)
    hs_exec 12, 11, 2, 1, (E.allocOk 32 1 pa3 sa3), hsAllocSpec, [hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, by decide, by omega, by omega, hmp32, hms32⟩
      ipm frame
    ipm intro ssPtr; ipm intro [pure hssP, hssU, hssBlk, hheap1]
    hs_step_ops
    rw [beq_eq_false_iff_ne.mpr hssP.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Enter b138: copy ssBs to ssPtr, alloc(1568, 1) → ctTmpPtr
    v5_ipm_do prog_enter
    ipm have [hssU0, hssU16] consuming [hssU] by u_split (k := 32) (m := 16) (n := 16) rfl rfl
    hs_step_ops
    hs_exec 11, 14, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by ipm frame
    ipm intro _
    hs_step_ops
    have hmp1568 : mallocPhysCost 1568 ≤ pa3 - mallocPhysCost 32 := by
      have := mallocPhysCost_le_of_le_1600 (req := 32) (by omega)
      have := mallocPhysCost_le_of_le_1600 (req := 1568) (by omega); omega
    have hms1568 : mallocSlotsCost 1568 ≤ sa3 - mallocSlotsCost 32 := by
      have := mallocSlotsCost_le_32 32; have := mallocSlotsCost_le_32 1568; omega
    hs_exec 12, 11, 2, 1,
      (E.allocOk 1568 1 (pa3 - mallocPhysCost 32) (sa3 - mallocSlotsCost 32)), hsAllocSpec, [hheap1] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, by decide, by omega, by omega, hmp1568, hms1568⟩
      ipm frame
    ipm intro ctTmpPtr; ipm intro [pure hctP, hctTmpU, hctTmpBlk, hheap2]
    hs_step_ops
    rw [beq_eq_false_iff_ne.mpr hctP.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Enter b139: memcpy(ctTmpPtr, 4064, 1568), kem_ct_serialize(5632), store ctPtr/ctLen @ 96/104, dealloc(ctTmpPtr)
    v5_ipm_do prog_enter
    hs_step_ops
    -- Reclaim old hct5632' right before Op.call 6 10 (which absorbs |==>!)
    ipm update hu5632_1568 consuming [hct5632'] by ptsTo_reclaim_len 1568 hctLen
    ipm have [hu5632_8, hu5640_rest] consuming [hu5632_1568] by u_split_ab (ab 0) 5632 8 1560 5640
    ipm have [hu5640_8, hu5648_1552] consuming [hu5640_rest] by u_split_ab (ab 0) 5640 8 1552 5648
    hs_exec 6, 10, 3, 1, (E.memcpyOk .full ctBs), memcpyUninitSpec, [hctTmpU, hct4064] by
      ipm goal split left []; · ipm goal pure; exact ⟨by rw [hctLen]; rfl, hctP.2.2, h4064_1568⟩
      rw [show (1568#64).toNat = 1568 from rfl]; ipm frame
    ipm intro _mcTmp; ipm intro [hctTmpBs, hct4064', pure _mcTmpEq]
    hs_step_ops
    ipm have h5632_u consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have h5640_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    have hmp1569 : mallocPhysCost 1569 ≤ pa3 - mallocPhysCost 32 - mallocPhysCost 1568 := by
      have := mallocPhysCost_le_of_le_1600 (req := 32) (by omega)
      have := mallocPhysCost_le_of_le_1600 (req := 1568) (by omega)
      have := mallocPhysCost_le_of_le_1600 (req := 1569) (by omega); omega
    have hms1569 : mallocSlotsCost 1569 ≤ sa3 - mallocSlotsCost 32 - mallocSlotsCost 1568 := by
      have := mallocSlotsCost_le_32 32; have := mallocSlotsCost_le_32 1568; have := mallocSlotsCost_le_32 1569; omega
    have h5632_16 : (ab 0 + 5632#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab (by omega)
    -- Reclaim 96..112 before Op.call 16 5 (which absorbs |==>!)
    ipm update hu96_4 consuming [h96] by u_reclaim4 _ _
    ipm update hu104_4 consuming [h104] by u_reclaim4 _ _
    ipm have hu96_8 consuming [hu96_4, hu100] by u_merge_ab (ab 0) 96 4 4 100
    ipm have hu104_8 consuming [hu104_4, hu108] by u_merge_ab (ab 0) 104 4 4 108
    hs_exec 16, 5, 1, 2,
      (kem_ct_serialize_borrowed_ok E.hproto (ab 0 + 5632#64) ctTmpPtr hctLen
        (pa3 - mallocPhysCost 32 - mallocPhysCost 1568) (sa3 - mallocSlotsCost 32 - mallocSlotsCost 1568)),
      kemCtSerializeBorrowSpec, [h5632_u, h5640_u, hctTmpBs, hheap2] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, hctLen, h5632_16, hctP.1, hctP.2.2, hmp1569, hms1569⟩
      rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl]; ipm frame
    ipm intro ctPtr; ipm intro ctLen; ipm intro [h5632_u', h5640_u', hctTmpBs', hboxCt, hheap3]
    hs_step_ops
    ipm have hctPtr96 consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have hctLen104 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm update hctTmpU' consuming [hctTmpBs'] by ptsTo_reclaim_len 1568 hctLen
    hs_exec 1, 4, 3, 0,
      (E.deallocOk ctTmpPtr 1568
        (pa3 - mallocPhysCost 32 - mallocPhysCost 1568 - mallocPhysCost 1569)
        (sa3 - mallocSlotsCost 32 - mallocSlotsCost 1568 - mallocSlotsCost 1569)),
      freeBlockNoRefundSpec, [hctTmpU', hctTmpBlk, hheap3] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hctP.1⟩
      ipm frame
    ipm intro hheap4
    hs_step_ops
    -- Branch condition: !(31 ≤ 192 - secAll.length && !(192 - secAll.length - 31 == 0)) = false (takes b140)
    have hbrFalse : (!(BitVec.ule 31#64 (192#64 - BitVec.ofNat 64 secAll.length) &&
        !(192#64 - BitVec.ofNat 64 secAll.length - 31#64 == 0#64))) = false := by
      rcases hsecLen with h | h <;> rw [h] <;> decide
    simp only [hbrFalse, Bool.false_eq_true, ↓reduceIte]
    have hpa4 : pa3 - 623616 ≤ pa3 - mallocPhysCost 32 - mallocPhysCost 1568 - mallocPhysCost 1569 := by
      have := mallocPhysCost_le_of_le_1600 (req := 32) (by omega)
      have := mallocPhysCost_le_of_le_1600 (req := 1568) (by omega)
      have := mallocPhysCost_le_of_le_1600 (req := 1569) (by omega); omega
    have hsa4 : sa3 - 96 ≤ sa3 - mallocSlotsCost 32 - mallocSlotsCost 1568 - mallocSlotsCost 1569 := by
      have := mallocSlotsCost_le_32 32; have := mallocSlotsCost_le_32 1568; have := mallocSlotsCost_le_32 1569; omega
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 140
        [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 ssPtr,
         .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
         .int .w64 192#64, .int .w64 (BitVec.ofNat 64 secAll.length)]) :=
      hs_wpBlock_elimBupd_of_pures_load
        [(.const .w64 18446744073709551576#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)
    ipm update u8 consuming [h8] by u_reclaim4 _ _
    ipm update u12 consuming [h12] by u_reclaim4 _ _
    ipm update u16 consuming [h16] by u_reclaim4 _ _
    ipm update u20 consuming [h20] by u_reclaim4 _ _
    ipm update u24 consuming [h24] by u_reclaim4 _ _
    ipm have m8_16 consuming [u8, u12] by u_merge_ab (ab 0) 8 4 4 12
    ipm have m8_20 consuming [m8_16, u16] by u_merge_ab (ab 0) 8 8 4 16
    ipm have m8_24 consuming [m8_20, u20] by u_merge_ab (ab 0) 8 12 4 20
    ipm have m8_28 consuming [m8_24, u24] by u_merge_ab (ab 0) 8 16 4 24
    ipm update u2496 consuming [hk2496'] by ptsTo_reclaim_len 1568 hkpkLen
    ipm update u4064 consuming [hct4064'] by ptsTo_reclaim_len 1568 hctLen
    ipm update u5632 consuming [h5632_u'] by u_reclaim8 _ _
    ipm have h5640_n consuming [h5640_u'] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full 1568#64) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm update u5640 consuming [h5640_n] by u_reclaim8 _ _
    ipm update u7200 consuming [hss7200] by u_reclaim16 _ _
    ipm update u7216 consuming [hss7216] by u_reclaim16 _ _
    ipm update u7232 consuming [H1120] by u_reclaim16 _ _
    ipm update u7248 consuming [H11] by u_reclaim16 _ _
    ipm have mu1 consuming [u2496, u4064] by u_merge_ab (ab 0) 2496 1568 1568 4064
    ipm have mu2 consuming [mu1, u5632] by u_merge_ab (ab 0) 2496 3136 8 5632
    ipm have mu3 consuming [mu2, u5640] by u_merge_ab (ab 0) 2496 3144 8 5640
    ipm have mu4 consuming [mu3, hu5648_1552] by u_merge_ab (ab 0) 2496 3152 1552 5648
    ipm have mu5 consuming [mu4, u7200] by u_merge_ab (ab 0) 2496 4704 16 7200
    ipm have mu6 consuming [mu5, u7216] by u_merge_ab (ab 0) 2496 4720 16 7216
    ipm have mu7 consuming [mu6, u7232] by u_merge_ab (ab 0) 2496 4736 16 7232
    ipm have mu8 consuming [mu7, u7248] by u_merge_ab (ab 0) 2496 4752 16 7248
    ipm have hss0_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have hss16_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have hcont1 consuming [hcont] by sepForall1_elim ssPtr
    ipm have hcont2 consuming [hcont1] by sepForall1_elim ctPtr
    ipm have hcont3 consuming [hcont2] by sepForall1_elim ctLen
    ipm have hcont4 consuming [hcont3] by sepForall2_elim
      (pa3 - mallocPhysCost 32 - mallocPhysCost 1568 - mallocPhysCost 1569)
      (sa3 - mallocSlotsCost 32 - mallocSlotsCost 1568 - mallocSlotsCost 1569)
    ipm goal apply hyp hcont4
    ipm goal split left []; · ipm goal pure; exact ⟨hssP.1, hssP.2.2, hpa4, hsa4⟩
    ipm frame
  · -- Non-terminating KEM encapsulation (under allowSampleNttExcuse)
    have hexc : pops.allowSampleNttExcuse := hencOk.resolve_right hterm
    hs_sret 15, 16, 2,
      (E.hproto.kyber_encaps_stuck_ok hexc (ab 0 + 5632#64) (ab 0 + 2496#64) (ab 0 + 4064#64) .full .full kpkRaw (initKemCoins tape1)),
      kyber1024EncapsStuckSpec, [hu5632_1600, hk2496, hcoins32] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, rfl, hkpkLen, initKemCoins_length tape1, hterm⟩
      ipm frame
    ipm intro [pure hFalse]; exact hFalse.elim

private theorem hs_blk140_to_142_derive {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr secBuf ssPtr : BitVec 64)
    (secAll ssBs : List (BitVec 8))
    {pa4 sa4 : Nat}
    (hsecLen : secAll.length = 128 ∨ secAll.length = 160) (hssLen : ssBs.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hssNe : ssPtr ≠ 0#64) :
    let secretsBs := secAll ++ ssBs
    let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
    (ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsTo secBuf .full secAll ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secAll.length) (192 - secAll.length) ∗
      m.Block secBuf 192 ∗
      ptsToU128 ssPtr .full (word128OfBytesLE ssBs 0) ∗
      ptsToU128 (ssPtr + 16#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
      m.Block ssPtr 32 ∗
      ptsToUninit (ab 0 + 2352#64) 100 ∗
      m.Heap pa4 sa4 ∗
      ((ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
        HandshakeKeysAt (ab 0 + 2352#64) .full rk ck pqrKey ∗
        m.Heap pa4 sa4) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 142
         [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 140
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 ssPtr,
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
       .int .w64 192#64, .int .w64 (BitVec.ofNat 64 secAll.length)] := by
  dsimp only
  ipm enter as [hsecPtr, hsecBs, hsecRem, hsecBlk, hss0, hss16, hssBlk, hu2352, hheap, hcont]
  have hremGe32 : 32 ≤ 192 - secAll.length := by omega
  ipm have [hrem32, hremTail] consuming [hsecRem] by
    u_split (k := 192 - secAll.length) (m := 32) (n := 192 - secAll.length - 32) (by omega) rfl
  ipm have [hrem0, hrem16] consuming [hrem32] by u_split (k := 32) (m := 16) (n := 16) rfl rfl
  v5_ipm_do prog_enter
  hs_step_ops
  -- Reclaim ssPtr (16 + 16 → 32) and dealloc(ssPtr, 32, 1)
  ipm update uss0 consuming [hss0] by u_reclaim16 _ _
  ipm update uss16 consuming [hss16] by u_reclaim16 _ _
  ipm have uss32 consuming [uss0, uss16] by u_merge (m := 16) (n := 16) (k := 32) rfl rfl
  hs_exec 1, 4, 3, 0, (E.deallocOk ssPtr 32 pa4 sa4), freeBlockNoRefundSpec, [uss32, hssBlk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hssNe⟩
    ipm frame
  ipm intro hheap1
  -- Join secAll ++ ssBs at secBuf
  ipm have hs0_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hs16_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hsecrets consuming [hsecBs, hs0_u, hs16_u] by
    Entails.of_eq (show (ptsTo secBuf .full secAll ∗
        ptsToU128 (secBuf + BitVec.ofNat 64 secAll.length) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 ((secBuf + BitVec.ofNat 64 secAll.length) + 16#64) .full (word128OfBytesLE (ssBs.drop 16) 0)) =
        ptsTo secBuf .full (secAll ++ ssBs) by
      rw [← split32_16_16 (secBuf + BitVec.ofNat 64 secAll.length) hssLen,
          ← ptsTo_append (addr := secBuf) (dq := .full) (bs1 := secAll) (bs2 := ssBs) (by omega)])
  hs_step_ops
  -- Call HandshakeKeys::derive(sret := ab 0 + 2352, x0 := secBuf, x1 := secAll.length + 32)
  have hsecAllLen : (secAll ++ ssBs).length < 2 ^ 61 := by simp [hssLen]; omega
  have h2352_al : (ab 0 + 2352#64).toNat % 4 = 0 := by have := ab0_mod8 hab (off := 2352) (by decide) (by omega); omega
  have h2352_100 : (ab 0 + 2352#64).toNat + 100 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have hsecLenBnd : secBuf.toNat + (secAll ++ ssBs).length ≤ 2 ^ 64 := by simp [hssLen]; omega
  hs_sret 17, 16, 2,
    (E.hproto.handshake_keys_derive_ok (ab 0 + 2352#64) secBuf .full (secAll ++ ssBs) pa4 sa4),
    handshakeKeysDeriveSpec, [hu2352, hsecrets, hheap1] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨by bv_omega, rfl, ?_, hsecAllLen, h2352_al, h2352_100, hsecLenBnd⟩
      simp only [List.length_append, hssLen]; bv_omega
    ipm frame
  ipm intro [hkeys, hsecrets', hheap2]
  hs_step_ops
  -- Enter b141: dealloc(secBuf, 192, 1)
  v5_ipm_do prog_enter
  hs_step_ops
  ipm update usecA consuming [hsecrets'] by ptsTo_reclaim_len (bs := secAll ++ ssBs) (secAll.length + 32) (by simp [hssLen])
  ipm have usecAll consuming [usecA, hremTail] by
    u_merge (p := secBuf) (q := secBuf + BitVec.ofNat 64 secAll.length + 32#64)
      (m := secAll.length + 32) (n := 192 - secAll.length - 32) (k := 192) (by omega) (by bv_omega)
  hs_exec 1, 4, 3, 0, (E.deallocOk secBuf 192 pa4 sa4), freeBlockNoRefundSpec, [usecAll, hsecBlk, hheap2] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsecNe⟩
    ipm frame
  ipm intro hheap3
  hs_step_ops
  ipm goal apply hyp hcont; ipm frame

/-! ## 4. Key Shuffle, `sendKp` Keygen, `RootKey::create_chain`, & `spqr::initial_state` (`b142..b149 → b154`) -/

private theorem hs_blk142_to_143 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr np2 : BitVec 64) {dqTape : Dfrac}
    (rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey) :
    let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
    let tape3 := tape2.drop 32
    (ptsToUninit (ab 0 + 2192#64) 160 ∗
      HandshakeKeysAt (ab 0 + 2352#64) .full rk ck pqrKey ∗
      ptsToUninit (ab 0 + 5632#64) 32 ∗
      CoinsState pl dqTape np2 tape2 ∗
      ((⌜rk.length = 32 ∧ pqrKey.length = 32⌝ ∗
        ptsToUninit (ab 0 + 2192#64) 32 ∗
        ptsTo (ab 0 + 2224#64) .full rk ∗
        ChainKeyAt (ab 0 + 2256#64) .full ck ∗
        ptsToUninit (ab 0 + 2292#64) 12 ∗
        ptsTo (ab 0 + 2304#64) .full pqrKey ∗
        ptsToUninit (ab 0 + 2336#64) 116 ∗
        ptsTo (ab 0 + 5632#64) .full (coinsDraw tape2 32).1 ∗
        CoinsState pl dqTape np3 tape3) -∗
       hsWpBlock pl ctx m pops sops ab retPost tailPost 143
         [.int .w64 64#64, .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 4096#64),
          .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 2224#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 142
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)] := by
  dsimp only
  ipm enter as [hu2192, hkeys, hu5632, hcoins2, hcont]
  -- Open HandshakeKeysAt @ 2352 into rk (8+16+8), pqrKey (8+16+8), ck (16+16+4)
  dsimp only [HandshakeKeysAt, ChainKeyAt]
  ipm have [pure hKP, hrk, hpqr, [pure _, hckBs, hckIdx]] from hyp hkeys
  rcases hKP with ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  ipm have [hrk0, hrk8, hrk24] consuming [hrk] by
    Entails.of_eq (show ptsTo (ab 0 + 2352#64) .full rk =
        (ptsToU64 (ab 0 + 2352#64) .full (word64OfBytesLE rk 0) ∗
         ptsToU128 (ab 0 + 2360#64) .full (word128OfBytesLE (rk.drop 8) 0) ∗
         ptsToU64 (ab 0 + 2376#64) .full (word64OfBytesLE (rk.drop 24) 0)) by
      rw [split32_8_16_8 (ab 0 + 2352#64) hrk32,
          ab_add (ab 0) (a := 2352) (b := 8) (c := 2360) rfl,
          ab_add (ab 0) (a := 2352) (b := 24) (c := 2376) rfl])
  ipm have [hpqr0, hpqr8, hpqr24] consuming [hpqr] by
    Entails.of_eq (show ptsTo ((ab 0 + 2352#64) + 32#64) .full pqrKey =
        (ptsToU64 (ab 0 + 2384#64) .full (word64OfBytesLE pqrKey 0) ∗
         ptsToU128 (ab 0 + 2392#64) .full (word128OfBytesLE (pqrKey.drop 8) 0) ∗
         ptsToU64 (ab 0 + 2408#64) .full (word64OfBytesLE (pqrKey.drop 24) 0)) by
      rw [ab_add (ab 0) (a := 2352) (b := 32) (c := 2384) rfl,
          split32_8_16_8 (ab 0 + 2384#64) hpqr32,
          ab_add (ab 0) (a := 2384) (b := 8) (c := 2392) rfl,
          ab_add (ab 0) (a := 2384) (b := 24) (c := 2408) rfl])
  ipm have [hck0, hck16] consuming [hckBs] by
    Entails.of_eq (show ptsTo ((ab 0 + 2352#64) + 64#64) .full (keyToBytes32 ck.key) =
        (ptsToU128 (ab 0 + 2416#64) .full (word128OfBytesLE (keyToBytes32 ck.key) 0) ∗
         ptsToU128 (ab 0 + 2432#64) .full (word128OfBytesLE ((keyToBytes32 ck.key).drop 16) 0)) by
      rw [ab_add (ab 0) (a := 2352) (b := 64) (c := 2416) rfl,
          split32_16_16 (ab 0 + 2416#64) hck32,
          ab_add (ab 0) (a := 2416) (b := 16) (c := 2432) rfl])
  ipm have hckIdx' consuming [hckIdx] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full ck.index)
      (show ((ab 0 + 2352#64) + 64#64) + 32#64 = ab 0 + 2448#64 by bv_omega))
  -- Split 2192..2352 into destination slots + temps
  ipm have [u2192_16, hu2208] consuming [hu2192] by u_split_ab (ab 0) 2192 16 144 2208
  ipm have [u2208_8, hu2216] consuming [hu2208] by u_split_ab (ab 0) 2208 8 136 2216
  ipm have [u2216_8, hu2224] consuming [hu2216] by u_split_ab (ab 0) 2216 8 128 2224
  ipm have [u2224_8, hu2232] consuming [hu2224] by u_split_ab (ab 0) 2224 8 120 2232
  ipm have [u2232_16, hu2248] consuming [hu2232] by u_split_ab (ab 0) 2232 16 104 2248
  ipm have [u2248_8, hu2256] consuming [hu2248] by u_split_ab (ab 0) 2248 8 96 2256
  ipm have [u2256_16, hu2272] consuming [hu2256] by u_split_ab (ab 0) 2256 16 80 2272
  ipm have [u2272_16, hu2288] consuming [hu2272] by u_split_ab (ab 0) 2272 16 64 2288
  ipm have [u2288_4, hu2292] consuming [hu2288] by u_split_ab (ab 0) 2288 4 60 2292
  ipm have [u2292_12, hu2304] consuming [hu2292] by u_split_ab (ab 0) 2292 12 48 2304
  ipm have [u2304_8, hu2312] consuming [hu2304] by u_split_ab (ab 0) 2304 8 40 2312
  ipm have [u2312_16, hu2328] consuming [hu2312] by u_split_ab (ab 0) 2312 16 24 2328
  ipm have [u2328_8, u2336_16] consuming [hu2328] by u_split_ab (ab 0) 2328 8 16 2336
  ipm have [u5632_16, u5648_16] consuming [hu5632] by u_split_ab (ab 0) 5632 16 16 5648
  v5_ipm_do prog_enter
  hs_step_ops
  -- Reclaim 5632..5664 zeros and call coins_fill(ab 0 + 5632, 32)
  ipm update u5632_a consuming [H] by u_reclaim_enc _ _ _
  ipm update u5648_a consuming [H1] by u_reclaim_enc _ _ _
  ipm have hu5632_32 consuming [u5632_a, u5648_a] by u_merge_ab (ab 0) 5632 16 16 5648
  -- Reclaim temps (2192, 2208) and old HandshakeKeysAt (2352..2452) right before Op.call 7 11!
  ipm update ur2192 consuming [H11111111111] by u_reclaim16 _ _
  ipm update ur2208 consuming [H111111111111] by u_reclaim8 _ _
  ipm have u2192_24 consuming [ur2192, ur2208] by u_merge_ab (ab 0) 2192 16 8 2208
  ipm have u2192_32 consuming [u2192_24, u2216_8] by u_merge_ab (ab 0) 2192 24 8 2216
  ipm update ur2352 consuming [hrk0] by u_reclaim8 _ _
  ipm update ur2360 consuming [hrk8] by u_reclaim16 _ _
  ipm update ur2376 consuming [hrk24] by u_reclaim8 _ _
  ipm update ur2384 consuming [hpqr0] by u_reclaim8 _ _
  ipm update ur2392 consuming [hpqr8] by u_reclaim16 _ _
  ipm update ur2408 consuming [hpqr24] by u_reclaim8 _ _
  ipm update ur2416 consuming [hck0] by u_reclaim16 _ _
  ipm update ur2432 consuming [hck16] by u_reclaim16 _ _
  ipm update ur2448 consuming [hckIdx'] by u_reclaim4 _ _
  ipm have mr1 consuming [u2336_16, ur2352] by u_merge_ab (ab 0) 2336 16 8 2352
  ipm have mr2 consuming [mr1, ur2360] by u_merge_ab (ab 0) 2336 24 16 2360
  ipm have mr3 consuming [mr2, ur2376] by u_merge_ab (ab 0) 2336 40 8 2376
  ipm have mr4 consuming [mr3, ur2384] by u_merge_ab (ab 0) 2336 48 8 2384
  ipm have mr5 consuming [mr4, ur2392] by u_merge_ab (ab 0) 2336 56 16 2392
  ipm have mr6 consuming [mr5, ur2408] by u_merge_ab (ab 0) 2336 72 8 2408
  ipm have mr7 consuming [mr6, ur2416] by u_merge_ab (ab 0) 2336 80 16 2416
  ipm have mr8 consuming [mr7, ur2432] by u_merge_ab (ab 0) 2336 96 16 2432
  ipm have u2336_116 consuming [mr8, ur2448] by u_merge_ab (ab 0) 2336 112 4 2448
  -- Recombine rk @ 2224, ck @ 2256, pqrKey @ 2304
  ipm have hrk2248 consuming [H1111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hrk2224 consuming [H11111111, H1111111, hrk2248] by
    Entails.of_eq (show (ptsTo (ab 0 + 2224#64) .full (leBytes64 (word64OfBytesLE rk 0)) ∗
        ptsTo (ab 0 + 2232#64) .full (leBytes128 (word128OfBytesLE (rk.drop 8) 0)) ∗
        ptsToU64 (ab 0 + 2248#64) .full (word64OfBytesLE (rk.drop 24) 0)) =
        ptsTo (ab 0 + 2224#64) .full rk by
      change (ptsToU64 (ab 0 + 2224#64) .full _ ∗ ptsToU128 (ab 0 + 2232#64) .full _ ∗ ptsToU64 (ab 0 + 2248#64) .full _) = _
      rw [← ab_add (ab 0) (a := 2224) (b := 8) (c := 2232) rfl,
          ← ab_add (ab 0) (a := 2224) (b := 24) (c := 2248) rfl,
          ← split32_8_16_8 (ab 0 + 2224#64) hrk32])
  ipm have hck2256a consuming [H111111] by Entails.of_eq (enc128_to_u128 _ _)
  have h2256_36 : (ab 0 + 2256#64).toNat + 36 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have hck2256 consuming [hck2256a, H111111111, H1111111111] by
    (show (ptsToU128 (ab 0 + 2256#64) .full (word128OfBytesLE (keyToBytes32 ck.key) 0) ∗
        ptsTo (ab 0 + 2272#64) .full (leBytes128 (word128OfBytesLE ((keyToBytes32 ck.key).drop 16) 0)) ∗
        ptsTo (ab 0 + 2288#64) .full (leBytes32 ck.index)) ⊢
        (⌜(ab 0 + 2256#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 2256#64) .full (keyToBytes32 ck.key) ∗
          ptsToU32 ((ab 0 + 2256#64) + 32#64) .full ck.index) by
      rw [pure_eq_emp h2256_36, emp_sepConj, ab_add (ab 0) (a := 2256) (b := 32) (c := 2288) rfl]
      change (ptsToU128 (ab 0 + 2256#64) .full _ ∗ ptsToU128 (ab 0 + 2272#64) .full _ ∗ ptsToU32 (ab 0 + 2288#64) .full _) ⊢ _
      rw [← sepConj_assoc, ← ab_add (ab 0) (a := 2256) (b := 16) (c := 2272) rfl,
          ← split32_16_16 (ab 0 + 2256#64) hck32]; exact Entails.rfl)
  ipm have hpqr2304a consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hpqr2312a consuming [H11111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hpqr2328a consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hpqr2304 consuming [hpqr2304a, hpqr2312a, hpqr2328a] by
    Entails.of_eq (show (ptsToU64 (ab 0 + 2304#64) .full _ ∗ ptsToU128 (ab 0 + 2312#64) .full _ ∗ ptsToU64 (ab 0 + 2328#64) .full _) =
        ptsTo (ab 0 + 2304#64) .full pqrKey by
      rw [← ab_add (ab 0) (a := 2304) (b := 8) (c := 2312) rfl,
          ← ab_add (ab 0) (a := 2304) (b := 24) (c := 2328) rfl,
          ← split32_8_16_8 (ab 0 + 2304#64) hpqr32])
  have h5632_32 : (ab 0 + 5632#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  hs_exec 7, 11, 2, 1, (E.coinsFillOk dqTape (ab 0 + 5632#64) np2 32 tape2),
    coinsFillUninitDropSpec, [hu5632_32, hcoins2] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h5632_32⟩
    ipm frame
  ipm intro _cfRet; ipm intro [hraw32, hcoins3]
  ipm have hcoins3' consuming [hcoins3] by
    Entails.of_eq (show CoinsState pl dqTape _ (tape2.drop (min tape2.length 32)) = CoinsState pl dqTape _ (tape2.drop 32) by
      rw [drop_min_length_eq])
  hs_step_ops
  ipm goal apply hyp hcont
  ipm goal split left []; · ipm goal pure; exact ⟨hrk32, hpqr32⟩
  ipm frame

private theorem hs_blk143_sendkp_cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ctBs rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey)
    {pa4 sa4 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hctLen : ctBs.length = 1568)
    (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32)
    (hpa4 : pops.callPhys ≤ pa4) (hsa4 : pops.callSlots ≤ sa4)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
    (ctx ∗
      ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 104#64) .full ctLen ∗
      ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 704 ∗
      ptsTo (ab 0 + 2224#64) .full rk ∗
      ChainKeyAt (ab 0 + 2256#64) .full ck ∗
      ptsToUninit (ab 0 + 2292#64) 12 ∗
      ptsTo (ab 0 + 2304#64) .full pqrKey ∗
      ptsToUninit (ab 0 + 2336#64) 3296 ∗
      ptsTo (ab 0 + 5632#64) .full (coinsDraw tape2 32).1 ∗
      ptsToUninit (ab 0 + 5664#64) 1648 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa4 sa4 ∗
      (match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
       | .error _ =>
         ∀ₛ (pa5 sa5 : Nat),
           (⌜pa4 - pops.callPhys ≤ pa5 ∧ sa4 - pops.callSlots ≤ sa5⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa5 sa5) -∗
           retPost []
       | .ok (sendRk, sendCk) =>
         ∀ₛ (pa5 sa5 : Nat),
           (⌜sendRk.length = 32 ∧ pa4 - pops.callPhys ≤ pa5 ∧ sa4 - pops.callSlots ≤ sa5⌝ ∗
             ctx ∗
             ptsToUninit (ab 0) 96 ∗
             ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
             ptsToU64 (ab 0 + 104#64) .full ctLen ∗
             ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
             ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
             BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
             InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
             SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
             InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
             InitiateWakerSlots pl (ab 0) ∗
             ptsToUninit (ab 0 + 1520#64) 736 ∗
             ChainKeyAt (ab 0 + 2256#64) .full ck ∗
             ptsToUninit (ab 0 + 2292#64) 12 ∗
             ptsTo (ab 0 + 2304#64) .full pqrKey ∗
             ptsToUninit (ab 0 + 2336#64) 160 ∗
             KeyPairAt (ab 0 + 2496#64) .full sendKp ∗
             ptsToUninit (ab 0 + 2560#64) 3072 ∗
             ptsToU32 (ab 0 + 5632#64) .full 0#32 ∗
             ptsTo (ab 0 + 5636#64) .full sendRk ∗
             ChainKeyAt (ab 0 + 5668#64) .full sendCk ∗
             ptsToUninit (ab 0 + 5704#64) 1608 ∗
             ptsToUninit sretPtr 48 ∗ m.Heap pa5 sa5) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 147
             [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 5632#64),
              .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
              .int .w64 (ab 0 + 4064#64), .int .w64 (ab 0 + 2224#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 143
      [.int .w64 64#64, .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 4096#64),
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 2224#64)] := by
  dsimp only
  ipm enter as [hctx, hu0, hctPtr, hctLenS, h112, h120, hboxCt, hloc, hsr, hparams, hwk,
    hu1520, hrk, hck, hu2292, hpqr, hu2336, hraw32, hu5664, hsret, hheap, hcont]
  -- Split 2336..5632 for sendKp @ 2496 (32 pub + 16 + 16 priv) and 4064 (16 + 16 temp)
  ipm have [hu2336_160, hu2496] consuming [hu2336] by u_split_ab (ab 0) 2336 160 3136 2496
  ipm have [hu2496_32, hu2528] consuming [hu2496] by u_split_ab (ab 0) 2496 32 3104 2528
  ipm have [hu2528_16, hu2544] consuming [hu2528] by u_split_ab (ab 0) 2528 16 3088 2544
  ipm have [hu2544_16, hu2560] consuming [hu2544] by u_split_ab (ab 0) 2544 16 3072 2560
  ipm have [hu2560_1504, hu4064] consuming [hu2560] by u_split_ab (ab 0) 2560 1504 1568 4064
  ipm have [hu4064_16, hu4080] consuming [hu4064] by u_split_ab (ab 0) 4064 16 1552 4080
  ipm have [hu4080_16, hu4096_1536] consuming [hu4080] by u_split_ab (ab 0) 4080 16 1536 4096
  -- Split raw32 for in-place clamping
  obtain ⟨b0, mid30, b31, hmid30, hraw_eq, hclamp_eq⟩ := clampScalarBytes_split32 (coinsDraw_fst_length tape2 32)
  ipm have [hb0, hmid, hb31] consuming [hraw32] by
    Entails.of_eq (show ptsTo (ab 0 + 5632#64) .full (coinsDraw tape2 32).1 =
        (ptsToU8 (ab 0 + 5632#64) .full b0 ∗ ptsTo (ab 0 + 5633#64) .full mid30 ∗ ptsToU8 (ab 0 + 5663#64) .full b31) by
      rw [hraw_eq, split32_1_30_1 (ab 0 + 5632#64) b0 mid30 b31 hmid30,
          ab_add (ab 0) (a := 5632) (b := 1) (c := 5633) rfl,
          ab_add (ab 0) (a := 5632) (b := 31) (c := 5663) rfl])
  v5_ipm_do prog_enter
  v5_ipm_do (prog_steps_block 8)
  -- Recombine clamped scalar at 5632..5664 into two w128s
  have hcl_len : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hclamp_eq]; simp [hmid30]
  ipm have hb0_u8 consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have hb31_u8 consuming [H] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have hb0_cl consuming [hb0_u8] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 5632#64) .full) (clamp_lo_eq b0))
  ipm have hb31_cl consuming [hb31_u8] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 5663#64) .full) (clamp_hi_eq b31))
  ipm have [hc5632, hc5648] consuming [hb0_cl, hmid, hb31_cl] by
    Entails.of_eq (show (ptsToU8 (ab 0 + 5632#64) .full (b0 &&& 0xf8#8) ∗ ptsTo (ab 0 + 5633#64) .full mid30 ∗ ptsToU8 (ab 0 + 5663#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) =
        (ptsToU128 (ab 0 + 5632#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape2 32).1) 0) ∗
         ptsToU128 (ab 0 + 5648#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape2 32).1).drop 16) 0)) by
      rw [← ab_add (ab 0) (a := 5632) (b := 1) (c := 5633) rfl,
          ← ab_add (ab 0) (a := 5632) (b := 31) (c := 5663) rfl,
          ← split32_1_30_1 (ab 0 + 5632#64) (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) hmid30,
          ← hclamp_eq, split32_16_16 (ab 0 + 5632#64) hcl_len,
          ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl])
  hs_step_ops
  -- Recombine 4064 + 4080 for derive_pub(sret := 2496, x0 := 4064)
  ipm have h4064_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h4080_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hsk4064 consuming [h4064_u, h4080_u] by
    Entails.of_eq (show (ptsToU128 (ab 0 + 4064#64) .full _ ∗ ptsToU128 (ab 0 + 4080#64) .full _) =
        ptsTo (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape2 32).1) by
      rw [← ab_add (ab 0) (a := 4064) (b := 16) (c := 4080) rfl, ← split32_16_16 (ab 0 + 4064#64) hcl_len])
  have h2496_32 : (ab 0 + 2496#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h4064_32 : (ab 0 + 4064#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  hs_sret 8, 9, 1, (E.hproto.private_key_derive_pub_ok (ab 0 + 2496#64) (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape2 32).1)),
    privateKeyDerivePubBytesSpec, [hu2496_32, hsk4064] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, hcl_len, h2496_32, h4064_32⟩
    ipm frame
  ipm intro [hpub2496, hsk4064']
  ipm have [h4064_lo, h4080_hi] consuming [hsk4064'] by
    Entails.of_eq (show ptsTo (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape2 32).1) =
        (ptsToU128 (ab 0 + 4064#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape2 32).1) 0) ∗
         ptsToU128 (ab 0 + 4080#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape2 32).1).drop 16) 0)) by
      rw [split32_16_16 (ab 0 + 4064#64) hcl_len, ab_add (ab 0) (a := 4064) (b := 16) (c := 4080) rfl])
  hs_step_ops
  -- Reclaim 5632..5664 before x25519_drop(4064)
  ipm update u5632_r consuming [hc5632] by u_reclaim16 _ _
  ipm update u5648_r consuming [hc5648] by u_reclaim16 _ _
  ipm have hu5632_32 consuming [u5632_r, u5648_r] by u_merge_ab (ab 0) 5632 16 16 5648
  ipm have hsk4064_drop consuming [h4064_lo, h4080_hi] by
    Entails.of_eq (show (ptsToU128 (ab 0 + 4064#64) .full _ ∗ ptsToU128 (ab 0 + 4080#64) .full _) =
        ptsTo (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape2 32).1) by
      rw [← ab_add (ab 0) (a := 4064) (b := 16) (c := 4080) rfl, ← split32_16_16 (ab 0 + 4064#64) hcl_len])
  hs_exec 9, 12, 1, 0, (E.hproto.x25519_static_drop_ok (ab 0 + 4064#64) (clampScalarBytes (coinsDraw tape2 32).1)),
    x25519Drop32CallSpec, [hsk4064_drop] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hcl_len, h4064_32⟩
    ipm frame
  ipm intro hu4064_32
  -- Fold sendKp @ 2496, keep priv @ 2528 exposed for create_chain
  ipm have h2528_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h2544_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hpriv2528 consuming [h2528_u, h2544_u] by
    Entails.of_eq (show (ptsToU128 (ab 0 + 2528#64) .full _ ∗ ptsToU128 (ab 0 + 2544#64) .full _) =
        ptsTo ((ab 0 + 2496#64) + 32#64) .full (clampScalarBytes (coinsDraw tape2 32).1) by
      rw [← ab_add (ab 0) (a := 2528) (b := 16) (c := 2544) rfl, ← split32_16_16 (ab 0 + 2528#64) hcl_len,
          ← ab_add (ab 0) (a := 2496) (b := 32) (c := 2528) rfl])
  ipm have hsendKp consuming [hpub2496, hpriv2528] by
    fold_initKeyPairFromRaw32 (ab 0 + 2496#64) (coinsDraw_fst_length tape2 32) (ab0_bound hab (by omega))
  -- Split 5632..5704 (72 B) for RootKey::create_chain sret
  ipm have [hu5664_40, hu5704] consuming [hu5664] by u_split_ab (ab 0) 5664 40 1608 5704
  ipm have hu5632_72 consuming [hu5632_32, hu5664_40] by u_merge_ab (ab 0) 5632 32 40 5664
  -- Borrow bundle.signedPreKeyPublic @ 1032 from InitiateParams75c & sendKp.privateKey @ 2528 from KeyPairAt
  ipm have [[hspk, hself], hparamsW] consuming [hparams] by
    params75c_spk408_selfS_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  dsimp only [KeyPairAt]
  ipm have [pure hkpP, hsendPub, hsendPriv] from hyp hsendKp
  ipm have hsendPriv' consuming [hsendPriv] by
    Entails.of_eq (congrArg (fun p => PrivateKeyAt p .full _) (ab_add (ab 0) (a := 2496) (b := 32) (c := 2528) rfl))
  hs_step_ops
  -- Call RootKey::create_chain(sret := 5632, x0 := 2224, x1 := 1032, x2 := 2528)
  have h2224_ne : ab 0 + 2224#64 ≠ 0#64 := ab0_ne_zero hab (by omega) (by omega)
  have h2224_32 : (ab 0 + 2224#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h5632_al : (ab 0 + 5632#64).toNat % 4 = 0 := by have := ab0_mod8 hab (off := 5632) (by decide) (by omega); omega
  have h5632_72 : (ab 0 + 5632#64).toNat + 72 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  hs_sret 18, 17, 3,
    (E.hproto.root_key_create_chain_ok (ab 0 + 5632#64) (ab 0 + 2224#64) (ab 0 + 1032#64) (ab 0 + 2528#64)
      .full .full .full rk bundle.signedPreKeyPublic sendKp.privateKey pa4 sa4),
    rootKeyCreateChainSpec, [hu5632_72, hrk, hspk, hsendPriv', hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl, h2224_ne, hrk32, h2224_32, h5632_al, h5632_72, hpa4, hsa4⟩
    ipm frame
  ipm intro hcc_post
  ipm have ⟨pure pa5, pure sa5, pure hP5, hccRes, hrk', hspk', hsendPriv'', hheap5⟩ from hyp hcc_post
  -- Restore InitiateParams75c & KeyPairAt sendKp
  ipm have hparams' consuming [hparamsW, hspk', hself] by sepImp_mp _ _
  ipm have hsendPriv_r consuming [hsendPriv''] by
    Entails.of_eq (congrArg (fun p => PrivateKeyAt p .full _) (ab_add (ab 0) (a := 2496) (b := 32) (c := 2528) rfl).symm)
  ipm have hsendKp' consuming [hsendPub, hsendPriv_r] by
    (show (PublicKeyAt (ab 0 + 2496#64) .full sendKp.publicKey ∗ PrivateKeyAt ((ab 0 + 2496#64) + 32#64) .full sendKp.privateKey) ⊢
        KeyPairAt (ab 0 + 2496#64) .full sendKp by
      dsimp only [KeyPairAt]; rw [pure_eq_emp hkpP, emp_sepConj]; exact Entails.rfl)
  -- Merge 2560..5632 back into ptsToUninit (ab 0 + 2560) 3072
  ipm have hm2560_a consuming [hu2560_1504, hu4064_32] by u_merge_ab (ab 0) 2560 1504 32 4064
  ipm have hu2560_all consuming [hm2560_a, hu4096_1536] by u_merge_ab (ab 0) 2560 1536 1536 4096
  cases hcc : pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
  | error ccErr =>
    ipm have ⟨pure pad4, pure tail16, pure hEP, htag1, hpad4, hspeOwn, htail16⟩ from hyp hccRes
    -- Relocate SignalProtocolErrorValOwn @ 5640 → sretPtr
    ipm have hspeRel consuming [hspeOwn] by
      Entails.trans speOwn_to_any (relocHead_speAny m.Block ((ab 0 + 5632#64) + 8#64) sretPtr hsret48)
    ipm have ⟨pure wSpe, pure bs40, pure hWsp, hwSpe, hbs40, hspeW⟩ from hyp hspeRel
    ipm have hwSpe' consuming [hwSpe] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full wSpe) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have [hw1, hw2, hw3, hw4, hw5] consuming [hbs40] by
      Entails.of_eq (show ptsTo ((ab 0 + 5632#64) + 8#64 + 8#64) .full bs40 =
          (ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE bs40 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5680#64) .full (word64OfBytesLE (bs40.drop 32) 0)) by
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl, ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            split_ptsTo_40_5x64 (ab 0 + 5648#64) hWsp.2,
            ab_add (ab 0) (a := 5648) (b := 8) (c := 5656) rfl,
            ab_add (ab 0) (a := 5648) (b := 16) (c := 5664) rfl,
            ab_add (ab 0) (a := 5648) (b := 24) (c := 5672) rfl,
            ab_add (ab 0) (a := 5648) (b := 32) (c := 5680) rfl])
    hs_step_ops
    -- Enter b144: loads 5640..5680 and jumps to b150
    v5_ipm_do prog_enter
    hs_step_ops
    -- Prepare for hs_blk150_err_cleanup (b150 is load-headed!)
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 150
        [.int .w64 sretPtr, .int .w64 wSpe, .int .w64 (word64OfBytesLE (bs40.drop 32) 0),
         .int .w64 (word64OfBytesLE (bs40.drop 24) 0), .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
         .int .w64 (word64OfBytesLE bs40 0), .int .w64 (word64OfBytesLE (bs40.drop 16) 0)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 104, [])] .w64 0 _ (by rfl) (by rfl)
    have hctBsLen : (8#8 :: ctBs).length = 1569 := by simp [hctLen]
    ipm update [pure hctP, hctU, hctBlk] consuming [hboxCt] by boxSliceRegsOwn_open ctPtr ctLen (8#8 :: ctBs) hctBsLen
    ipm update [pure hkpkNz, hu664, hkpkPtr, hkpkLenS, hu1080, hu1465, hu1466, hkpkU, hkpkBlk] consuming [hparams'] by
      params75c_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
    ipm have hctLen_eq consuming [hctLenS] by
      Entails.of_eq (congrArg (ptsToU64 (ab 0 + 104#64) .full) hctP.2)
    ipm goal apply by
      hs_blk150_err_cleanup E retPost tailPost sretPtr wSpe
        (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE (bs40.drop 16) 0)
        (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
        hWsp.1.2 ctPtr 1569 (by decide) hctP.1 kpkClonePtr 1568 (by decide) hkpkNz prev curr pa5 sa5
    ipm goal split left [hctPtr]; · ipm frame
    ipm goal split left [hctLen_eq]; · ipm frame
    ipm goal split left [hctU, hctBlk]; · simp only [show (1569 = 0) = False by decide, ↓reduceIte]; ipm frame
    ipm goal split left [hkpkPtr]; · ipm frame
    ipm goal split left [hkpkLenS]; · ipm frame
    ipm goal split left [hkpkU, hkpkBlk]; · simp only [show (1568 = 0) = False by decide, ↓reduceIte]; ipm frame
    ipm goal split left [hu1465]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap5]; · ipm frame
    ipm intro [hu96, hu1064, hu1465', hu296, hsw0, hst40, hheapEnd]
    -- Reclaim all remaining stack slots in 112..7312
    ipm update u112 consuming [h112] by u_reclaim8 _ _
    ipm update u120 consuming [h120] by u_reclaim8 _ _
    ipm have hu112_16 consuming [u112, u120] by u_merge_ab (ab 0) 112 8 8 120
    ipm update urk consuming [hrk'] by ptsTo_reclaim_len 32 hrk32
    ipm update uck consuming [hck] by reclaim_chainKey _ _
    ipm update upqr consuming [hpqr] by ptsTo_reclaim_len 32 hpqr32
    ipm update uskp consuming [hsendKp'] by reclaim_keyPair _ _
    ipm update utag1 consuming [htag1] by u_reclaim4 _ _
    ipm update upad4_raw consuming [hpad4] by ptsTo_reclaim_len 4 hEP.2.1
    ipm have upad4 consuming [upad4_raw] by
      Entails.of_eq (congrArg (fun p => ptsToUninit p 4) (ab_add (ab 0) (a := 5632) (b := 4) (c := 5636) rfl))
    ipm update uwSpe consuming [hwSpe'] by u_reclaim8 _ _
    ipm update uw1 consuming [hw1] by u_reclaim8 _ _
    ipm update uw2 consuming [hw2] by u_reclaim8 _ _
    ipm update uw3 consuming [hw3] by u_reclaim8 _ _
    ipm update uw4 consuming [hw4] by u_reclaim8 _ _
    ipm update uw5 consuming [hw5] by u_reclaim8 _ _
    ipm update utail16_raw consuming [htail16] by ptsTo_reclaim_len 16 hEP.2.2
    ipm have utail16 consuming [utail16_raw] by
      Entails.of_eq (congrArg (fun p => ptsToUninit p 16) (ab_add (ab 0) (a := 5632) (b := 56) (c := 5688) rfl))
    ipm have m1 consuming [hu1520, urk] by u_merge_ab (ab 0) 1520 704 32 2224
    ipm have m2 consuming [m1, uck] by u_merge_ab (ab 0) 1520 736 36 2256
    ipm have m3 consuming [m2, hu2292] by u_merge_ab (ab 0) 1520 772 12 2292
    ipm have m4 consuming [m3, upqr] by u_merge_ab (ab 0) 1520 784 32 2304
    ipm have m5 consuming [m4, hu2336_160] by u_merge_ab (ab 0) 1520 816 160 2336
    ipm have m6 consuming [m5, uskp] by u_merge_ab (ab 0) 1520 976 64 2496
    ipm have m7 consuming [m6, hu2560_all] by u_merge_ab (ab 0) 1520 1040 3072 2560
    ipm have m8 consuming [m7, utag1] by u_merge_ab (ab 0) 1520 4112 4 5632
    ipm have m9 consuming [m8, upad4] by u_merge_ab (ab 0) 1520 4116 4 5636
    ipm have m10 consuming [m9, uwSpe] by u_merge_ab (ab 0) 1520 4120 8 5640
    ipm have m11 consuming [m10, uw1] by u_merge_ab (ab 0) 1520 4128 8 5648
    ipm have m12 consuming [m11, uw2] by u_merge_ab (ab 0) 1520 4136 8 5656
    ipm have m13 consuming [m12, uw3] by u_merge_ab (ab 0) 1520 4144 8 5664
    ipm have m14 consuming [m13, uw4] by u_merge_ab (ab 0) 1520 4152 8 5672
    ipm have m15 consuming [m14, uw5] by u_merge_ab (ab 0) 1520 4160 8 5680
    ipm have m16 consuming [m15, utail16] by u_merge_ab (ab 0) 1520 4168 16 5688
    ipm have hu1520_all consuming [m16, hu5704] by u_merge_ab (ab 0) 1520 4184 1608 5704
    ipm update hu7312 consuming [hu0, hu96, hu112_16, hloc, hu296, hu664, hu1064, hu1080, hu1465', hu1466, hwk, hu1520_all] by
      hs_blk150_reclaim_rest pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
    -- Pack PollReadyUnitResultOwn m.Block sretPtr false
    ipm have hst40' consuming [hst40] by
      Entails.of_eq (congrArg (ptsTo (sretPtr + 8#64) .full) (pack_leBytes64_5 hWsp.2))
    ipm have hspeAny consuming [hspeW, hsw0, hst40'] by sepImp_mp _ _
    ipm have hres consuming [hspeAny] by
      (show SignalProtocolErrorAnyOwn m.Block sretPtr .full ⊢ PollReadyUnitResultOwn m.Block sretPtr false by
        dsimp only [PollReadyUnitResultOwn]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
    ipm have herr' consuming [hcont] by sepForall2_elim pa5 sa5
    ipm goal apply hyp herr'
    ipm goal split left []; · ipm goal pure; exact ⟨hP5.1, hP5.2⟩
    ipm frame
  | ok pair =>
    rcases pair with ⟨sendRk, sendCk⟩
    ipm have [pure hOkP, htag0, hsrk, hsck] from hyp hccRes
    hs_step_ops
    -- Reclaim rk @ 2224 into 1520..2256 (b147 is load-headed!)
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 147
        [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 5632#64),
         .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
         .int .w64 (ab 0 + 4064#64), .int .w64 (ab 0 + 2224#64)]) :=
      hs_wpBlock_elimBupd_of_pures_load
        [(.const .w64 56#64, []), (.bin .add .w64, [5, 0])] .w128 0 _ (by rfl) (by rfl)
    ipm update urk consuming [hrk'] by ptsTo_reclaim_len 32 hrk32
    ipm have hu1520_736 consuming [hu1520, urk] by u_merge_ab (ab 0) 1520 704 32 2224
    ipm have hsrk' consuming [hsrk] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full sendRk) (ab_add (ab 0) (a := 5632) (b := 4) (c := 5636) rfl))
    ipm have hsck' consuming [hsck] by
      Entails.of_eq (congrArg (fun p => ChainKeyAt p .full sendCk) (ab_add (ab 0) (a := 5632) (b := 36) (c := 5668) rfl))
    ipm have hok' consuming [hcont] by sepForall2_elim pa5 sa5
    ipm goal apply hyp hok'
    ipm goal split left []; · ipm goal pure; exact ⟨hOkP.2, hP5.1, hP5.2⟩
    dsimp only [KeyPairAt, sendKp]
    ipm frame

private theorem hs_blk147_to_154_spqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP) {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp sendKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ctBs pqrKey sendRk : List (BitVec 8)) (ck sendCk : ChainKey)
    {pa5 sa5 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hctLen : ctBs.length = 1568)
    (hpqr32 : pqrKey.length = 32) (hsrk32 : sendRk.length = 32)
    (hpa5 : 2 * pops.callPhys ≤ pa5) (hsa5 : 2 * pops.callSlots ≤ sa5)
    (hfmt : pops.allowAllocFormat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗
      ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 104#64) .full ctLen ∗
      ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 736 ∗
      ChainKeyAt (ab 0 + 2256#64) .full ck ∗
      ptsToUninit (ab 0 + 2292#64) 12 ∗
      ptsTo (ab 0 + 2304#64) .full pqrKey ∗
      ptsToUninit (ab 0 + 2336#64) 160 ∗
      KeyPairAt (ab 0 + 2496#64) .full sendKp ∗
      ptsToUninit (ab 0 + 2560#64) 3072 ∗
      ptsToU32 (ab 0 + 5632#64) .full 0#32 ∗
      ptsTo (ab 0 + 5636#64) .full sendRk ∗
      ChainKeyAt (ab 0 + 5668#64) .full sendCk ∗
      ptsToUninit (ab 0 + 5704#64) 1608 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa5 sa5 ∗
      (match spqrInitialStateRes F K (initSpqrParams pqrKey selfS) with
       | .error _ =>
         ∀ₛ (pa' sa' : Nat),
           (⌜pa5 - 2 * pops.callPhys ≤ pa' ∧ sa5 - 2 * pops.callSlots ≤ sa'⌝ ∗
             ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa') -∗
           retPost []
       | .ok pqState =>
         ∀ₛ (pa6 sa6 : Nat),
           (⌜pa5 - pops.callPhys ≤ pa6 ∧ sa5 - pops.callSlots ≤ sa6⌝ ∗
             ctx ∗
             ptsToUninit (ab 0) 96 ∗
             ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
             ptsToU64 (ab 0 + 104#64) .full ctLen ∗
             ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
             ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
             BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
             InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
             SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
             InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
             InitiateWakerSlots pl (ab 0) ∗
             ptsToUninit (ab 0 + 1520#64) 736 ∗
             ChainKeyAt (ab 0 + 2256#64) .full ck ∗
             ptsToUninit (ab 0 + 2292#64) 44 ∗
             ChainKeyAt (ab 0 + 2336#64) .full sendCk ∗
             ptsToUninit (ab 0 + 2372#64) 124 ∗
             KeyPairAt (ab 0 + 2496#64) .full sendKp ∗
             ptsToUninit (ab 0 + 2560#64) 1504 ∗
             ptsToU64 (ab 0 + 4064#64) .full 0#64 ∗
             RustVecU8Own m.Block (ab 0 + 4072#64) .full pqState ∗
             ptsToUninit (ab 0 + 4096#64) 3136 ∗
             ptsTo (ab 0 + 7232#64) .full sendRk ∗
             ptsToUninit (ab 0 + 7264#64) 48 ∗
             ptsToUninit sretPtr 48 ∗ m.Heap pa6 sa6) -∗
           hsWpBlock pl ctx m pops sops ab retPost tailPost 154
             [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
              .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 7232#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 147
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 5632#64),
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
       .int .w64 (ab 0 + 4064#64), .int .w64 (ab 0 + 2224#64)] := by
  ipm enter as [hctx, hu0, hctPtr, hctLenS, h112, h120, hboxCt, hloc, hsr, hparams, hwk,
    hu1520, hck, hu2292, hpqr, hu2336, hsendKp, hu2560, htag0, hsrk, hsck, hu5704, hsret, hheap5, hcont]
  -- Split sendRk + sendCk @ 5636..5704 for b147 loads
  obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ :=
    split_createChain_ok (ab 0 + 5632#64) (ab 0 + 7232#64) (ab 0 + 2336#64) sendCk hsrk32 (ab0_bound hab (by omega))
  ipm have [hs0, hs4, hs18, hs20, hs28, hs38] consuming [hsrk, hsck] by
    (show (ptsTo (ab 0 + 5636#64) .full sendRk ∗ ChainKeyAt (ab 0 + 5668#64) .full sendCk) ⊢
        (ptsToU32 (ab 0 + 5636#64) .full w0 ∗ ptsToU128 (ab 0 + 5640#64) .full q4 ∗
         ptsToU64 (ab 0 + 5656#64) .full x20 ∗ ptsToU64 (ab 0 + 5664#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
         ptsToU128 (ab 0 + 5672#64) .full ck4 ∗ ptsToU128 (ab 0 + 5688#64) .full qTail) by
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc_cc; exact hsrc_cc)
  -- Split destination slots: 2336 (4+16+16+124) and 7232 (4+16+8+4+48)
  ipm have [u2336_4, hu2340] consuming [hu2336] by u_split_ab (ab 0) 2336 4 156 2340
  ipm have [u2340_16, hu2356] consuming [hu2340] by u_split_ab (ab 0) 2340 16 140 2356
  ipm have [u2356_16, hu2372_124] consuming [hu2356] by u_split_ab (ab 0) 2356 16 124 2372
  ipm have [hu5704_1528, hu7232] consuming [hu5704] by u_split_ab (ab 0) 5704 1528 80 7232
  ipm have [u7232_4, hu7236] consuming [hu7232] by u_split_ab (ab 0) 7232 4 76 7236
  ipm have [u7236_16, hu7252] consuming [hu7236] by u_split_ab (ab 0) 7236 16 60 7252
  ipm have [u7252_8, hu7260] consuming [hu7252] by u_split_ab (ab 0) 7252 8 52 7260
  ipm have [u7260_4, hu7264_48] consuming [hu7260] by u_split_ab (ab 0) 7260 4 48 7264
  -- Borrow selfS @ 1113 from InitiateParams75c
  ipm have [[hspk, hself], hparamsW] consuming [hparams] by
    params75c_spk408_selfS_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  v5_ipm_do prog_enter
  hs_step_ops
  -- Reclaim CreateChainResultOwn scratch (5632..5704) right before Op.call 19 5 (which absorbs |==>!)
  ipm update utag0 consuming [htag0] by u_reclaim4 _ _
  ipm update us0 consuming [hs0] by u_reclaim4 _ _
  ipm update us4 consuming [hs4] by u_reclaim16 _ _
  ipm update us18 consuming [hs18] by u_reclaim8 _ _
  ipm update us20 consuming [hs20] by u_reclaim8 _ _
  ipm update us28 consuming [hs28] by u_reclaim16 _ _
  ipm update us38 consuming [hs38] by u_reclaim16 _ _
  ipm have mu0 consuming [utag0, us0] by u_merge_ab (ab 0) 5632 4 4 5636
  ipm have mu1 consuming [mu0, us4] by u_merge_ab (ab 0) 5632 8 16 5640
  ipm have mu2 consuming [mu1, us18] by u_merge_ab (ab 0) 5632 24 8 5656
  ipm have mu3 consuming [mu2, us20] by u_merge_ab (ab 0) 5632 32 8 5664
  ipm have mu4 consuming [mu3, us28] by u_merge_ab (ab 0) 5632 40 16 5672
  ipm have hu5632_72 consuming [mu4, us38] by u_merge_ab (ab 0) 5632 56 16 5688
  ipm have [u5632_8, hu5640] consuming [hu5632_72] by u_split_ab (ab 0) 5632 8 64 5640
  ipm have [u5640_8, hu5648] consuming [hu5640] by u_split_ab (ab 0) 5640 8 56 5648
  ipm have [u5648_4, hu5652] consuming [hu5648] by u_split_ab (ab 0) 5648 4 52 5652
  ipm have [u5652_4, hu5656] consuming [hu5652] by u_split_ab (ab 0) 5652 4 48 5656
  ipm have [u5656_8, hu5664] consuming [hu5656] by u_split_ab (ab 0) 5656 8 40 5664
  ipm have [u5664_4, hu5668] consuming [hu5664] by u_split_ab (ab 0) 5664 4 36 5668
  ipm have [u5668_4, hu5672_32] consuming [hu5668] by u_split_ab (ab 0) 5668 4 32 5672
  -- Call spqr_chain_params(selfS) (sym 19 cc 5, 1 arg, 2 rets)
  have hx0_cp : (BitVec.truncate 32 (BitVec.zeroExtend 64 (if selfS = true then 1#8 else 0#8)) != 0#32) = selfS := by
    cases selfS <;> decide
  hs_exec 19, 5, 1, 2, (E.hproto.spqr_chain_params_ok selfS), spqrChainParamsSpec, [] by
    ipm goal pure; exact hx0_cp
  ipm intro cp0; ipm intro cp1; ipm intro [pure hcpRet]
  rcases hcpRet with ⟨hcp0, hcp1⟩; subst hcp0; subst hcp1
  -- Restore InitiateParams75c, pack sendRk @ 7232 & sendCk @ 2336
  ipm have hparams' consuming [hparamsW, hspk, hself] by sepImp_mp _ _
  ipm have hs_7232 consuming [H11111] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hs_7236 consuming [H1111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hs_7252 consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hs_7260u consuming [H11] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hs_7260 consuming [hs_7260u] by Entails.of_eq (congrArg (ptsToU32 (ab 0 + 7260#64) .full) (pack64_lo32 w28 ck0))
  ipm have hsendRk consuming [hs_7232, hs_7236, hs_7252, hs_7260] by
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hdst_srk)
  ipm have hc_2336u consuming [H1] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hc_2336 consuming [hc_2336u] by Entails.of_eq (congrArg (ptsToU32 (ab 0 + 2336#64) .full) (pack64_hi32 w28 ck0))
  ipm have hc_2340 consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hc_2356 consuming [H111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hsendCk consuming [hc_2336, hc_2340, hc_2356] by
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hdst_sck)
  -- Extract cst8_off48Atom u64 from ctx, step b147 through adrp+lo12 load + isaRaw 259/263 → b148
  ipm have [hctx, hctx2] consuming [hctx] by AtomSep.pers_dup ctx
  ipm have hcst8 consuming [hctx2] by hrm_ctx_cst8_off48_u64 E.hctx
  hs_step_ops
  rw [show ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
      (hsEnvCtx pl ctx m pops sops) 20) = pl.atomAddr cst8_off48Atom.id from hsSymAddr_20 pl]
  hs_step_ops
  -- Enter b148: store 5652, fold SpqrParamsOwn, call spqr::initial_state(sret := 4064, x0 := 5632)
  v5_ipm_do prog_enter
  hs_step_ops
  -- Materialize 4-byte padSpqr @ 5668 (Op.call 21 9 absorbs |==>!)
  ipm goal apply by hs_materialize_post (ab 0 + 5668#64) 4
  ipm goal split left [u5668_4]; · ipm frame
  ipm intro padSpqr; ipm intro pure hpadSpqr; ipm intro hpad5668
  -- Fold SpqrParamsOwn @ 5632 with authKey @ 2304
  ipm have hp5652 consuming [H] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hp5664 consuming [H31] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hp5656u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hp5656 consuming [hp5656u] by
    Entails.of_eq (congrArg (ptsToU64 (ab 0 + 5656#64) .full)
      (show BitVec.truncate 64 (BitVec.zeroExtend 128 4294967296#64) = 4294967296#64 from rfl))
  ipm have hp5640 consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hp5648u consuming [H30] by Entails.of_eq (enc32_to_u32 _ _)
  ipm have hp5648 consuming [hp5648u] by
    Entails.of_eq (congrArg (ptsToU32 (ab 0 + 5648#64) .full)
      (show BitVec.truncate 32 (if selfS = true then 0xffffffff#64 else 25000#64) =
          (if selfS then 0xffffffff#32 else 25000#32) by cases selfS <;> rfl))
  ipm have hp5632 consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
  have h5632_40 : (ab 0 + 5632#64).toNat + 40 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h2304_ne : ab 0 + 2304#64 ≠ 0#64 := ab0_ne_zero hab (by omega) (by omega)
  have h2304_32 : (ab 0 + 2304#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  ipm have hspqrP consuming [hp5632, hp5640, hp5648, hp5652, hp5656, hp5664, hpad5668, hpqr] by
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      fold_spqrParamsOwn (ab 0 + 5632#64) (ab 0 + 2304#64) selfS h5632_40 hpadSpqr h2304_ne hpqr32 h2304_32)
  -- Split 2560..5632 into 2560..4064 (1504), 4064..4096 (32 sret), 4096..5632 (1536)
  ipm have [hu2560_1504, hu4064] consuming [hu2560] by u_split_ab (ab 0) 2560 1504 1568 4064
  ipm have [hu4064_32, hu4096_1536] consuming [hu4064] by u_split_ab (ab 0) 4064 32 1536 4096
  have h5632_ne : ab 0 + 5632#64 ≠ 0#64 := ab0_ne_zero hab (by omega) (by omega)
  have h5632_al8 : (ab 0 + 5632#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h4064_ne : ab 0 + 4064#64 ≠ 0#64 := ab0_ne_zero hab (by omega) (by omega)
  have h4064_al8 : (ab 0 + 4064#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h4064_32 : (ab 0 + 4064#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have hauth_le : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  hs_sret 21, 9, 1,
    (E.hproto.spqr_initial_state_ok (ab 0 + 5632#64) (ab 0 + 2304#64) (ab 0 + 4064#64)
      .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5),
    spqrInitialStateSpec, [hu4064_32, hspqrP, hheap5] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, h5632_ne, h5632_al8, h4064_ne, h4064_al8, h4064_32, hauth_le, by omega, by omega⟩
    rw [sepConj_emp]; ipm frame
  ipm intro hspqr_post
  ipm have ⟨pure pa6, pure sa6, pure hP6, hspqrRes, hspqrP', hheap6, _⟩ from hyp hspqr_post
  cases hres : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) with
  | ok pqState =>
    ipm have [pure _, htag0_64, hpqVec] from hyp hspqrRes
    hs_step_ops
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h (by decide)))]
    -- Reclaim SpqrParamsOwn @ 5632 & 2304 before b154 (which is load-headed!)
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 154
        [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
         .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 7232#64)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 4072, [])] .w64 0 _ (by rfl) (by rfl)
    ipm update [hu5632_40, hu2304_32] consuming [hspqrP'] by reclaim_spqrParams (ab 0 + 5632#64) (ab 0 + 2304#64) selfS hpqr32
    ipm have hu2292_44 consuming [hu2292, hu2304_32] by u_merge_ab (ab 0) 2292 12 32 2304
    ipm have hm4096_1 consuming [hu4096_1536, hu5632_40] by u_merge_ab (ab 0) 4096 1536 40 5632
    ipm have hm4096_2 consuming [hm4096_1, hu5672_32] by u_merge_ab (ab 0) 4096 1576 32 5672
    ipm have hu4096_3136 consuming [hm4096_2, hu5704_1528] by u_merge_ab (ab 0) 4096 1608 1528 5704
    ipm have hpqVec' consuming [hpqVec] by
      Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full pqState) (ab_add (ab 0) (a := 4064) (b := 8) (c := 4072) rfl))
    ipm have hok' consuming [hcont] by sepForall2_elim pa6 sa6
    ipm goal apply hyp hok'
    ipm goal split left []; · ipm goal pure; exact ⟨hP6.1, hP6.2⟩
    ipm frame
  | error err =>
    ipm have [pure _, htag1_64, herrOwn] from hyp hspqrRes
    hs_step_ops
    -- Enter b149: unpack SpqrErrorOwn @ 4072 → copy to 2464, setup args @ 2192, call format_inner
    v5_ipm_do prog_enter
    ipm have herr4072 consuming [herrOwn] by
      Entails.of_eq (congrArg (fun p => SpqrErrorOwn p .full err) (ab_add (ab 0) (a := 4064) (b := 8) (c := 4072) rfl))
    ipm have herrChunks consuming [herr4072] by spqrErrorOwn_to_chunks (ab 0 + 4072#64) err
    ipm have ⟨pure c0, pure c1, pure hChunks, hc0Pts, hc1Pts, hrestErr⟩ from hyp herrChunks
    have hc0_w : leBytes128 (word128OfBytesLE c0 0) = c0 := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    have hc1_w : leBytes64 (word64OfBytesLE c1 0) = c1 := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    ipm have hc0_u consuming [hc0Pts] by
      Entails.of_eq (show ptsTo (ab 0 + 4072#64) .full c0 = ptsToU128 (ab 0 + 4072#64) .full (word128OfBytesLE c0 0) by
        dsimp only [ptsToU128]; rw [hc0_w])
    ipm have hc1_u consuming [hc1Pts] by
      Entails.of_eq (show ptsTo ((ab 0 + 4072#64) + 16#64) .full c1 = ptsToU64 (ab 0 + 4088#64) .full (word64OfBytesLE c1 0) by
        rw [ab_add (ab 0) (a := 4072) (b := 16) (c := 4088) rfl]; dsimp only [ptsToU64]; rw [hc1_w])
    -- Split 1520..2256 for args @ 2192 (8 + 8) and 2372..2496 for err copy @ 2464 (16 + 8)
    ipm have [hu1520_672, hu2192] consuming [hu1520] by u_split_ab (ab 0) 1520 672 64 2192
    ipm have [u2192_8, hu2200] consuming [hu2192] by u_split_ab (ab 0) 2192 8 56 2200
    ipm have [u2200_8, hu2208_48] consuming [hu2200] by u_split_ab (ab 0) 2200 8 48 2208
    ipm have [hu2372_92, hu2464] consuming [hu2372_124] by u_split_ab (ab 0) 2372 92 32 2464
    ipm have [u2464_16, hu2480] consuming [hu2464] by u_split_ab (ab 0) 2464 16 16 2480
    ipm have [u2480_8, hu2488_8] consuming [hu2480] by u_split_ab (ab 0) 2480 8 8 2488
    hs_step_ops
    -- Reclaim SpqrParamsOwn @ 5632..5672 + 2304..2336 and materialize tail16 @ 5664..5680 right at Op.call 24 16!
    ipm update [hu5632_40, hu2304_32] consuming [hspqrP'] by reclaim_spqrParams (ab 0 + 5632#64) (ab 0 + 2304#64) selfS hpqr32
    ipm have hu5632_72' consuming [hu5632_40, hu5672_32] by u_merge_ab (ab 0) 5632 40 32 5672
    ipm have [hu5632_8', hu5640_64] consuming [hu5632_72'] by u_split_ab (ab 0) 5632 8 64 5640
    ipm have [hu5640_24, hu5664_40] consuming [hu5640_64] by u_split_ab (ab 0) 5640 24 40 5664
    ipm have [hu5664_16, hu5680_24] consuming [hu5664_40] by u_split_ab (ab 0) 5664 16 24 5680
    ipm goal apply by hs_materialize_post (ab 0 + 5664#64) 16
    ipm goal split left [hu5664_16]; · ipm frame
    ipm intro tail16; ipm intro pure htail16; ipm intro htail5664
    -- Pack args @ 2192 (16 B) and SpqrErrorOwn @ 2464
    ipm have harg0 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have harg1 consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have hargs2192 consuming [harg0, harg1] by
      Entails.of_eq (show (ptsToU64 (ab 0 + 2192#64) .full (ab 0 + 2464#64) ∗
            ptsToU64 (ab 0 + 2200#64) .full ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr (hsEnvCtx pl ctx m pops sops) 23)) =
          ptsTo (ab 0 + 2192#64) .full (leBytes64 (ab 0 + 2464#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) by
        rw [show ((progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
              (hsEnvCtx pl ctx m pops sops) 23) = pl.symAddr spqrErrorFmtSym from hsSymAddr_23 pl,
            ← ab_add (ab 0) (a := 2192) (b := 8) (c := 2200) rfl,
            ptsToU64_pair_eq (ab 0 + 2192#64) (ab 0 + 2464#64) (pl.symAddr spqrErrorFmtSym)])
    ipm have herr2464_0 consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have herr2464_1 consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have herr2464 consuming [herr2464_0, herr2464_1, hrestErr] by
      (show (ptsToU128 (ab 0 + 2464#64) .full (word128OfBytesLE c0 0) ∗
             ptsToU64 (ab 0 + 2480#64) .full (word64OfBytesLE c1 0) ∗ SpqrErrorRest err (c0 ++ c1)) ⊢
          SpqrErrorOwn (ab 0 + 2464#64) .full err by
        dsimp only [ptsToU128, ptsToU64]; rw [hc0_w, hc1_w, ← ab_add (ab 0) (a := 2464) (b := 16) (c := 2480) rfl]
        exact spqrErrorOwn_of_chunks (ab 0 + 2464#64) err c0 c1 (ab0_bound hab (by omega)) hChunks.1 hChunks.2)
    have hpieces22 : (progArch arm64V4Arch LeakModel.erased MidProg.empty (hsEnvCtx pl ctx m pops sops) {} fun o _ => onExit o).symAddr
        (hsEnvCtx pl ctx m pops sops) 22 = pl.atomAddr str1_1_off3d5Atom.id := hsSymAddr_22 pl
    have hni := fun msg (hc : err = .invalidParams msg) =>
      spqrInitialState_not_invalidParams F K (initSpqrParams pqrKey selfS) hres msg hc
    have h2192_al8 : (ab 0 + 2192#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
    have h2192_16 : (ab 0 + 2192#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab (by omega)
    have h5640_al8 : (ab 0 + 5640#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
    have h5640_24 : (ab 0 + 5640#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab (by omega)
    rcases hP6 with ⟨hpa6, hsa6⟩
    hs_sret 24, 16, 2,
      (E.hproto.alloc_format_inner_err_ok hfmt (pl.atomAddr str1_1_off3d5Atom.id) (ab 0 + 2192#64)
        (ab 0 + 2464#64) (ab 0 + 5640#64) .full err pa6 sa6 (Or.inl rfl)
        (by cases err with | invalidParams msg => exact False.elim (hni msg rfl) | _ => trivial)),
      allocFmtFormatInnerErrSpec, [hu5640_24, hargs2192, herr2464, hheap6] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hpieces22, rfl, rfl, h2192_al8, h2192_16, h5640_al8, h5640_24, by omega, by omega⟩
      ipm frame
    ipm intro hfmt_post
    ipm have ⟨pure fmtBytes, pure pa7, pure sa7, pure hP7, hfmtVec, hargs2192', herr2464', hheap7⟩ from hyp hfmt_post
    rcases hP7 with ⟨hpa7, hsa7⟩
    -- Relocate fmtVec @ 5640 → sretPtr + 8, split into 3 × u64, split tail16 @ 5664 into 2 × u64
    have hsret8_24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      have : (sretPtr + 8#64).toNat = sretPtr.toNat + 8 := by bv_omega
      omega
    ipm have hrelFmt consuming [hfmtVec] by
      reloc_vecU8 m.Block .full fmtBytes (ab 0 + 5640#64) (sretPtr + 8#64) hsret8_24
    ipm have ⟨pure vBs, pure hvBs24, hvPts, hvWand⟩ from hyp hrelFmt
    ipm have [hv0, hv1, hv2] consuming [hvPts] by
      Entails.of_eq (show ptsTo (ab 0 + 5640#64) .full vBs =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE vBs 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (vBs.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (vBs.drop 16) 0)) by
        rw [split24_3x64 (ab 0 + 5640#64) hvBs24,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl])
    ipm have [ht0, ht1] consuming [htail5664] by
      Entails.of_eq (show ptsTo (ab 0 + 5664#64) .full tail16 =
          (ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE tail16 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (tail16.drop 8) 0)) by
        rw [split16_2x64 (ab 0 + 5664#64) htail16, ab_add (ab 0) (a := 5664) (b := 8) (c := 5672) rfl])
    hs_step_ops
    -- Call hs_blk150_err_cleanup (b150 is load-headed!)
    have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 150
        [.int .w64 sretPtr, .int .w64 9223372036854775808#64, .int .w64 (word64OfBytesLE (tail16.drop 8) 0),
         .int .w64 (word64OfBytesLE tail16 0), .int .w64 (word64OfBytesLE (vBs.drop 8) 0),
         .int .w64 (word64OfBytesLE vBs 0), .int .w64 (word64OfBytesLE (vBs.drop 16) 0)]) :=
      hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 104, [])] .w64 0 _ (by rfl) (by rfl)
    have hctBsLen : (8#8 :: ctBs).length = 1569 := by simp [hctLen]
    ipm update [pure hctP, hctU, hctBlk] consuming [hboxCt] by boxSliceRegsOwn_open ctPtr ctLen (8#8 :: ctBs) hctBsLen
    ipm update [pure hkpkNz, hu664, hkpkPtr, hkpkLenS, hu1080, hu1465, hu1466, hkpkU, hkpkBlk] consuming [hparams'] by
      params75c_err_open m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS hkpkLen
    ipm have hctLen_eq consuming [hctLenS] by
      Entails.of_eq (congrArg (ptsToU64 (ab 0 + 104#64) .full) hctP.2)
    ipm goal apply by
      hs_blk150_err_cleanup E retPost tailPost sretPtr 9223372036854775808#64
        (word64OfBytesLE vBs 0) (word64OfBytesLE (vBs.drop 8) 0) (word64OfBytesLE (vBs.drop 16) 0)
        (word64OfBytesLE tail16 0) (word64OfBytesLE (tail16.drop 8) 0)
        (by decide) ctPtr 1569 (by decide) hctP.1 kpkClonePtr 1568 (by decide) hkpkNz prev curr pa7 sa7
    ipm goal split left [hctPtr]; · ipm frame
    ipm goal split left [hctLen_eq]; · ipm frame
    ipm goal split left [hctU, hctBlk]; · simp only [show (1569 = 0) = False by decide, ↓reduceIte]; ipm frame
    ipm goal split left [hkpkPtr]; · ipm frame
    ipm goal split left [hkpkLenS]; · ipm frame
    ipm goal split left [hkpkU, hkpkBlk]; · simp only [show (1568 = 0) = False by decide, ↓reduceIte]; ipm frame
    ipm goal split left [hu1465]; · ipm frame
    ipm goal split left [hsr]; · ipm frame
    ipm goal split left [hsret]; · ipm frame
    ipm goal split left [hheap7]; · ipm frame
    ipm intro [hu96, hu1064, hu1465', hu296, hsw0, hst40, hheapEnd]
    -- Reclaim all remaining stack slots in 112..7312
    ipm update u112 consuming [h112] by u_reclaim8 _ _
    ipm update u120 consuming [h120] by u_reclaim8 _ _
    ipm have hu112_16 consuming [u112, u120] by u_merge_ab (ab 0) 112 8 8 120
    ipm update uargs consuming [hargs2192'] by
      ptsTo_reclaim_len (bs := leBytes64 (ab 0 + 2464#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) 16 (by simp)
    ipm update uck consuming [hck] by reclaim_chainKey _ _
    ipm update usck consuming [hsendCk] by reclaim_chainKey _ _
    ipm update uerr2464 consuming [herr2464'] by reclaim_spqrErrorOwn _ _
    ipm update uskp consuming [hsendKp] by reclaim_keyPair _ _
    ipm update utag4064 consuming [htag1_64] by u_reclaim8 _ _
    ipm update uc0 consuming [hc0_u] by u_reclaim16 _ _
    ipm update uc1 consuming [hc1_u] by u_reclaim8 _ _
    ipm update uv0 consuming [hv0] by u_reclaim8 _ _
    ipm update uv1 consuming [hv1] by u_reclaim8 _ _
    ipm update uv2 consuming [hv2] by u_reclaim8 _ _
    ipm update ut0 consuming [ht0] by u_reclaim8 _ _
    ipm update ut1 consuming [ht1] by u_reclaim8 _ _
    ipm update usrk consuming [hsendRk] by ptsTo_reclaim_len 32 hsrk32
    ipm have n1 consuming [hu1520_672, uargs] by u_merge_ab (ab 0) 1520 672 16 2192
    ipm have n2 consuming [n1, hu2208_48] by u_merge_ab (ab 0) 1520 688 48 2208
    ipm have n3 consuming [n2, uck] by u_merge_ab (ab 0) 1520 736 36 2256
    ipm have n4 consuming [n3, hu2292] by u_merge_ab (ab 0) 1520 772 12 2292
    ipm have n5 consuming [n4, hu2304_32] by u_merge_ab (ab 0) 1520 784 32 2304
    ipm have n6 consuming [n5, usck] by u_merge_ab (ab 0) 1520 816 36 2336
    ipm have n7 consuming [n6, hu2372_92] by u_merge_ab (ab 0) 1520 852 92 2372
    ipm have n8 consuming [n7, uerr2464] by u_merge_ab (ab 0) 1520 944 24 2464
    ipm have n9 consuming [n8, hu2488_8] by u_merge_ab (ab 0) 1520 968 8 2488
    ipm have n10 consuming [n9, uskp] by u_merge_ab (ab 0) 1520 976 64 2496
    ipm have n11 consuming [n10, hu2560_1504] by u_merge_ab (ab 0) 1520 1040 1504 2560
    ipm have n12 consuming [n11, utag4064] by u_merge_ab (ab 0) 1520 2544 8 4064
    ipm have n13 consuming [n12, uc0] by u_merge_ab (ab 0) 1520 2552 16 4072
    ipm have n14 consuming [n13, uc1] by u_merge_ab (ab 0) 1520 2568 8 4088
    ipm have n15 consuming [n14, hu4096_1536] by u_merge_ab (ab 0) 1520 2576 1536 4096
    ipm have n16 consuming [n15, hu5632_8'] by u_merge_ab (ab 0) 1520 4112 8 5632
    ipm have n17 consuming [n16, uv0] by u_merge_ab (ab 0) 1520 4120 8 5640
    ipm have n18 consuming [n17, uv1] by u_merge_ab (ab 0) 1520 4128 8 5648
    ipm have n19 consuming [n18, uv2] by u_merge_ab (ab 0) 1520 4136 8 5656
    ipm have n20 consuming [n19, ut0] by u_merge_ab (ab 0) 1520 4144 8 5664
    ipm have n21 consuming [n20, ut1] by u_merge_ab (ab 0) 1520 4152 8 5672
    ipm have n22 consuming [n21, hu5680_24] by u_merge_ab (ab 0) 1520 4160 24 5680
    ipm have n23 consuming [n22, hu5704_1528] by u_merge_ab (ab 0) 1520 4184 1528 5704
    ipm have n24 consuming [n23, usrk] by u_merge_ab (ab 0) 1520 5712 32 7232
    ipm have hu1520_all consuming [n24, hu7264_48] by u_merge_ab (ab 0) 1520 5744 48 7264
    ipm update hu7312 consuming [hu0, hu96, hu112_16, hloc, hu296, hu664, hu1064, hu1080, hu1465', hu1466, hwk, hu1520_all] by
      hs_blk150_reclaim_rest pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
    -- Pack PollReadyUnitResultOwn m.Block sretPtr false via spe_withString_own
    ipm have [hs_v, hs_t] consuming [hst40] by
      Entails.of_eq (show ptsTo (sretPtr + 8#64) .full
            (leBytes64 (word64OfBytesLE vBs 0) ++ leBytes64 (word64OfBytesLE (vBs.drop 8) 0) ++
             leBytes64 (word64OfBytesLE (vBs.drop 16) 0) ++ leBytes64 (word64OfBytesLE tail16 0) ++
             leBytes64 (word64OfBytesLE (tail16.drop 8) 0)) =
          (ptsTo (sretPtr + 8#64) .full vBs ∗ ptsTo (sretPtr + 32#64) .full tail16) by
        rw [List.append_assoc (leBytes64 (word64OfBytesLE vBs 0) ++ leBytes64 (word64OfBytesLE (vBs.drop 8) 0) ++ leBytes64 (word64OfBytesLE (vBs.drop 16) 0)),
            pack_leBytes64_3 hvBs24, pack_leBytes64_2 htail16,
            ptsTo_append (addr := sretPtr + 8#64) (bs1 := vBs) (bs2 := tail16) (by omega),
            show BitVec.ofNat 64 vBs.length = 24#64 by rw [hvBs24],
            show (sretPtr + 8#64) + 24#64 = sretPtr + 32#64 by bv_omega])
    ipm have hvecSret consuming [hvWand, hs_v] by sepImp_mp _ _
    ipm have hres consuming [hsw0, hvecSret, hs_t] by
      (show (ptsToU64 sretPtr .full 9223372036854775808#64 ∗ RustVecU8Own m.Block (sretPtr + 8#64) .full fmtBytes ∗ ptsTo (sretPtr + 32#64) .full tail16) ⊢
          PollReadyUnitResultOwn m.Block sretPtr false by
        rw [show (9223372036854775808#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 0 from rfl]
        exact spe_withString_own m.Block sretPtr 0 fmtBytes tail16 hsret48 (by decide) htail16)
    ipm have herr' consuming [hcont] by sepForall2_elim pa7 sa7
    ipm goal apply hyp herr'
    ipm goal split left []; · ipm goal pure; exact ⟨by omega, by omega⟩
    ipm frame

/-! ## 5. Combined Stage 2b3 (`b128..b153 → b154` or error) -/

/-- Combined Stage 2b3 (`b128..b153`): checks `kpkLen == 1568`, runs 32 `coins_fill(4)` draws,
KEM encapsulation, `kem_ct_serialize`, `HandshakeKeys::derive`, `sendKp` keygen,
`RootKey::create_chain`, and `spqr::initial_state`, arriving at `b154` (or returning `retPost []`
via `b150` on `create_chain` or `spqr::initial_state` error). -/
theorem hs_stage2b3_kem_spqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    {dqTape : Dfrac}
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 : List (BitVec 8))
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8)))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa3 sa3 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hencOk : pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hdh1Len : dh1.length = 32) (hdh2Len : dh2.length = 32) (hdh3Len : dh3.length = 32)
    (hdh4Len : ∀ d, dh4Opt = some d → d.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : stage2b3ErrPhys pops ≤ pa3) (hsa3 : stage2b3ErrSlots pops ≤ sa3)
    (hfmt : pops.allowAllocFormat)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let secAll := secBytesOfDh dh1 dh2 dh3 dh4Opt
    let kemCoins := initKemCoins tape1
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw kemCoins
    let secretsBs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs
    let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
    let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
    let tape2 := tape1.drop 128
    let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
    let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
    let tape3 := tape2.drop 32
    (ctx ∗
      ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5744 ∗
      ptsToU64 (ab 0 + 7264#64) .full 192#64 ∗
      ptsToU64 (ab 0 + 7272#64) .full secBuf ∗
      ptsToU64 (ab 0 + 7280#64) .full (BitVec.ofNat 64 secAll.length) ∗
      ptsToUninit (ab 0 + 7288#64) 24 ∗
      ptsTo secBuf .full secAll ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secAll.length) (192 - secAll.length) ∗
      m.Block secBuf 192 ∗
      CoinsState pl dqTape np1 tape1 ∗
      ptsToUninit sretPtr 48 ∗ m.Heap pa3 sa3 ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜((∃ e, pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .error e) ∨
            (∃ sendRk sendCk err,
              pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
              spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .error err)) ∧
          pa3 - stage2b3ErrPhys pops ≤ pa' ∧ sa3 - stage2b3ErrSlots pops ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
          CoinsState pl dqTape np3 tape3 ∗ m.Heap pa' sa') -∗
        retPost []) ∗
      (∀ₛ (ctPtr ctLen : BitVec 64) (sendRk pqState : List (BitVec 8)) (sendCk : ChainKey) (pa6 sa6 : Nat),
        (⌜pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
          spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState ∧
          sendRk.length = 32 ∧
          pa3 - stage2b3OkPhys pops ≤ pa6 ∧ sa3 - stage2b3OkSlots pops ≤ sa6⌝ ∗
          ctx ∗
          ptsToUninit (ab 0) 96 ∗
          ptsToU64 (ab 0 + 96#64) .full ctPtr ∗
          ptsToU64 (ab 0 + 104#64) .full ctLen ∗
          ptsToU64 (ab 0 + 112#64) .full (ab 0 + 1032#64) ∗
          ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 736 ∗
          ChainKeyAt (ab 0 + 2256#64) .full ck ∗
          ptsToUninit (ab 0 + 2292#64) 44 ∗
          ChainKeyAt (ab 0 + 2336#64) .full sendCk ∗
          ptsToUninit (ab 0 + 2372#64) 124 ∗
          KeyPairAt (ab 0 + 2496#64) .full sendKp ∗
          ptsToUninit (ab 0 + 2560#64) 1504 ∗
          ptsToU64 (ab 0 + 4064#64) .full 0#64 ∗
          RustVecU8Own m.Block (ab 0 + 4072#64) .full pqState ∗
          ptsToUninit (ab 0 + 4096#64) 3136 ∗
          ptsTo (ab 0 + 7232#64) .full sendRk ∗
          ptsToUninit (ab 0 + 7264#64) 48 ∗
          CoinsState pl dqTape np3 tape3 ∗
          ptsToUninit sretPtr 48 ∗ m.Heap pa6 sa6) -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 154
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
           .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 7232#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 128
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64),
       .int .w64 (ab 0 + 904#64), .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 128#64)] := by
  dsimp only
  ipm enter as [hctx, hu0_120, h120, hloc, hsr, hparams, hwk, hu1520_5744, hcap192, hsecPtr, hsecLen64,
    hu7288, hsecBs, hsecRem, hsecBlk, hcoins1, hsret, hheap3, herr, hok]
  have hsecLen : (secBytesOfDh dh1 dh2 dh3 dh4Opt).length = 128 ∨ (secBytesOfDh dh1 dh2 dh3 dh4Opt).length = 160 := by
    cases hd4 : dh4Opt with
    | none => left; simp [secBytesOfDh, hdh1Len, hdh2Len, hdh3Len]
    | some d => right; have := hdh4Len d hd4; simp [secBytesOfDh, hdh1Len, hdh2Len, hdh3Len, this]
  -- Split 0..120 for b128 (store 112) and b129..b135 (u32 slots 8..96, 104)
  ipm have [hu0_8, hu8_112] consuming [hu0_120] by u_split (k := 120) (m := 8) (n := 112) rfl rfl
  ipm have [hu8_12, hu20_100] consuming [hu8_112] by u_split_ab (ab 0) 8 12 100 20
  ipm have [hu20_16, hu36_84] consuming [hu20_100] by u_split_ab (ab 0) 20 16 84 36
  ipm have [hu36_20, hu56_64] consuming [hu36_84] by u_split_ab (ab 0) 36 20 64 56
  ipm have [hu56_16, hu72_48] consuming [hu56_64] by u_split_ab (ab 0) 56 16 48 72
  ipm have [hu72_20, hu92_28] consuming [hu72_48] by u_split_ab (ab 0) 72 20 28 92
  ipm have [hu92_4, hu96_24] consuming [hu92_28] by u_split_ab (ab 0) 92 4 24 96
  ipm have [hu96_4, hu100_20] consuming [hu96_24] by u_split_ab (ab 0) 96 4 20 100
  ipm have [hu100_4, hu104_16] consuming [hu100_20] by u_split_ab (ab 0) 100 4 16 104
  ipm have [hu104_4, hu108_12] consuming [hu104_16] by u_split_ab (ab 0) 104 4 12 108
  ipm have [hu108_4, hu112_8] consuming [hu108_12] by u_split_ab (ab 0) 108 4 8 112
  -- Borrow kpkClonePtr, kpkLen=1568, kpkRaw from InitiateParams75c
  ipm have [pure hkpkP, [hkptr, hklen, hkbs], hparamsW] consuming [hparams] by
    params75c_kpk_lens m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS
  -- Step b128: check 1568 == 1568, store ab 0 + 1032 at 112 → b129
  v5_ipm_do prog_enter
  hs_step_ops
  ipm have h112 consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
  -- Split 1520..7264 for b129..b137
  ipm have [hu1520_976, hu2496_4768] consuming [hu1520_5744] by u_split_ab (ab 0) 1520 976 4768 2496
  ipm have [hu2496_1568, hu4064_3200] consuming [hu2496_4768] by u_split_ab (ab 0) 2496 1568 3200 4064
  ipm have [hu4064_1, hu4065_3199] consuming [hu4064_3200] by u_split_ab (ab 0) 4064 1 3199 4065
  ipm have [hu4065_17, hu4082_3182] consuming [hu4065_3199] by u_split_ab (ab 0) 4065 17 3182 4082
  ipm have [hu4082_6, hu4088_3176] consuming [hu4082_3182] by u_split_ab (ab 0) 4082 6 3176 4088
  ipm have [hu4088_1, hu4089_3175] consuming [hu4088_3176] by u_split_ab (ab 0) 4088 1 3175 4089
  ipm have [hu4089_6, hu4095_3169] consuming [hu4089_3175] by u_split_ab (ab 0) 4089 6 3169 4095
  ipm have [hu4095_1, hu4096_3168] consuming [hu4095_3169] by u_split_ab (ab 0) 4095 1 3168 4096
  ipm have [hu4096_1536, hu5632_1632] consuming [hu4096_3168] by u_split_ab (ab 0) 4096 1536 1632 5632
  ipm have [hu5632_4, hu5636_1628] consuming [hu5632_1632] by u_split_ab (ab 0) 5632 4 1628 5636
  -- Chain b129 → b130 → b131 → b132 → b133 → b134 → b135 → b136
  ipm goal apply by hs_blk129_coins E hab retPost tailPost sretPtr kpkClonePtr np1 (dqTape := dqTape)
    bundle.kyberPreKeyPublicRaw tape1 hkpkLen hkpkP.2
  ipm goal split left [hkptr]; · ipm frame
  ipm goal split left [hkbs]; · ipm frame
  ipm goal split left [hu2496_1568]; · ipm frame
  ipm goal split left [hu92_4]; · ipm frame
  ipm goal split left [hu96_4]; · ipm frame
  ipm goal split left [hu104_4]; · ipm frame
  ipm goal split left [hu5632_4]; · ipm frame
  ipm goal split left [hcoins1]; · ipm frame
  ipm intro [hkptr', hkbs', hk2496, h104, h96, h92, hd3, hcoins4]
  ipm have hparams' consuming [hparamsW, hkptr', hklen, hkbs'] by sepImp_mp _ _
  ipm goal apply by hs_blk130_coins E hab retPost tailPost sretPtr np1 (dqTape := dqTape) tape1
  ipm goal split left [hu72_20]; · ipm frame
  ipm goal split left [hd3]; · ipm frame
  ipm goal split left [hcoins4]; · ipm frame
  ipm intro [h88, h84, h80, h76, h72, hu5632_8, hcoins8]
  ipm goal apply by hs_blk131_coins E hab retPost tailPost sretPtr np1 (dqTape := dqTape) tape1
  ipm goal split left [hu56_16]; · ipm frame
  ipm goal split left [hu5632_8]; · ipm frame
  ipm goal split left [hcoins8]; · ipm frame
  ipm intro [h68, h64, h60, h56, hd12, hcoins13]
  ipm goal apply by hs_blk132_coins E hab retPost tailPost sretPtr np1 (dqTape := dqTape) tape1
  ipm goal split left [hu36_20]; · ipm frame
  ipm goal split left [hd12]; · ipm frame
  ipm goal split left [hcoins13]; · ipm frame
  ipm intro [h52, h48, h44, h40, h36, hd17, hcoins18]
  ipm goal apply by hs_blk133_coins E hab retPost tailPost sretPtr np1 (dqTape := dqTape) tape1
  ipm goal split left [hu20_16]; · ipm frame
  ipm goal split left [hd17]; · ipm frame
  ipm goal split left [hcoins18]; · ipm frame
  ipm intro [h32, h28, h24, h20, hd21, hcoins22]
  ipm goal apply by hs_blk134_coins E hab retPost tailPost sretPtr np1 (dqTape := dqTape) tape1
  ipm goal split left [hu8_12]; · ipm frame
  ipm goal split left [hd21]; · ipm frame
  ipm goal split left [hcoins22]; · ipm frame
  ipm intro [h16, h12, h8, hd26, hcoins27]
  ipm goal apply by hs_blk135_coins E hab retPost tailPost sretPtr np1 (dqTape := dqTape) tape1
  ipm goal split left [h104]; · ipm frame
  ipm goal split left [hu4064_1]; · ipm frame
  ipm goal split left [hu4088_1]; · ipm frame
  ipm goal split left [hd26]; · ipm frame
  ipm goal split left [hcoins27]; · ipm frame
  ipm intro [h104', b0, b24, hd31, hcoins32]
  ipm goal apply by hs_blk136_pack retPost tailPost sretPtr tape1
  ipm goal split left [h96]; · ipm frame
  ipm goal split left [h92]; · ipm frame
  ipm goal split left [h88]; · ipm frame
  ipm goal split left [h84]; · ipm frame
  ipm goal split left [h80]; · ipm frame
  ipm goal split left [h76]; · ipm frame
  ipm goal split left [h72]; · ipm frame
  ipm goal split left [h68]; · ipm frame
  ipm goal split left [h64]; · ipm frame
  ipm goal split left [h60]; · ipm frame
  ipm goal split left [h56]; · ipm frame
  ipm goal split left [h52]; · ipm frame
  ipm goal split left [h48]; · ipm frame
  ipm goal split left [h44]; · ipm frame
  ipm goal split left [h40]; · ipm frame
  ipm goal split left [h36]; · ipm frame
  ipm goal split left [h32]; · ipm frame
  ipm goal split left [h28]; · ipm frame
  ipm goal split left [hu4065_17]; · ipm frame
  ipm goal split left [hu4089_6]; · ipm frame
  ipm intro [h96', h92', h88', h84', h80', h76', h72', h68', h64', h60', h56', h52', h48', h44', h40', h36', h32', h28',
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b25, b26, b27, b28, b29, b30]
  -- 2. b137..b139: kyber_encaps + kem_ct_serialize → b140
  have ⟨hctLen, hssLen⟩ := E.hproto.encaps_len bundle.kyberPreKeyPublicRaw (initKemCoins tape1) hkpkLen (initKemCoins_length tape1)
  set ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  set ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  ipm goal apply by
    hs_blk137_to_140_kem E hab retPost tailPost sretPtr bundle.kyberPreKeyPublicRaw tape1
      (secBytesOfDh dh1 dh2 dh3 dh4Opt) (pa3 := pa3) (sa3 := sa3) hkpkLen hencOk hsecLen
      (by unfold stage2b3ErrPhys at hpa3; omega) (by unfold stage2b3ErrSlots at hsa3; omega)
  ipm goal split left [h24]; · ipm frame
  ipm goal split left [h20]; · ipm frame
  ipm goal split left [h16]; · ipm frame
  ipm goal split left [h12]; · ipm frame
  ipm goal split left [h8]; · ipm frame
  ipm goal split left [hd31]; · ipm frame
  ipm goal split left [h96']; · ipm frame
  ipm goal split left [hu100_4]; · ipm frame
  ipm goal split left [h104']; · ipm frame
  ipm goal split left [hu108_4]; · ipm frame
  ipm goal split left [hk2496]; · ipm frame
  ipm goal split left [b0]; · ipm frame
  ipm goal split left [b1]; · ipm frame
  ipm goal split left [b2]; · ipm frame
  ipm goal split left [b3]; · ipm frame
  ipm goal split left [b4]; · ipm frame
  ipm goal split left [b5]; · ipm frame
  ipm goal split left [b6]; · ipm frame
  ipm goal split left [b7]; · ipm frame
  ipm goal split left [b8]; · ipm frame
  ipm goal split left [b9]; · ipm frame
  ipm goal split left [b10]; · ipm frame
  ipm goal split left [b11]; · ipm frame
  ipm goal split left [b12]; · ipm frame
  ipm goal split left [b13]; · ipm frame
  ipm goal split left [b14]; · ipm frame
  ipm goal split left [b15]; · ipm frame
  ipm goal split left [b16]; · ipm frame
  ipm goal split left [b17]; · ipm frame
  ipm goal split left [hu4082_6]; · ipm frame
  ipm goal split left [b24]; · ipm frame
  ipm goal split left [b25]; · ipm frame
  ipm goal split left [b26]; · ipm frame
  ipm goal split left [b27]; · ipm frame
  ipm goal split left [b28]; · ipm frame
  ipm goal split left [b29]; · ipm frame
  ipm goal split left [b30]; · ipm frame
  ipm goal split left [hu4095_1]; · ipm frame
  ipm goal split left [hu4096_1536]; · ipm frame
  ipm goal split left [hu5636_1628]; · ipm frame
  ipm goal split left [hcap192]; · ipm frame
  ipm goal split left [hsecLen64]; · ipm frame
  ipm goal split left [hheap3]; · ipm frame
  ipm intro ssPtr; ipm intro ctPtr; ipm intro ctLen; ipm intro pa4; ipm intro sa4
  ipm intro [pure hP4, hu8_20, hctPtr, hctLenS, hboxCt, hss0, hss16, hssBlk, hu2496_4768, hcap192', hsecLen64', hheap4]
  -- 3. Reclaim u32 slots 28..92 at load-headed b140 → hu0_96 : ptsToUninit (ab 0) 96
  have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 140
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 ssPtr,
       .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
       .int .w64 192#64, .int .w64 (BitVec.ofNat 64 (secBytesOfDh dh1 dh2 dh3 dh4Opt).length)]) :=
    hs_wpBlock_elimBupd_of_pures_load
      [(.const .w64 18446744073709551576#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)
  ipm update u28 consuming [h28'] by u_reclaim4 _ _
  ipm update u32 consuming [h32'] by u_reclaim4 _ _
  ipm update u36 consuming [h36'] by u_reclaim4 _ _
  ipm update u40 consuming [h40'] by u_reclaim4 _ _
  ipm update u44 consuming [h44'] by u_reclaim4 _ _
  ipm update u48 consuming [h48'] by u_reclaim4 _ _
  ipm update u52 consuming [h52'] by u_reclaim4 _ _
  ipm update u56 consuming [h56'] by u_reclaim4 _ _
  ipm update u60 consuming [h60'] by u_reclaim4 _ _
  ipm update u64 consuming [h64'] by u_reclaim4 _ _
  ipm update u68 consuming [h68'] by u_reclaim4 _ _
  ipm update u72 consuming [h72'] by u_reclaim4 _ _
  ipm update u76 consuming [h76'] by u_reclaim4 _ _
  ipm update u80 consuming [h80'] by u_reclaim4 _ _
  ipm update u84 consuming [h84'] by u_reclaim4 _ _
  ipm update u88 consuming [h88'] by u_reclaim4 _ _
  ipm update u92 consuming [h92'] by u_reclaim4 _ _
  ipm have r0 consuming [hu0_8, hu8_20] by u_merge (k := 28) (m := 8) (n := 20) rfl rfl
  ipm have r1 consuming [r0, u28] by u_merge (k := 32) (m := 28) (n := 4) rfl rfl
  ipm have r2 consuming [r1, u32] by u_merge (k := 36) (m := 32) (n := 4) rfl rfl
  ipm have r3 consuming [r2, u36] by u_merge (k := 40) (m := 36) (n := 4) rfl rfl
  ipm have r4 consuming [r3, u40] by u_merge (k := 44) (m := 40) (n := 4) rfl rfl
  ipm have r5 consuming [r4, u44] by u_merge (k := 48) (m := 44) (n := 4) rfl rfl
  ipm have r6 consuming [r5, u48] by u_merge (k := 52) (m := 48) (n := 4) rfl rfl
  ipm have r7 consuming [r6, u52] by u_merge (k := 56) (m := 52) (n := 4) rfl rfl
  ipm have r8 consuming [r7, u56] by u_merge (k := 60) (m := 56) (n := 4) rfl rfl
  ipm have r9 consuming [r8, u60] by u_merge (k := 64) (m := 60) (n := 4) rfl rfl
  ipm have r10 consuming [r9, u64] by u_merge (k := 68) (m := 64) (n := 4) rfl rfl
  ipm have r11 consuming [r10, u68] by u_merge (k := 72) (m := 68) (n := 4) rfl rfl
  ipm have r12 consuming [r11, u72] by u_merge (k := 76) (m := 72) (n := 4) rfl rfl
  ipm have r13 consuming [r12, u76] by u_merge (k := 80) (m := 76) (n := 4) rfl rfl
  ipm have r14 consuming [r13, u80] by u_merge (k := 84) (m := 80) (n := 4) rfl rfl
  ipm have r15 consuming [r14, u84] by u_merge (k := 88) (m := 84) (n := 4) rfl rfl
  ipm have r16 consuming [r15, u88] by u_merge (k := 92) (m := 88) (n := 4) rfl rfl
  ipm have hu0_96 consuming [r16, u92] by u_merge (k := 96) (m := 92) (n := 4) rfl rfl
  -- 4. b140..b141: append ssBs + HandshakeKeys::derive + dealloc(secBuf) → b142
  ipm have [hu1520_672, hu2192] consuming [hu1520_976] by u_split_ab (ab 0) 1520 672 304 2192
  ipm have [hu2192_160, hu2352] consuming [hu2192] by u_split_ab (ab 0) 2192 160 144 2352
  ipm have [hu2352_100, hu2452_44] consuming [hu2352] by u_split_ab (ab 0) 2352 100 44 2452
  ipm goal apply by
    hs_blk140_to_142_derive E hab retPost tailPost sretPtr secBuf ssPtr
      (secBytesOfDh dh1 dh2 dh3 dh4Opt) ssBs (pa4 := pa4) (sa4 := sa4) hsecLen hssLen hsecNe hsecBnd hP4.1
  ipm goal split left [hsecPtr]; · ipm frame
  ipm goal split left [hsecBs]; · ipm frame
  ipm goal split left [hsecRem]; · ipm frame
  ipm goal split left [hsecBlk]; · ipm frame
  ipm goal split left [hss0]; · ipm frame
  ipm goal split left [hss16]; · ipm frame
  ipm goal split left [hssBlk]; · ipm frame
  ipm goal split left [hu2352_100]; · ipm frame
  ipm goal split left [hheap4]; · ipm frame
  ipm intro [hsecPtr', hkeys, hheap4']
  -- 5. Reclaim 7264..7288 at load-headed b142 → hu5704_1608 : ptsToUninit (ab 0 + 5704) 1608
  have : AtomSep.IPM.ElimBupd (hsWpBlock pl ctx m pops sops ab retPost tailPost 142
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64)]) :=
    hs_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 2224, []), (.allocaAddr 0 2408, [])] .w64 0 _ (by rfl) (by rfl)
  ipm update u7264 consuming [hcap192'] by u_reclaim8 _ _
  ipm update u7272 consuming [hsecPtr'] by u_reclaim8 _ _
  ipm update u7280 consuming [hsecLen64'] by u_reclaim8 _ _
  ipm have m7264_a consuming [u7264, u7272] by u_merge_ab (ab 0) 7264 8 8 7272
  ipm have m7264_b consuming [m7264_a, u7280] by u_merge_ab (ab 0) 7264 16 8 7280
  ipm have hu7264_48 consuming [m7264_b, hu7288] by u_merge_ab (ab 0) 7264 24 24 7288
  ipm have [hu2496_3136, hu5632] consuming [hu2496_4768] by u_split_ab (ab 0) 2496 3136 1632 5632
  ipm have [hu5632_32, hu5664_1600] consuming [hu5632] by u_split_ab (ab 0) 5632 32 1600 5664
  ipm have hu5664_1648 consuming [hu5664_1600, hu7264_48] by u_merge_ab (ab 0) 5664 1600 48 7264
  -- 6. b142: shuffle HandshakeKeysAt + coins_fill(32) → b143
  rcases hP4 with ⟨hssNe, hssBnd, hpa4, hsa4⟩
  set rk := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)).1
  set ck := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)).2.1
  set pqrKey := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)).2.2
  have hsecEq : secBytesOfDh dh1 dh2 dh3 dh4Opt ++ ssBs = initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs := by
    dsimp only [secBytesOfDh, initBuildSecrets]; cases dh4Opt <;> simp [List.append_assoc]
  ipm have hkeys' consuming [hkeys] by
    Entails.of_eq (show (match pops.deriveKeys (secBytesOfDh dh1 dh2 dh3 dh4Opt ++ ssBs) with
        | (rk, ck, pqrKey) => HandshakeKeysAt (ab 0 + 2352#64) .full rk ck pqrKey) =
      HandshakeKeysAt (ab 0 + 2352#64) .full rk ck pqrKey by
      rw [hsecEq])
  ipm have hcoins32' consuming [hcoins32] by
    Entails.of_eq (show CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) =
        CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) from rfl)
  ipm goal apply by hs_blk142_to_143 E hab retPost tailPost sretPtr (np1 + BitVec.ofNat 64 (min tape1.length 128))
    (dqTape := dqTape) rk pqrKey (tape1.drop 128) ck
  ipm goal split left [hu2192_160]; · ipm frame
  ipm goal split left [hkeys']; · ipm frame
  ipm goal split left [hu5632_32]; · ipm frame
  ipm goal split left [hcoins32']; · ipm frame
  ipm intro [pure hkpLen, hu2192_32, hrk, hck, hu2292_12, hpqr, hu2336_116, h5632_32, hcoins3]
  ipm have hu1520_704 consuming [hu1520_672, hu2192_32] by u_merge_ab (ab 0) 1520 672 32 2192
  ipm have hu2336_160 consuming [hu2336_116, hu2452_44] by u_merge_ab (ab 0) 2336 116 44 2452
  ipm have hu2336_3296 consuming [hu2336_160, hu2496_3136] by u_merge_ab (ab 0) 2336 160 3136 2496
  -- 7. b143..b144: sendKp keygen + RootKey::create_chain → b147 (or b150 error cleanup)
  ipm goal apply by
    hs_blk143_sendkp_cc E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ctPtr ctLen ourIk ourIdSk baseKp bundle selfS prev curr ctBs rk pqrKey (tape1.drop 128) ck
      (pa4 := pa4) (sa4 := sa4) hsret48 hkpkLen hctLen hkpLen.1 hkpLen.2
      (by unfold stage2b3ErrPhys at hpa3; omega) (by unfold stage2b3ErrSlots at hsa3; omega)
  ipm goal split left [hctx]; · ipm frame
  ipm goal split left [hu0_96]; · ipm frame
  ipm goal split left [hctPtr]; · ipm frame
  ipm goal split left [hctLenS]; · ipm frame
  ipm goal split left [h112]; · ipm frame
  ipm goal split left [h120]; · ipm frame
  ipm goal split left [hboxCt]; · ipm frame
  ipm goal split left [hloc]; · ipm frame
  ipm goal split left [hsr]; · ipm frame
  ipm goal split left [hparams']; · ipm frame
  ipm goal split left [hwk]; · ipm frame
  ipm goal split left [hu1520_704]; · ipm frame
  ipm goal split left [hrk]; · ipm frame
  ipm goal split left [hck]; · ipm frame
  ipm goal split left [hu2292_12]; · ipm frame
  ipm goal split left [hpqr]; · ipm frame
  ipm goal split left [hu2336_3296]; · ipm frame
  ipm goal split left [h5632_32]; · ipm frame
  ipm goal split left [hu5664_1648]; · ipm frame
  ipm goal split left [hsret]; · ipm frame
  ipm goal split left [hheap4']; · ipm frame
  cases hcc : pops.createChainEval rk bundle.signedPreKeyPublic
      (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length _ _)).privateKey with
  | error ccErr =>
    ipm ctx clear [hok]
    ipm intro pa5; ipm intro sa5; ipm intro [pure hErrCC, hctxE, hu7312, hres, hheapEnd]
    rcases hErrCC with ⟨hpa5, hsa5⟩
    ipm have herr' consuming [herr] by sepForall2_elim pa5 sa5
    ipm goal apply hyp herr'
    ipm goal split left []
    · ipm goal pure
      refine ⟨Or.inl ⟨ccErr, rfl⟩, ?_, ?_⟩
      · unfold stage2b3ErrPhys; omega
      · unfold stage2b3ErrSlots; omega
    ipm frame
  | ok pair =>
    rcases pair with ⟨sendRk, sendCk⟩
    -- 8. b147..b149: spqr_chain_params + spqr::initial_state → b154 (or b149→b150 error cleanup)
    ipm intro pa5; ipm intro sa5
    ipm intro [pure hOkCC, hctx', hu0_96', hctPtr', hctLenS', h112', h120', hboxCt', hloc', hsr', hparams'', hwk',
      hu1520_736, hck', hu2292_12', hpqr', hu2336_160', hsendKp, hu2560_3072, htag0, hsrk, hsck, hu5704_1608', hsret', hheap5]
    rcases hOkCC with ⟨hsrk32, hpa5, hsa5⟩
    ipm goal apply by
      hs_blk147_to_154_spqr E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
        ctPtr ctLen ourIk ourIdSk baseKp (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length _ _))
        bundle selfS prev curr ctBs pqrKey sendRk ck sendCk (pa5 := pa5) (sa5 := sa5)
        hsret48 hkpkLen hctLen hkpLen.2 hsrk32
        (by unfold stage2b3ErrPhys at hpa3; omega) (by unfold stage2b3ErrSlots at hsa3; omega) hfmt
    ipm goal split left [hctx']; · ipm frame
    ipm goal split left [hu0_96']; · ipm frame
    ipm goal split left [hctPtr']; · ipm frame
    ipm goal split left [hctLenS']; · ipm frame
    ipm goal split left [h112']; · ipm frame
    ipm goal split left [h120']; · ipm frame
    ipm goal split left [hboxCt']; · ipm frame
    ipm goal split left [hloc']; · ipm frame
    ipm goal split left [hsr']; · ipm frame
    ipm goal split left [hparams'']; · ipm frame
    ipm goal split left [hwk']; · ipm frame
    ipm goal split left [hu1520_736]; · ipm frame
    ipm goal split left [hck']; · ipm frame
    ipm goal split left [hu2292_12']; · ipm frame
    ipm goal split left [hpqr']; · ipm frame
    ipm goal split left [hu2336_160']; · ipm frame
    ipm goal split left [hsendKp]; · ipm frame
    ipm goal split left [hu2560_3072]; · ipm frame
    ipm goal split left [htag0]; · ipm frame
    ipm goal split left [hsrk]; · ipm frame
    ipm goal split left [hsck]; · ipm frame
    ipm goal split left [hu5704_1608']; · ipm frame
    ipm goal split left [hsret']; · ipm frame
    ipm goal split left [hheap5]; · ipm frame
    cases hspqr : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) with
    | error spqrErr =>
      ipm ctx clear [hok]
      ipm intro pa7; ipm intro sa7; ipm intro [pure hErrSpqr, hctxE, hu7312, hres, hheapEnd]
      rcases hErrSpqr with ⟨hpa7, hsa7⟩
      ipm have herr' consuming [herr] by sepForall2_elim pa7 sa7
      ipm goal apply hyp herr'
      ipm goal split left []
      · ipm goal pure
        refine ⟨Or.inr ⟨sendRk, sendCk, spqrErr, rfl, rfl⟩, ?_, ?_⟩
        · unfold stage2b3ErrPhys; omega
        · unfold stage2b3ErrSlots; omega
      ipm frame
    | ok pqState =>
      ipm ctx clear [herr]
      ipm intro pa6; ipm intro sa6
      ipm intro [pure hOkSpqr, hctx'', hu0_96'', hctPtr'', hctLenS'', h112'', h120'', hboxCt'', hloc'', hsr'', hparams''', hwk'',
        hu1520_736', hck'', hu2292_44, hsendCk, hu2372_124, hsendKp', hu2560_1504, htag0_64, hpqVec, hu4096_3136,
        hsendRk, hu7264_48', hsret'', hheap6]
      rcases hOkSpqr with ⟨hpa6, hsa6⟩
      ipm have hok1 consuming [hok] by sepForall1_elim ctPtr
      ipm have hok2 consuming [hok1] by sepForall1_elim ctLen
      ipm have hok3 consuming [hok2] by sepForall1_elim sendRk
      ipm have hok4 consuming [hok3] by sepForall1_elim pqState
      ipm have hok5 consuming [hok4] by sepForall1_elim sendCk
      ipm have hok' consuming [hok5] by sepForall2_elim pa6 sa6
      ipm goal apply hyp hok'
      ipm goal split left []
      · ipm goal pure
        refine ⟨rfl, rfl, hsrk32, ?_, ?_⟩
        · unfold stage2b3OkPhys; omega
        · unfold stage2b3OkSlots; omega
      ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3
