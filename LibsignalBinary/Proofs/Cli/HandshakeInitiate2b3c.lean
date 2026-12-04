/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 3c1–3c2 (`+0x109c..+0x118c`) (`Cli.HandshakeInitiate2b3c`)

Proves byte-slice/SPQR helpers, `HandshakeKeysAt` rearrangement, `sendKp` ephemeral keypair
generation, and `RootKey::create_chain` (`+0x109c..+0x118c`) for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left
  sepImp sepImp_intro ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData HandshakeKeysAt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  CreateChainResultOwn SpqrErrorOwn SpqrParamsOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initSpqrParams
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  hrm_coins_fill_uninit_drop_ok clampScalar_toList_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_clean_ctx)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (
  drop_min_length_eq clampScalarBytes_split32 InitiateParams75c
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a (mk_lens reaches_mono_pre')

attribute [local simp]
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

/-! ## 1. Byte-Slice Splitters, `InitiateParams75c` Lenses, & `CreateChain` / `Spqr` Helpers -/

theorem reaches_forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (n : Nat) {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := bs) p n hlen hperm hk

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (v : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 p .full v ∗ R) (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := leBytes32 v) p 4 rfl hperm hk

theorem split32_8_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hl, split_ptsTo_word128 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 16).drop 8).length = 0),
    Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split32_16_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 16).length = 0),
    Carbon.ptsTo_nil, sepConj_emp]

theorem split24_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 8) hl, split_ptsTo_word64 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 8).length = 0),
    Carbon.ptsTo_nil, sepConj_emp]

theorem split24_3x64 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word64 p (n := 16) hl, split_ptsTo_word64 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 8).drop 8).length = 0),
    Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem pack_leBytes64_3 {bs : List (BitVec 8)} (hl : bs.length = 24) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++
      leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs := by
  have e0 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have e1 : leBytes64 (word64OfBytesLE (bs.drop 8) 0) = (bs.drop 8).take 8 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [hl])
  have e2 : leBytes64 (word64OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 16) (off := 0) (by simp [hl]),
      List.drop_zero, List.take_of_length_le (by simp [hl])]
  rw [e0, e1, e2]
  have t1 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
    simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 8)
  rw [List.append_assoc, t1, List.take_append_drop]

theorem params75c_spk408_selfS_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) ∗
      ((PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗
          ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8)) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold InitiateParams75c; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

theorem pack64_lo32 (a b : BitVec 32) :
    (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)).truncate 32 = a := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

theorem pack64_hi32 (a b : BitVec 32) :
    ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = b := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp
  | _ + 32, hi => omega

theorem leBytes64_pack32 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have hb : ∀ (k : Nat), k < 4 →
      ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (8 * k)).truncate 8 =
        (a >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth]
    match k, hk, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _ => simp
  have hc : ∀ (k : Nat), k < 4 →
      ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (32 + 8 * k)).truncate 8 =
        (b >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth]
    match k, hk, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _ => simp
  unfold leBytes64 leBytes32
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  have h4 := hc 0 (by decide); have h5 := hc 1 (by decide)
  have h6 := hc 2 (by decide); have h7 := hc 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.ushiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2
    (congrArg₂ List.cons h3 (congrArg₂ List.cons h4 (congrArg₂ List.cons h5
      (congrArg₂ List.cons h6 (congrArg₂ List.cons h7 rfl)))))))

theorem split_createChain_ok (sret dstRk dstCk : BitVec 64)
    {sendRk : List (BitVec 8)} (sendCk : ChainKey)
    (hrk32 : sendRk.length = 32) (hdstCk : dstCk.toNat + 36 ≤ 2 ^ 64) :
    ∃ (w0 w28 ck0 : BitVec 32) (x20 : BitVec 64) (q4 ck4 qTail : BitVec 128),
      ((ptsTo (sret + 4#64) .full sendRk ∗ ChainKeyAt (sret + 0x24#64) .full sendCk) ⊢
        ptsToU32 (sret + 4#64) .full w0 ∗
        ptsToU128 (sret + 8#64) .full q4 ∗
        ptsToU64 (sret + 0x18#64) .full x20 ∗
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
        ptsToU128 (sret + 0x28#64) .full ck4 ∗
        ptsToU128 (sret + 0x38#64) .full qTail) ∧
      ((ptsTo dstRk .full (leBytes32 w0) ∗ ptsTo (dstRk + 4#64) .full (leBytes128 q4) ∗
          ptsTo (dstRk + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (dstRk + 0x1c#64) .full (leBytes32 w28)) ⊢
        ptsTo dstRk .full sendRk) ∧
      ((ptsTo dstCk .full (leBytes32 ck0) ∗ ptsTo (dstCk + 4#64) .full (leBytes128 ck4) ∗
          ptsTo (dstCk + 0x14#64) .full (leBytes128 qTail)) ⊢
        ChainKeyAt dstCk .full sendCk) := by
  let ckBs := keyToBytes32 sendCk.key
  have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  let w0 := word32OfBytesLE sendRk 0
  let q4 := word128OfBytesLE (sendRk.drop 4) 0
  let x20 := word64OfBytesLE (sendRk.drop 20) 0
  let w28 := word32OfBytesLE (sendRk.drop 28) 0
  let ck0 := word32OfBytesLE ckBs 0
  let ck4 := word128OfBytesLE (ckBs.drop 4) 0
  let qTail := word128OfBytesLE (ckBs.drop 20 ++ leBytes32 sendCk.index) 0
  have ew0 : leBytes32 w0 = sendRk.take 4 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes32_word32OfBytesLE (xs := sendRk) (off := 0) (by omega)
  have eq4 : leBytes128 q4 = (sendRk.drop 4).take 16 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes128_word128OfBytesLE (xs := sendRk.drop 4) (off := 0) (by simp [hrk32])
  have ex20 : leBytes64 x20 = (sendRk.drop 20).take 8 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes64_word64OfBytesLE (xs := sendRk.drop 20) (off := 0) (by simp [hrk32])
  have ew28 : leBytes32 w28 = sendRk.drop 28 := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := sendRk.drop 28) (off := 0) (by simp [hrk32]),
      List.drop_zero, List.take_of_length_le (by simp [hrk32])]
  have hrk_eq : leBytes32 w0 ++ (leBytes128 q4 ++ (leBytes64 x20 ++ leBytes32 w28)) = sendRk := by
    rw [ew0, eq4, ex20, ew28]
    have t2 : (sendRk.drop 20).take 8 ++ sendRk.drop 28 = sendRk.drop 20 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (sendRk.drop 20)
    have t1 : (sendRk.drop 4).take 16 ++ sendRk.drop 20 = sendRk.drop 4 := by
      simpa [List.drop_drop] using List.take_append_drop 16 (sendRk.drop 4)
    rw [t2, t1, List.take_append_drop]
  have eck0 : leBytes32 ck0 = ckBs.take 4 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes32_word32OfBytesLE (xs := ckBs) (off := 0) (by omega)
  have eck4 : leBytes128 ck4 = (ckBs.drop 4).take 16 := by
    simpa only [List.drop_zero] using Carbon.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 4) (off := 0) (by simp [hck32])
  have eqTail : leBytes128 qTail = ckBs.drop 20 ++ leBytes32 sendCk.index := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 20 ++ leBytes32 sendCk.index) (off := 0) (by simp [hck32]),
      List.drop_zero, List.take_of_length_le (by simp [hck32])]
  have hck_eq : leBytes32 ck0 ++ (leBytes128 ck4 ++ ckBs.drop 20) = ckBs := by
    rw [eck0, eck4]
    have t1 : (ckBs.drop 4).take 16 ++ ckBs.drop 20 = ckBs.drop 4 := by
      simpa [List.drop_drop] using List.take_append_drop 16 (ckBs.drop 4)
    rw [t1, List.take_append_drop]
  have hrk_pts : ∀ p : BitVec 64, ptsTo p .full sendRk =
      (ptsTo p .full (leBytes32 w0) ∗ ptsTo (p + 4#64) .full (leBytes128 q4) ∗
        ptsTo (p + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (p + 0x1c#64) .full (leBytes32 w28)) := fun p => by
    conv_lhs => rw [← hrk_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 w0) (by simp),
      show BitVec.ofNat 64 (leBytes32 w0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 q4) (by simp),
      show BitVec.ofNat 64 (leBytes128 q4).length = 16#64 from rfl,
      ptsTo_append (addr := (p + 4#64) + 16#64) (bs1 := leBytes64 x20) (by simp),
      show BitVec.ofNat 64 (leBytes64 x20).length = 8#64 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_pts : ∀ p : BitVec 64, (ptsTo p .full ckBs ∗ ptsToU32 (p + 0x20#64) .full sendCk.index) =
      (ptsTo p .full (leBytes32 ck0) ∗ ptsTo (p + 4#64) .full (leBytes128 ck4) ∗
        ptsTo (p + 0x14#64) .full (leBytes128 qTail)) := fun p => by
    dsimp only [ptsToU32]
    conv_lhs => rw [← hck_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 ck0) (by simp [hck32]),
      show BitVec.ofNat 64 (leBytes32 ck0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 ck4) (by simp [hck32]),
      show BitVec.ofNat 64 (leBytes128 ck4).length = 16#64 from rfl,
      eqTail, ptsTo_append (addr := p + 0x14#64) (bs1 := ckBs.drop 20) (bs2 := leBytes32 sendCk.index) (by simp [hck32]),
      show BitVec.ofNat 64 (ckBs.drop 20).length = 12#64 by simp [hck32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine ⟨w0, w28, ck0, x20, q4, ck4, qTail, ?_, ?_, ?_⟩
  · dsimp only [ChainKeyAt]
    rw [show (ptsTo (sret + 4#64) .full sendRk ∗ (⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
          ptsTo (sret + 0x24#64) .full ckBs ∗ ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index)) =
        (⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ (ptsTo (sret + 4#64) .full sendRk ∗
          (ptsTo (sret + 0x24#64) .full ckBs ∗ ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index))) by sep_perm]
    refine pure_sepConj_elim_left fun _ => ?_
    rw [hrk_pts (sret + 4#64), hck_pts (sret + 0x24#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hstrad : (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) =
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) := by
      dsimp only [ptsToU64]; rw [leBytes64_pack32,
        ptsTo_append (addr := sret + 0x20#64) (bs1 := leBytes32 w28) (bs2 := leBytes32 ck0) (by simp),
        show BitVec.ofNat 64 (leBytes32 w28).length = 4#64 from rfl,
        show (sret + 0x20#64) + 4#64 = sret + 0x24#64 by bv_omega]
    dsimp only [ptsToU32, ptsToU64, ptsToU128]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗
        ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) ∗ _) ?_
    dsimp only [ptsToU64] at hstrad; rw [hstrad]; sep_perm
  · rw [hrk_pts dstRk]; sep_perm
  · dsimp only [ChainKeyAt]; rw [pure_eq_emp hdstCk, emp_sepConj, hck_pts dstCk]; sep_perm

theorem reaches_open_spqrErrorOwn {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {P R : SepProp} (err : Error) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ errBs : List (BitVec 8), errBs.length = 24 →
      Reaches onExit pc (ptsTo ptr .full errBs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [SpqrErrorOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun errBs => ?_
  simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hmatch⟩ => ?_
  have hl24 : errBs.length = 24 := hmatch.1
  cases err <;> dsimp only
  case invalidParams msg =>
    have hcomm : ∀ (A B C : SepProp), A ∗ B ∗ C = B ∗ (A ∗ C) := by intros; sep_perm
    rw [hcomm, sepExists_sepConj_left]
    refine Reaches.exists_left fun sPtr => ?_
    simp only [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
    exact Reaches.mono_pre (by sep_cancel) (hk errBs hl24)
  all_goals
    rw [emp_sepConj]; exact hk errBs hl24

theorem fold_spqrParamsOwn (p authPtr : BitVec 64) {pqrKey pad4 : List (BitVec 8)}
    (selfS : Bool) (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad4.length = 4)
    (hauth_ne : authPtr ≠ 0#64) (hpqr32 : pqrKey.length = 32) (hauth_bnd : authPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 authPtr) ∗
      ptsTo (p + 8#64) .full (leBytes64 32#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes32 (if selfS then 0xffffffff#32 else 25000#32)) ∗
      ptsTo (p + 0x14#64) .full (leBytes32 2000#32) ∗
      ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) ∗
      ptsTo (p + 0x20#64) .full (leBytes32 1#32) ∗
      ptsTo (p + 0x24#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
      SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) := by
  have hd0 : ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) =
      (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 1#32) := by
    dsimp only [ptsToU32]
    have ha := ptsTo_append (addr := p + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 1#32) (by decide)
    rw [show leBytes32 0#32 ++ leBytes32 1#32 = leBytes64 0x0000000100000000#64 from rfl,
      show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl,
      show (p + 0x18#64) + 4#64 = p + 0x1c#64 by bv_omega] at ha
    exact ha
  rw [hd0]; unfold SpqrParamsOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  dsimp only [initSpqrParams]
  have hl63 : pqrKey.length < 2 ^ 63 := by omega
  have hbnd' : authPtr.toNat + pqrKey.length ≤ 2 ^ 64 := by omega
  rw [pure_eq_emp ⟨hp, hpad, hauth_ne, hl63, hbnd'⟩, emp_sepConj,
    show BitVec.ofNat 64 pqrKey.length = 32#64 by simp [hpqr32]]
  dsimp only [ptsToU64, ptsToU32,
    CryptoVerification.LibsignalSpqrV1.Direction.toI32,
    CryptoVerification.LibsignalSpqrV1.Version.toI32]
  sep_perm

theorem reaches_forget_spqrParams {onExit : ProcessOutcome → Prop} {pc p authPtr : BitVec 64}
    {P R : SepProp} {pqrKey : List (BitVec 8)} (selfS : Bool) (hpqr32 : pqrKey.length = 32)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x28 ∗ ptsToUninit authPtr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [SpqrParamsOwn]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨hp, hl4, _, _, _⟩ => ?_
  have _ := hp
  refine reaches_forget_u64 p _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (p + 0x10#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (p + 0x14#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (p + 0x18#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (p + 0x1c#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_at (p + 0x24#64) 4 (by sep_frame; exact Entails.rfl) hl4 ?_
  refine reaches_forget_ptsTo_at authPtr 32 (by dsimp only [initSpqrParams]; sep_frame; exact Entails.rfl) hpqr32 ?_
  have hm : ptsToUninit p 0x28 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 4 ∗
        ptsToUninit (p + 0x14#64) 4 ∗ ptsToUninit (p + 0x18#64) 4 ∗ ptsToUninit (p + 0x1c#64) 4 ∗
        ptsToUninit (p + 0x20#64) 4 ∗ ptsToUninit (p + 0x24#64) 4) := by
    rw [ptsToUninit_add (m := 8) (n := 0x20) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (p + 8#64) + 8#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := ((p + 8#64) + 8#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((p + 8#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := ((((p + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 8) (by decide),
      ptsToUninit_add (addr := (((((p + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by rw [hm]; sep_perm) hk

/-! ## 2. Stage 3c1 (`+0x109c..+0x1114`): Rearrange `HandshakeKeysAt` & Draw `sendDraw` (`32` B) -/

private theorem rearrange_prep_entails (spF : BitVec 64) {rk pqrKey : List (BitVec 8)} (ck : ChainKey)
    (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32) (hck32 : (keyToBytes32 ck.key).length = 32) :
    (ptsToUninit (spF + 0x5f0#64) 0x340 ∗
      ptsTo (spF + 0x930#64) .full rk ∗ ptsTo (spF + 0x950#64) .full pqrKey ∗
      ptsTo (spF + 0x970#64) .full (keyToBytes32 ck.key) ∗ ptsToU32 (spF + 0x990#64) .full ck.index ∗
      ptsToUninit (spF + 0x994#64) 0x12fc) ⊢
    ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 16 ∗
      ptsToUninit (spF + 0x8a0#64) 8 ∗ ptsToUninit (spF + 0x8a8#64) 8 ∗
      ptsToUninit (spF + 0x8b0#64) 8 ∗ ptsToUninit (spF + 0x8b8#64) 16 ∗
      ptsToUninit (spF + 0x8c8#64) 8 ∗ ptsToUninit (spF + 0x8d0#64) 16 ∗
      ptsToUninit (spF + 0x8e0#64) 16 ∗ ptsToUninit (spF + 0x8f0#64) 4 ∗
      ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 8 ∗
      ptsToUninit (spF + 0x908#64) 16 ∗ ptsToUninit (spF + 0x918#64) 8 ∗
      ptsToUninit (spF + 0x920#64) 0x10 ∗
      ptsToU64 (spF + 0x930#64) .full (word64OfBytesLE rk 0) ∗ ptsToU128 (spF + 0x938#64) .full (word128OfBytesLE (rk.drop 8) 0) ∗
      ptsToU64 (spF + 0x948#64) .full (word64OfBytesLE (rk.drop 24) 0) ∗ ptsToU64 (spF + 0x950#64) .full (word64OfBytesLE pqrKey 0) ∗
      ptsToU128 (spF + 0x958#64) .full (word128OfBytesLE (pqrKey.drop 8) 0) ∗ ptsToU64 (spF + 0x968#64) .full (word64OfBytesLE (pqrKey.drop 24) 0) ∗
      ptsToU128 (spF + 0x970#64) .full (word128OfBytesLE (keyToBytes32 ck.key) 0) ∗ ptsToU128 (spF + 0x980#64) .full (word128OfBytesLE ((keyToBytes32 ck.key).drop 16) 0) ∗
      ptsToU32 (spF + 0x990#64) .full ck.index ∗
      ptsToUninit (spF + 0x994#64) 0xc6c ∗ ptsToUninit (spF + 0x1600#64) 16 ∗
      ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 0x670 := by
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x340 =
      (ptsToUninit (spF + 0x5f0#64) 0x2a0 ∗ ptsToUninit (spF + 0x890#64) 16 ∗
        ptsToUninit (spF + 0x8a0#64) 8 ∗ ptsToUninit (spF + 0x8a8#64) 8 ∗
        ptsToUninit (spF + 0x8b0#64) 8 ∗ ptsToUninit (spF + 0x8b8#64) 16 ∗
        ptsToUninit (spF + 0x8c8#64) 8 ∗ ptsToUninit (spF + 0x8d0#64) 16 ∗
        ptsToUninit (spF + 0x8e0#64) 16 ∗ ptsToUninit (spF + 0x8f0#64) 4 ∗
        ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsToUninit (spF + 0x900#64) 8 ∗
        ptsToUninit (spF + 0x908#64) 16 ∗ ptsToUninit (spF + 0x918#64) 8 ∗
        ptsToUninit (spF + 0x920#64) 0x10) := by
    rw [ptsToUninit_add (m := 0x2a0) (n := 0xa0) (by decide),
      ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x2a0#64) (m := 16) (n := 0x90) (by decide), ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x2a0#64) + 16#64) (m := 8) (n := 0x88) (by decide),
      ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) (m := 8) (n := 0x80) (by decide), ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) (m := 8) (n := 0x78) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) (m := 16) (n := 0x68) (by decide), ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) (m := 8) (n := 0x60) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) (m := 16) (n := 0x50) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) (m := 16) (n := 0x40) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := ((((((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 4#64) (m := 0x0c) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((((((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 4#64) + 0x0c#64) (m := 8) (n := 0x28) (by decide),
      ptsToUninit_add (addr := ((((((((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 4#64) + 0x0c#64) + 8#64) (m := 16) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (((((((((((((spF + 0x5f0#64) + 0x2a0#64) + 16#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 16#64) + 16#64) + 4#64) + 0x0c#64) + 8#64) + 16#64) (m := 8) (n := 0x10) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h994_sp : ptsToUninit (spF + 0x994#64) 0x12fc =
      (ptsToUninit (spF + 0x994#64) 0xc6c ∗ ptsToUninit (spF + 0x1600#64) 16 ∗
        ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 0x670) := by
    rw [ptsToUninit_add (m := 0xc6c) (n := 0x690) (by decide),
      ptsToUninit_add (addr := (spF + 0x994#64) + 0xc6c#64) (m := 16) (n := 0x680) (by decide),
      ptsToUninit_add (addr := ((spF + 0x994#64) + 0xc6c#64) + 16#64) (m := 16) (n := 0x670) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h5f0_sp, h994_sp, split32_8_16_8 (spF + 0x930#64) hrk32,
    split32_8_16_8 (spF + 0x950#64) hpqr32, split32_16_16 (spF + 0x970#64) hck32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_rearrange_keys_109c_to_1114 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rest : SepProp} {rb0 r8 : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr np2 : BitVec 64) {dqTape : Dfrac}
    (rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : r8.sp = rb0.sp - 7408#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r8.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : r8.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r8)
    (hk : ∀ (rA : MachineRegs),
      let spF := rb0.sp - 7408#64
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
      let tape3 := tape2.drop 32
      rk.length = 32 → pqrKey.length = 32 →
      rA.sp = spF → rA.x19 = sretPtr → rA.x20 = spF + 0x348#64 →
      rA.x21 = spF + 0x388#64 → rA.x25 = spF + 0x8b0#64 → rA.x29 = spF + 0x1c90#64 →
      SimdCsEq rb0 rA →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1114#64)
        (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗
          ptsToUninit (spF + 0x5f0#64) 0x2c0 ∗
          ptsTo (spF + 0x8b0#64) .full rk ∗ ChainKeyAt (spF + 0x8d0#64) .full ck ∗
          ptsToUninit (spF + 0x8f4#64) 0x0c ∗ ptsTo (spF + 0x900#64) .full pqrKey ∗
          ptsToUninit (spF + 0x920#64) 0xce0 ∗
          ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 ∗
          ptsToUninit (spF + 0x1620#64) 0x670 ∗
          CoinsState pl dqTape np3 tape3 ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x109c#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗
        ptsToUninit (spF + 0x5f0#64) 0x340 ∗
        HandshakeKeysAt (spF + 0x930#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x994#64) 0x12fc ∗
        CoinsState pl dqTape np2 tape2 ∗ Rest) post := by
  have hcode := hrm_ctx_initiate hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x1110
  have _ := hcode; have _ := hv; have _ := hrem; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  dsimp only [HandshakeKeysAt, ChainKeyAt]
  sym_open_inv as ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (rearrange_prep_entails spF ck hrk32 hpqr32 hck32) (by sep_frame; exact Entails.rfl) ?_
  let r8' : MachineRegs := { r8 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r8 r8' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]
  dsimp only [r8', spF]; sym_steps to 0x1110
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x8b0#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x900#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x8d0#64) hck32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x930#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7408#64) + 0x950#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x970#64) hck32).symm)]
  have hfold_ck : (ptsTo ((rb0.sp - 7408#64) + 0x8d0#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 ((rb0.sp - 7408#64) + 0x8f0#64) .full ck.index) ⊢
      ChainKeyAt ((rb0.sp - 7408#64) + 0x8d0#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_ck (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x890#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x8a0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x930#64) 32 (by sep_frame; exact Entails.rfl) hrk32 ?_
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x950#64) 32 (by sep_frame; exact Entails.rfl) hpqr32 ?_
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x970#64) 32 (by sep_frame; exact Entails.rfl) hck32 ?_
  refine reaches_forget_u32 ((rb0.sp - 7408#64) + 0x990#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1600#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1610#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  have hm_top : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2a0 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x890#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x8a0#64) 8 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x8a8#64) 8) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x2c0 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x5f0#64) (m := 0x2a0) (n := 32) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x5f0#64) + 0x2a0#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 7408#64) + 0x5f0#64) + 0x2a0#64) + 16#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hm_mid : (ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0x10 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x930#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x950#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x970#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x990#64) 4 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x994#64) 0xc6c) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x920#64) (m := 0x10) (n := 0xcd0) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x920#64) + 0x10#64) (m := 32) (n := 0xcb0) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 7408#64) + 0x920#64) + 0x10#64) + 32#64) (m := 32) (n := 0xc90) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 7408#64) + 0x920#64) + 0x10#64) + 32#64) + 32#64) (m := 32) (n := 0xc70) (by decide),
      ptsToUninit_add (addr := (((((rb0.sp - 7408#64) + 0x920#64) + 0x10#64) + 32#64) + 32#64) + 32#64) (m := 4) (n := 0xc6c) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hm_top (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hm_mid (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins_fill_uninit_drop_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np2 32 tape2 hpl hctx)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_bind_regs rA
  rw [drop_min_length_eq tape2 32]
  exact Reaches.mono_pre (by sep_perm)
    (hk rA hrk32 hpqr32 rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC))

/-! ## 3. Stage 3c2 (`+0x1114..+0x118c`): Derive `sendKp` & Call `RootKey::create_chain` -/

set_option maxHeartbeats 400000 in
private theorem initiate_sendkp_derive_1114_to_115c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Frame : SepProp} {rb0 rA : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape2 : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hsp : rA.sp = rb0.sp - 7408#64) (hx19 : rA.x19 = sretPtr) (hx20 : rA.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (hx21 : rA.x21 = (rb0.sp - 7408#64) + 0x388#64) (hx25 : rA.x25 = (rb0.sp - 7408#64) + 0x8b0#64)
    (hx29 : rA.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rA)
    (hk : ∀ (rM : MachineRegs), rM.sp = rb0.sp - 7408#64 → rM.x19 = sretPtr → rM.x20 = (rb0.sp - 7408#64) + 0x348#64 →
      rM.x21 = (rb0.sp - 7408#64) + 0x388#64 → rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64 → rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64 →
      rM.x25 = (rb0.sp - 7408#64) + 0x8b0#64 → rM.x26 = (rb0.sp - 7408#64) + 0x1600#64 → rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64 → SimdCsEq rb0 rM →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x115c#64)
        (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
          PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
          ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1114#64)
      (ctx ∗ regsOwn rA ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xce0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (coinsDraw tape2 32).1 ∗ Frame) post := by
  let spF := rb0.sp - 7408#64
  have hspF_al : spF.toNat % 16 = 0 := by clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; bv_omega
  have h9c0_64 : (spF + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 := by clear hk hproto hctx hpl hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; bv_omega
  have hcode := hrm_ctx_initiate hctx; have hv_d := hpl.no_veneers handshakeInitiateAtom.id 0x1158
  have _ := hcode; have _ := hv_d; have _ := hrem; have _ := hspF_al
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨b0, mid30, b31, hl30, hsplit32, hcl_eq⟩ := clampScalarBytes_split32 h32
  have h1600_sp : ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 =
      (ptsToU8 (spF + 0x1600#64) .full b0 ∗ ptsTo (spF + 0x1601#64) .full mid30 ∗ ptsToU8 (spF + 0x161f#64) .full b31) := by
    rw [hsplit32]; dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := spF + 0x1600#64) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := spF + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl, show (spF + 0x1600#64) + 1#64 = spF + 0x1601#64 by clear hk hproto hctx hpl; dsimp only [spF]; bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show (spF + 0x1601#64) + 30#64 = spF + 0x161f#64 by clear hk hproto hctx hpl; dsimp only [spF]; bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  have h920_sp : ptsToUninit (spF + 0x920#64) 0xce0 =
      (ptsToUninit (spF + 0x920#64) 0xa0 ∗ ptsToUninit (spF + 0x9c0#64) 32 ∗ ptsToUninit (spF + 0x9e0#64) 16 ∗ ptsToUninit (spF + 0x9f0#64) 16 ∗
        ptsToUninit (spF + 0xa00#64) 0x5e0 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 16 ∗ ptsToUninit (spF + 0x1000#64) 0x600) := by
    rw [ptsToUninit_add (m := 0xa0) (n := 0xc40) (by decide), ptsToUninit_add (addr := (spF + 0x920#64) + 0xa0#64) (m := 32) (n := 0xc20) (by decide),
      ptsToUninit_add (addr := ((spF + 0x920#64) + 0xa0#64) + 32#64) (m := 16) (n := 0xc10) (by decide), ptsToUninit_add (addr := (((spF + 0x920#64) + 0xa0#64) + 32#64) + 16#64) (m := 16) (n := 0xc00) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x920#64) + 0xa0#64) + 32#64) + 16#64) + 16#64) (m := 0x5e0) (n := 0x620) (by decide), ptsToUninit_add (addr := (((((spF + 0x920#64) + 0xa0#64) + 32#64) + 16#64) + 16#64) + 0x5e0#64) (m := 16) (n := 0x610) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x920#64) + 0xa0#64) + 32#64) + 16#64) + 16#64) + 0x5e0#64) + 16#64) (m := 16) (n := 0x600) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [spF] at h1600_sp h920_sp h9c0_64; sep_rw [Entails.of_eq h1600_sp]; sep_rw [Entails.of_eq h920_sp]
  let rA' : MachineRegs := { rA with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x25 := (rb0.sp - 7408#64) + 0x8b0#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rA rA' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h29 := hx29) (hsp := hsp)]; dsimp only [rA']; sym_steps to 0x1148
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7408#64) + 0x1600#64) .full v0 ∗ ptsTo ((rb0.sp - 7408#64) + 0x1601#64) .full mid30 ∗ ptsToU8 ((rb0.sp - 7408#64) + 0x161f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; dsimp only [ptsToU8]
    have a1 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full) (bs1 := [b0 &&& 0xf8#8]) (bs2 := mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    have a2 := (ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1601#64) (dq := .full) (bs1 := mid30) (bs2 := [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    rw [show BitVec.ofNat 64 ([b0 &&& 0xf8#8] : List (BitVec 8)).length = 1#64 from rfl, show ((rb0.sp - 7408#64) + 0x1600#64) + 1#64 = (rb0.sp - 7408#64) + 0x1601#64 by clear hk hproto hctx hpl; bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30], show ((rb0.sp - 7408#64) + 0x1601#64) + 30#64 = (rb0.sp - 7408#64) + 0x161f#64 by clear hk hproto hctx hpl; bv_omega] at a2
    rw [a2, a1, ← List.append_assoc]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_16_16 ((rb0.sp - 7408#64) + 0x1600#64) hcl32)]; sym_steps to 0x1158
  have hfe0_join : (ptsToU128 ((rb0.sp - 7408#64) + 0xfe0#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape2 32).1) 0) ∗
      ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape2 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0xfe0#64) hcl32).symm
  sep_rw [Entails.of_eq hfe0_join]; sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x1600#64) hcl32).symm)]
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x1600#64) 32 (by sep_frame; exact Entails.rfl) hcl32 ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_derive_pub_ok ((rb0.sp - 7408#64) + 0x9c0#64) ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›; sym_bind_regs rM
  have hfold_pub : ptsTo ((rb0.sp - 7408#64) + 0x9c0#64) .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1)) ⊢
      PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey := by
    have hp1 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey.bytes.toList = CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1) :=
      congrArg CryptoGames.RFC7748.x25519Pubkey (clampScalar_toList_eq h32)
    dsimp only [PublicKeyAt]; rw [hp1, pure_eq_emp (by omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_pub (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (hk rM rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD))

set_option maxHeartbeats 400000 in
private theorem initiate_sendkp_drop_chain_115c_to_118c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Rest : SepProp} {rb0 rM : MachineRegs} {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (rk tape2 : List (BitVec 8)) (theirRk : PublicKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem) (hrk32 : rk.length = 32)
    (hpa : pops.callPhys ≤ pa4) (hsa : pops.callSlots ≤ sa4)
    (hspM : rM.sp = rb0.sp - 7408#64) (h19M : rM.x19 = sretPtr) (h20M : rM.x20 = (rb0.sp - 7408#64) + 0x348#64)
    (h21M : rM.x21 = (rb0.sp - 7408#64) + 0x388#64) (h22M : rM.x22 = (rb0.sp - 7408#64) + 0xfe0#64)
    (h23M : rM.x23 = (rb0.sp - 7408#64) + 0x9c0#64) (h25M : rM.x25 = (rb0.sp - 7408#64) + 0x8b0#64)
    (h26M : rM.x26 = (rb0.sp - 7408#64) + 0x1600#64) (h29M : rM.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimdM : SimdCsEq rb0 rM)
    (hk : ∀ pa5 sa5 (rB : MachineRegs),
      let spF := rb0.sp - 7408#64; let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 → rB.sp = spF → rB.x19 = sretPtr → rB.x20 = spF + 0x348#64 →
      rB.x21 = spF + 0x388#64 → rB.x22 = spF + 0xfe0#64 → rB.x23 = spF + 0x9c0#64 → rB.x25 = spF + 0x8b0#64 →
      rB.x26 = spF + 0x1600#64 → rB.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x118c#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
          PublicKeyAt (spF + 0x408#64) .full theirRk ∗ ptsToUninit (spF + 0x8b0#64) 32 ∗
          ptsToUninit (spF + 0x920#64) 0xa0 ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗ ptsToUninit (spF + 0xa00#64) 0xc00 ∗
          CreateChainResultOwn m.Block (spF + 0x1600#64) .full (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit (spF + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x115c#64)
      (ctx ∗ regsOwn rM ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x920#64) 0xa0 ∗
        PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).publicKey ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x9e0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x9f0#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗
        ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗
        (ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full theirRk ∗
          ptsTo ((rb0.sp - 7408#64) + 0x8b0#64) .full rk ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ Rest)) post := by
  have hspF_al : (rb0.sp - 7408#64).toNat % 16 = 0 := by clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM; bv_omega
  have h9c0_64 : ((rb0.sp - 7408#64) + 0x9c0#64).toNat + 64 ≤ 2 ^ 64 := by clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM; bv_omega
  have h9e0_32 : ((rb0.sp - 7408#64) + 0x9e0#64).toNat + 32 ≤ 2 ^ 64 := by clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM; bv_omega
  have h8b0_ne : (rb0.sp - 7408#64) + 0x8b0#64 ≠ 0#64 := by clear hk hproto hctx hpl hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM; bv_omega
  have hcode := hrm_ctx_initiate hctx; have hv_x := hpl.no_veneers handshakeInitiateAtom.id 0x1170; have hv_c := hpl.no_veneers handshakeInitiateAtom.id 0x1188
  have _ := hcode; have _ := hv_x; have _ := hv_c; have _ := hrem; have _ := hpa; have _ := hsa; have _ := hspF_al; have _ := h8b0_ne
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨_, mid30, _, hl30, _, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  let rM' : MachineRegs := { rM with sp := rb0.sp - 7408#64, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x348#64, x21 := (rb0.sp - 7408#64) + 0x388#64, x22 := (rb0.sp - 7408#64) + 0xfe0#64, x23 := (rb0.sp - 7408#64) + 0x9c0#64, x25 := (rb0.sp - 7408#64) + 0x8b0#64, x26 := (rb0.sp - 7408#64) + 0x1600#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rM rM' (h19 := h19M) (h20 := h20M) (h21 := h21M) (h22 := h22M) (h23 := h23M) (h25 := h25M) (h26 := h26M) (h29 := h29M) (hsp := hspM)]
  dsimp only [rM']
  have hfe0_join : (ptsToU128 ((rb0.sp - 7408#64) + 0xfe0#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape2 32).1) 0) ∗
      ptsToU128 ((rb0.sp - 7408#64) + 0xff0#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape2 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0xfe0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0xfe0#64) hcl32).symm
  sep_rw [Entails.of_eq (split32_16_16 ((rb0.sp - 7408#64) + 0xfe0#64) hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1170
  have h9e0_join : (ptsToU128 ((rb0.sp - 7408#64) + 0x9e0#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape2 32).1) 0) ∗
      ptsToU128 ((rb0.sp - 7408#64) + 0x9f0#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape2 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7408#64) + 0x9e0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7408#64) + 0x9e0#64) hcl32).symm
  sep_rw [Entails.of_eq h9e0_join]; sep_rw [Entails.of_eq hfe0_join]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.x25519_static_drop_ok ((rb0.sp - 7408#64) + 0xfe0#64) (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have hfold_priv : ptsTo ((rb0.sp - 7408#64) + 0x9e0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ⊢
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey := by
    have hp2 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey.bytes.toList = clampScalarBytes (coinsDraw tape2 32).1 := clampScalar_toList_eq h32
    dsimp only [PrivateKeyAt]; rw [hp2, pure_eq_emp h9e0_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_priv (by sep_frame; exact Entails.rfl) ?_
  have h1600_72 : (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 32 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670) =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 72 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x1648#64) 0x648) := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1620#64) (m := 40) (n := 0x648) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1600#64) (m := 32) (n := 40) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [Entails.of_eq h1600_72]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1188; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.root_key_create_chain_ok ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x8b0#64) ((rb0.sp - 7408#64) + 0x408#64) ((rb0.sp - 7408#64) + 0x9e0#64)
    .full .full .full rk theirRk (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey pa4 sa4)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩; sym_bind_regs rB
  refine reaches_forget_ptsTo_at ((rb0.sp - 7408#64) + 0x8b0#64) 32 (by sep_frame; exact Entails.rfl) hrk32 ?_
  have hm_a00 : (ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0x5e0 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0xfe0#64) 32 ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1000#64) 0x600) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0xa00#64) 0xc00 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0xa00#64) (m := 0x5e0) (n := 0x620) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0xa00#64) + 0x5e0#64) (m := 32) (n := 0x600) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hm_a00 (by sep_frame; exact Entails.rfl) ?_
  have hfold_kp2 : (PublicKeyAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey ∗
      PrivateKeyAt ((rb0.sp - 7408#64) + 0x9e0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey) ⊢
      KeyPairAt ((rb0.sp - 7408#64) + 0x9c0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9c0_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_kp2 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (hk pa5 sa5 rB hpa5 hsa5 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimdM) hcsX)) hcsC))

theorem initiate_sendkp_create_chain_1114_to_118c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortP Rest : SepProp} {rb0 rA : MachineRegs} {rem pa4 sa4 : Nat}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64)
    (rk tape2 : List (BitVec 8)) (theirRk : PublicKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : pops.callStack ≤ rem) (hrk32 : rk.length = 32)
    (hpa : pops.callPhys ≤ pa4) (hsa : pops.callSlots ≤ sa4)
    (hsp : rA.sp = rb0.sp - 7408#64) (hx19 : rA.x19 = sretPtr)
    (hx20 : rA.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rA.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx25 : rA.x25 = (rb0.sp - 7408#64) + 0x8b0#64) (hx29 : rA.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rA)
    (hk : ∀ pa5 sa5 (rB : MachineRegs),
      let spF := rb0.sp - 7408#64
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 →
      rB.sp = spF → rB.x19 = sretPtr → rB.x20 = spF + 0x348#64 →
      rB.x21 = spF + 0x388#64 → rB.x22 = spF + 0xfe0#64 → rB.x23 = spF + 0x9c0#64 →
      rB.x25 = spF + 0x8b0#64 → rB.x26 = spF + 0x1600#64 → rB.x29 = spF + 0x1c90#64 →
      SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x118c#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
          PublicKeyAt (spF + 0x408#64) .full theirRk ∗
          ptsToUninit (spF + 0x8b0#64) 32 ∗
          ptsToUninit (spF + 0x920#64) 0xa0 ∗ KeyPairAt (spF + 0x9c0#64) .full sendKp ∗
          ptsToUninit (spF + 0xa00#64) 0xc00 ∗
          CreateChainResultOwn m.Block (spF + 0x1600#64) .full
            (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit (spF + 0x1648#64) 0x648 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1114#64)
      (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x408#64) ∗
        PublicKeyAt (spF + 0x408#64) .full theirRk ∗
        ptsTo (spF + 0x8b0#64) .full rk ∗
        ptsToUninit (spF + 0x920#64) 0xce0 ∗
        ptsTo (spF + 0x1600#64) .full (coinsDraw tape2 32).1 ∗
        ptsToUninit (spF + 0x1620#64) 0x670 ∗
        m.Heap pa4 sa4 ∗ Rest) post := by
  intro spF
  exact reaches_mono_pre' (initiate_sendkp_derive_1114_to_115c (post := post)
    (Frame := ptsToU64 ((rb0.sp - 7408#64) + 0x70#64) .full ((rb0.sp - 7408#64) + 0x408#64) ∗
      PublicKeyAt ((rb0.sp - 7408#64) + 0x408#64) .full theirRk ∗
      ptsTo ((rb0.sp - 7408#64) + 0x8b0#64) .full rk ∗
      ptsToUninit ((rb0.sp - 7408#64) + 0x1620#64) 0x670 ∗ m.Heap pa4 sa4 ∗ Rest)
    sretPtr tape2 hpl hctx hproto hsp0 hf_le hrem hsp hx19 hx20 hx21 hx25 hx29 hsimd
    fun rM hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM =>
      initiate_sendkp_drop_chain_115c_to_118c sretPtr rk tape2 theirRk hpl hctx hproto hsp0 hf_le hrem hrk32 hpa hsa
        hspM h19M h20M h21M h22M h23M h25M h26M h29M hsimdM hk)
    (by dsimp only [spF]; sep_perm)

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3c
