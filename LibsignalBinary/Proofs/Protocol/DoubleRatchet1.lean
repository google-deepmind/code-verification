/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RatchetState::find_receiver_chain_key` (`Protocol.DoubleRatchet1`)

Re-exports `Protocol.DoubleRatchet1a` (`P113`) and proves `0-sorry` `AbiCallOk` contracts for
`RatchetState::find_receiver_chain_key` (`P112`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_zero ptsToUninit_add sepExists_intro emp_sepConj sepConj_assoc sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey ChainKey ReceiverChain RatchetState)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainData ProtoChainOwn OptProtoChainKeyOwn VecProtoChainOwn RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec publicKeyEqSym publicKeyDeserializeSym
  publicKeyEqSpec CurvePubKeyResultOwn publicKeyDeserializeSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo
  ptsToU64_pair_eq ofNat64_add_one_ne_zero mul_104_bv
  simdCsEq_refl simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetFindRecvChainKeyAtom ratchetConsumeMessageKeyAtom
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
  FindRecvChainKeyResultOwn ConsumeMessageKeyResultOwn
  publicKey_deserialize_serialize protoChainSliceOwn_split findIdx_lt_length
  intro_ro_atom FindIdxRetRegs findReceiverChainIndexSpec
  find_receiver_chain_index_of_curve find_receiver_chain_index_atom_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom
)

export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetFindRecvChainKeyAtom ratchetConsumeMessageKeyAtom
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  FindRecvChainKeyResultOwn ConsumeMessageKeyResultOwn
  publicKey_deserialize_serialize protoChainSliceOwn_split findIdx_lt_length
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  intro_ro_atom FindIdxRetRegs findReceiverChainIndexSpec
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  find_receiver_chain_index_of_curve find_receiver_chain_index_atom_ok
)

/-- `RatchetState::find_receiver_chain_key(rs @ x0, theirEk @ x1, sret @ x8 : 40 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.ratchetFindRecvChainKeySpec`). -/
@[expose] def ratchetFindRecvChainKeySpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 40 ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ _ =>
    FindRecvChainKeyResultOwn sretPtr (rs.findReceiverChainKey theirEk).toOption ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

@[simp] theorem ratchetFindRecvChainKeySpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (sn : Nat) :
    (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ratchetFindRecvChainKeySpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (sn : Nat) :
    (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at h)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem trunc8_zext64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  bv_omega

private theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = BitVec.truncate 8 x := by
  bv_omega

private theorem le16_trunc_zext_w16 (x0 x1 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE [x0, x1] 0))) =
      [x0, x1] := by
  have h : BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE [x0, x1] 0)) =
      word16OfBytesLE [x0, x1] 0 := by bv_omega
  rw [h, Carbon.Pure.leBytes16_word16OfBytesLE (xs := [x0, x1]) (off := 0) (by simp)]
  rfl

private theorem le32_w32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] := by
  rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)]
  rfl

private theorem le64_w64_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes64 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0) =
      [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE
    (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) (off := 0) (by simp)]
  rfl

private theorem w64_lo32_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0)) =
      [x0, x1, x2, x3] := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, leBytes32, List.cons.injEq, and_true] at h ⊢
  rcases h with ⟨rfl, rfl, rfl, rfl, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega)

private theorem w64_b4_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    BitVec.truncate 8 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 32) = x4 := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, List.cons.injEq, and_true] at h
  rcases h with ⟨_, _, _, _, rfl, _, _, _⟩
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]

private theorem w64_b56_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 40)) =
      [x5, x6] := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, leBytes16, List.cons.injEq, and_true] at h ⊢
  rcases h with ⟨_, _, _, _, _, rfl, rfl, _⟩
  refine ⟨?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega)

private theorem w64_b7_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 40)) >>> 16) = x7 := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  have hw := w.isLt
  simp only [leBytes64, List.cons.injEq, and_true] at h
  rcases h with ⟨_, _, _, _, _, _, _, rfl⟩
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega

private theorem ptsTo_merge (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hp : p1 + BitVec.ofNat 64 bs1.length = p2)
    (hb : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2) = ptsTo p1 .full (bs1 ++ bs2) := by
  subst hp; exact (ptsTo_append hb).symm

private theorem merge_ck32_pieces (base : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (ptsTo base .full (leBytes32 1#32 ++ [b0, b1, b2, b3]) ∗
      ptsTo (base + 8#64) .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗
      ptsTo (base + 16#64) .full [b12, b13] ∗
      ptsTo (base + 18#64) .full [b14] ∗
      ptsTo (base + 19#64) .full [b15, b16, b17, b18] ∗
      ptsTo (base + 23#64) .full [b19] ∗
      ptsTo (base + 24#64) .full [b20, b21] ∗
      ptsTo (base + 26#64) .full [b22] ∗
      ptsTo (base + 27#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
      ptsTo (base + 35#64) .full [b31]) =
    (ptsToU32 base .full 1#32 ∗
      ptsTo (base + 4#64) .full
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  have split0 :
      ptsTo base .full (leBytes32 1#32 ++ [b0, b1, b2, b3]) =
        (ptsToU32 base .full 1#32 ∗ ptsTo (base + 4#64) .full [b0, b1, b2, b3]) := by
    rw [ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes32 1#32)
          (bs2 := [b0, b1, b2, b3]) (by simp),
        show (leBytes32 1#32).length = 4 by simp]
    rfl
  rw [split0]; simp only [sepConj_assoc]
  rw [ptsTo_merge (base + 27#64) (base + 35#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 26#64) (base + 27#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 24#64) (base + 26#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 23#64) (base + 24#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 19#64) (base + 23#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 18#64) (base + 19#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 16#64) (base + 18#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 8#64) (base + 16#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 4#64) (base + 8#64) _ _ (by simp) (by simp)]
  rfl

private theorem merge_sp_0_2_3 (sp : BitVec 64) (w16 : BitVec 16) (b : BitVec 8) (w64 : BitVec 64) :
    (ptsTo sp .full (leBytes16 w16) ∗ ptsTo (sp + 2#64) .full [b] ∗
      ptsTo (sp + 3#64) .full (leBytes64 w64)) =
      ptsTo sp .full (leBytes16 w16 ++ [b] ++ leBytes64 w64) := by
  simp only [List.append_assoc]
  rw [ptsTo_merge (sp + 2#64) (sp + 3#64) [b] (leBytes64 w64) (by simp) (by simp),
      ptsTo_merge sp (sp + 2#64) (leBytes16 w16) ([b] ++ leBytes64 w64) (by simp) (by simp)]

private theorem pack_elem_none_ck (block : BitVec 64 → Nat → SepProp)
    (elemPtr : BitVec 64) (dqRs : Dfrac) (rc : ReceiverChain)
    (tailCk24 : List (BitVec 8))
    (hck : rc.chainKey = none)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hck32_bnd : (elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64)
    (htail24 : tailCk24.length = 24) :
    (RustVecU8Own block elemPtr dqRs rc.senderRatchetKey.serialize ∗
      RustVecU8Own block (elemPtr + 24#64) dqRs [] ∗
      DefsLayout.VecProtoMessageKeyOwn block (elemPtr + 48#64) dqRs
        (rc.messageKeys.map .ofGenerator) ∗
      ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord ∗
      ptsTo (elemPtr + 80#64) dqRs tailCk24) ⊢
    ProtoChainOwn block elemPtr dqRs (.ofReceiverChain rc) := by
  unfold ProtoChainOwn ProtoChainData.ofReceiverChain
  simp only [hck, Option.map, OptProtoChainKeyOwn]
  rw [pure_eq_emp helem104, emp_sepConj]
  have hopt :
      (ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord ∗
        ptsTo (elemPtr + 80#64) dqRs tailCk24) ⊢
      ∃ₛ t : List (BitVec 8),
        ⌜(elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ t.length = 24⌝ ∗
        ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord ∗
        ptsTo ((elemPtr + 72#64) + 8#64) dqRs t := by
    refine Entails.trans ?_ (sepExists_intro _ tailCk24)
    rw [pure_eq_emp ⟨hck32_bnd, htail24⟩, emp_sepConj,
        show (elemPtr + 72#64) + 8#64 = elemPtr + 80#64 by bv_omega]
    sep_frame
  sep_rw [hopt]
  sep_frame

private theorem pack_elem_some_ck (block : BitVec 64 → Nat → SepProp)
    (elemPtr : BitVec 64) (dqRs : Dfrac) (rc : ReceiverChain) (ck : ChainKey)
    (padCk4 : List (BitVec 8)) (ckCap : Nat) (ckBuf : BitVec 64)
    (ks : List (BitVec 8))
    (hck : rc.chainKey = some ck)
    (hkEq : keyToBytes32 ck.key = ks)
    (hckCap_ne0 : ¬ ckCap = 0)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hck32_bnd : (elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64)
    (hpadCk4 : padCk4.length = 4)
    (hck24_bnd : (elemPtr + 72#64).toNat + 24 ≤ 2 ^ 64)
    (hck_le : (keyToBytes32 ck.key).length ≤ ckCap)
    (hck_63 : ckCap < 2 ^ 63)
    (hck_nz : ckBuf ≠ 0#64)
    (hck_bnd : ckBuf.toNat + ckCap ≤ 2 ^ 64) :
    (RustVecU8Own block elemPtr dqRs rc.senderRatchetKey.serialize ∗
      RustVecU8Own block (elemPtr + 24#64) dqRs [] ∗
      DefsLayout.VecProtoMessageKeyOwn block (elemPtr + 48#64) dqRs
        (rc.messageKeys.map .ofGenerator) ∗
      ptsToU64 (elemPtr + 72#64) dqRs (BitVec.ofNat 64 ckCap) ∗
      ptsToU64 (elemPtr + 80#64) dqRs ckBuf ∗
      ptsToU64 (elemPtr + 88#64) dqRs 32#64 ∗
      ptsTo ckBuf dqRs ks ∗
      (if dqRs = .full then
         ptsToUninit (ckBuf + 32#64) (ckCap - 32) ∗ block ckBuf ckCap
       else emp) ∗
      ptsToU32 (elemPtr + 96#64) dqRs ck.index ∗
      ptsTo (elemPtr + 100#64) dqRs padCk4) ⊢
    ProtoChainOwn block elemPtr dqRs (.ofReceiverChain rc) := by
  have hklen : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hpack_ckvec :
      (ptsToU64 (elemPtr + 72#64) dqRs (BitVec.ofNat 64 ckCap) ∗
        ptsToU64 (elemPtr + 80#64) dqRs ckBuf ∗
        ptsToU64 (elemPtr + 88#64) dqRs 32#64 ∗
        ptsTo ckBuf dqRs ks ∗
        (if dqRs = .full then
           ptsToUninit (ckBuf + 32#64) (ckCap - 32) ∗ block ckBuf ckCap
         else emp)) ⊢
      RustVecU8Own block (elemPtr + 72#64) dqRs (keyToBytes32 ck.key) := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ ckCap)
    refine Entails.trans ?_ (sepExists_intro _ ckBuf)
    rw [pure_eq_emp ⟨hck24_bnd, hck_le, hck_63, hck_nz, hck_bnd⟩, emp_sepConj, hklen,
        show (elemPtr + 72#64) + 8#64 = elemPtr + 80#64 by bv_omega,
        show (elemPtr + 72#64) + 16#64 = elemPtr + 88#64 by bv_omega]
    simp only [hckCap_ne0, ↓reduceIte, hkEq]
    sep_frame
  unfold ProtoChainOwn ProtoChainData.ofReceiverChain
  simp only [hck, Option.map, OptProtoChainKeyOwn, DefsLayout.ProtoChainKeyData.ofChainKey]
  rw [pure_eq_emp helem104, emp_sepConj]
  sep_rw [hpack_ckvec]
  have hopt :
      (RustVecU8Own block (elemPtr + 72#64) dqRs (keyToBytes32 ck.key) ∗
        ptsToU32 (elemPtr + 96#64) dqRs ck.index ∗
        ptsTo (elemPtr + 100#64) dqRs padCk4) ⊢
      ∃ₛ p : List (BitVec 8),
        ⌜(elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ p.length = 4⌝ ∗
        RustVecU8Own block (elemPtr + 72#64) dqRs (keyToBytes32 ck.key) ∗
        ptsToU32 ((elemPtr + 72#64) + 24#64) dqRs ck.index ∗
        ptsTo ((elemPtr + 72#64) + 28#64) dqRs p := by
    refine Entails.trans ?_ (sepExists_intro _ padCk4)
    rw [pure_eq_emp ⟨hck32_bnd, hpadCk4⟩, emp_sepConj,
        show (elemPtr + 72#64) + 24#64 = elemPtr + 96#64 by bv_omega,
        show (elemPtr + 72#64) + 28#64 = elemPtr + 100#64 by bv_omega]
    sep_frame
  sep_rw [hopt]
  sep_frame

private theorem pack_ratchetState (block : BitVec 64 → Nat → SepProp)
    (rsPtr : BitVec 64) (dqRs : Dfrac) (rs : RatchetState)
    (padRs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64)
    (hrs176 : rsPtr.toNat + 176 ≤ 2 ^ 64) (hpadRs : padRs.length = 4)
    (hrs24 : rsPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap_le : rs.receiverChains.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (h104cap : 104 * cap < 2 ^ 63)
    (hbufNz : bufPtr ≠ 0#64) (hbufAl : bufPtr.toNat % 8 = 0)
    (hbufBnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 rsPtr dqRs (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗
      ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
      (if cap = 0 then emp
       else DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
         (if dqRs = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
              (104 * (cap - rs.receiverChains.length)) ∗
            block bufPtr (104 * cap)
          else emp)) ∗
      DefsLayout.OptSenderChainAt (rsPtr + 0x18#64) dqRs rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) dqRs (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) dqRs (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) dqRs rs.previousCounter ∗
      ptsTo (rsPtr + 0xac#64) dqRs padRs) ⊢
    RatchetStateOwn block rsPtr dqRs rs := by
  have hvec :
      (ptsToU64 rsPtr dqRs (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗
        ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
        (if cap = 0 then emp
         else DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
           (if dqRs = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
                (104 * (cap - rs.receiverChains.length)) ∗
              block bufPtr (104 * cap)
            else emp))) ⊢
      VecProtoChainOwn block rsPtr dqRs (rs.receiverChains.map .ofReceiverChain) := by
    unfold VecProtoChainOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [List.length_map]
    rw [pure_eq_emp ⟨hrs24, hcap_le, hcap63, h104cap, hbufNz, hbufAl, hbufBnd⟩, emp_sepConj]
    sep_frame
  unfold RatchetStateOwn
  refine Entails.trans ?_ (sepExists_intro _ padRs)
  rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]
  sep_rw [hvec]
  sep_frame

set_option maxHeartbeats 400000 in
private theorem ratchet_find_recv_ck_cap0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (rb0 : Carbon.MachineRegs) (bufPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (padRs : List (BitVec 8))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsret40 : rb0.x8.toNat + 40 ≤ 2 ^ 64)
    (hrcs_nil : rs.receiverChains = [])
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFindRecvChainKeyAtom pl)
    (v28 : pl.veneerAt ratchetFindRecvChainKeyAtom.id 0x28 = none)
    (hfind : AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr rb0.x1 dqRs dqEk [] theirEk))
    (hpack_rs :
      (ptsToU64 rb0.x0 dqRs 0#64 ∗
        ptsToU64 (rb0.x0 + 8#64) dqRs bufPtr ∗
        ptsToU64 (rb0.x0 + 16#64) dqRs 0#64 ∗
        emp ∗
        DefsLayout.OptSenderChainAt (rb0.x0 + 0x18#64) dqRs rs.senderChain ∗
        ptsTo (rb0.x0 + 0x80#64) dqRs (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rb0.x0 + 0xa0#64) dqRs (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rb0.x0 + 0xa8#64) dqRs rs.previousCounter ∗
        ptsTo (rb0.x0 + 0xac#64) dqRs padRs) ⊢
      RatchetStateOwn block rb0.x0 dqRs rs) :
    Reaches onExit (pl.atomAddr ratchetFindRecvChainKeyAtom.id)
      (ctx ∗ Carbon.regsOwn rb0 ∗ Carbon.StackBelow rb0.sp 464 ∗
        ptsToUninit rb0.x8 40 ∗
        (ptsToU64 rb0.x0 dqRs 0#64 ∗
          ptsToU64 (rb0.x0 + 8#64) dqRs bufPtr ∗
          ptsToU64 (rb0.x0 + 16#64) dqRs 0#64 ∗
          DefsLayout.ProtoChainSliceOwn block bufPtr dqRs ([].map .ofReceiverChain) ∗
          DefsLayout.OptSenderChainAt (rb0.x0 + 0x18#64) dqRs rs.senderChain ∗
          ptsTo (rb0.x0 + 0x80#64) dqRs (keyToBytes32 rs.rootKey) ∗
          ptsToU64 (rb0.x0 + 0xa0#64) dqRs (BitVec.ofNat 64 rs.maxForwardJumps) ∗
          ptsToU32 (rb0.x0 + 0xa8#64) dqRs rs.previousCounter ∗
          ptsTo (rb0.x0 + 0xac#64) dqRs padRs) ∗
        PublicKeyAt rb0.x1 dqEk theirEk)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          Carbon.regsOwn rb' ∗ Carbon.StackBelow rb0.sp 464 ∗
          (FindRecvChainKeyResultOwn rb0.x8 (rs.findReceiverChainKey theirEk).toOption ∗
            RatchetStateOwn block rb0.x0 dqRs rs ∗
            PublicKeyAt rb0.x1 dqEk theirEk)) := by
  sym_stack_alloc 80
  sym_steps
  sym_call hfind
  have hs1 := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hret⟩
  simp only [List.findIdx?_nil, FindIdxRetRegs] at hret
  cases rb_ret
  dsimp only at hret hs1 ⊢
  subst hret
  rw [@ptsToUninit_add rb0.x8 4 36 (by decide)]
  refine reaches_mat_uninit (rb0.x8 + 4#64) 36 (by sep_frame; exact Entails.rfl) fun tail36 htail36 => ?_
  sym_steps
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs1
  sym_ret
  simp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
    hrcs_nil, List.findIdx?_nil, Except.toOption, FindRecvChainKeyResultOwn,
    List.map_nil, DefsLayout.ProtoChainSliceOwn]
  have hpack_out :
      (ptsToU32 rb0.x8 .full 0#32 ∗ ptsTo (rb0.x8 + 4#64) .full tail36) ⊢
      ∃ₛ t36 : List (BitVec 8),
        ⌜rb0.x8.toNat + 40 ≤ 2 ^ 64 ∧ t36.length = 36⌝ ∗
        ptsToU32 rb0.x8 .full 0#32 ∗ ptsTo (rb0.x8 + 4#64) .full t36 := by
    refine Entails.trans ?_ (sepExists_intro _ tail36)
    rw [pure_eq_emp ⟨hsret40, htail36⟩, emp_sepConj]
    sep_frame
  sep_rw [hpack_out, hpack_rs]
  sep_frame

set_option maxHeartbeats 400000 in
/-- `RatchetState::find_receiver_chain_key` (`P112`) satisfies `ratchetFindRecvChainKeySpec`,
parameterized over the two `CoreCurve` callees (`publicKeyEqSym`, `publicKeyDeserializeSym`). -/
theorem ratchet_find_recv_chain_key_of_curve {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat)
    (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) :
    AbiCallOk onExit (pl.atomAddr ratchetFindRecvChainKeyAtom.id) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed) := by
  refine AbiCallOk.conseq
    (spec := ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk 464)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFindRecvChainKeyAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcode' :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes ⊢
      CodeAtomLoaded ratchetFindRecvChainKeyAtom pl :=
    Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hro297 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom pl :=
    Entails.trans hfmtRo (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have v28 := hpl.no_veneers ratchetFindRecvChainKeyAtom.id 0x28
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [ratchetFindRecvChainKeySpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hsretAl, hsret40⟩ => ?_
  subst sretPtr rsPtr theirEkPtr
  conv =>
    enter [3]
    conv in RatchetStateOwn block _ dqRs _ =>
      unfold RatchetStateOwn VecProtoChainOwn
  sym_open_inv as ⟨padRs, cap, bufPtr, hrs176, hpadRs, hrs24, hcap_le, hcap63, h104cap,
    hbufNz, hbufAl, hbufBnd⟩
  simp only [List.length_map] at hcap_le ⊢
  have h104rcs : 104 * rs.receiverChains.length < 2 ^ 63 := by omega
  have hbufOr : rs.receiverChains.length = 0 ∨
      bufPtr.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
    by_cases hc : cap = 0
    · left; omega
    · right; omega
  have hpack_rs := pack_ratchetState block rb0.x0 dqRs rs padRs cap bufPtr
    hrs176 hpadRs hrs24 hcap_le hcap63 h104cap hbufNz hbufAl hbufBnd
  have hfind := find_receiver_chain_index_of_curve block bufPtr rb0.x1 dqRs dqEk
    rs.receiverChains theirEk hpl hrat hsess hro hpkEq hpkDeser
  by_cases hcap0 : cap = 0
  · have hrcs_nil : rs.receiverChains = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    simp only [hcap0, ↓reduceIte, hrcs_nil, List.length_nil] at hpack_rs ⊢
    rw [hrcs_nil] at hfind
    exact Reaches.mono_pre
      (by dsimp only [List.map, DefsLayout.ProtoChainSliceOwn]; sep_frame)
      (ratchet_find_recv_ck_cap0 block rb0 bufPtr dqRs dqEk rs theirEk padRs
        hsp0 hsret40 hrcs_nil hcode v28 hfind hpack_rs)
  · simp only [hcap0, ↓reduceIte] at hpack_rs ⊢
    sym_stack_alloc 80
    sym_steps
    sym_call hfind
    have hs1 := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hret⟩
    unfold RatchetState.findReceiverChainKey
    cases hidx : rs.findReceiverChainIndex theirEk with
    | none =>
      have hidx' : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = none :=
        hidx
      simp only [hidx', FindIdxRetRegs] at hret
      cases rb_ret
      dsimp only at hret hs1 ⊢
      subst hret
      rw [@ptsToUninit_add rb0.x8 4 36 (by decide)]
      refine reaches_mat_uninit (rb0.x8 + 4#64) 36 (by sep_frame; exact Entails.rfl) fun tail36 htail36 => ?_
      sym_steps
      sym_stack_free
      obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs1
      sym_ret
      simp only [Except.toOption, FindRecvChainKeyResultOwn]
      have hpack_out :
          (ptsToU32 rb0.x8 .full 0#32 ∗ ptsTo (rb0.x8 + 4#64) .full tail36) ⊢
          ∃ₛ t36 : List (BitVec 8),
            ⌜rb0.x8.toNat + 40 ≤ 2 ^ 64 ∧ t36.length = 36⌝ ∗
            ptsToU32 rb0.x8 .full 0#32 ∗ ptsTo (rb0.x8 + 4#64) .full t36 := by
        refine Entails.trans ?_ (sepExists_intro _ tail36)
        rw [pure_eq_emp ⟨hsret40, htail36⟩, emp_sepConj]
        sep_frame
      sep_rw [hpack_out, hpack_rs]
      sep_frame
    | some idx =>
      have hidx' :
          rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx := hidx
      have hlt : idx < rs.receiverChains.length := findIdx_lt_length hidx'
      have hget : rs.receiverChains[idx]? = some rs.receiverChains[idx] :=
        List.getElem?_eq_getElem hlt
      have hget_map :
          (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
            some (.ofReceiverChain rs.receiverChains[idx]) := by
        simp [hget]
      simp only [hidx', FindIdxRetRegs, hget] at hret ⊢
      rcases hret with ⟨hx0_ret, hx1_ret⟩
      cases rb_ret
      dsimp only at hx0_ret hx1_ret hs1 ⊢
      subst hx0_ret hx1_ret
      sym_steps
      sym_branch hb_hs
      · exfalso
        rw [decide_eq_true_eq, BitVec.le_def] at hb_hs
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rs.receiverChains.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at hb_hs
        omega
      · sym_steps to 0x44
        rw [mul_104_bv (by omega : 104 * idx < 2 ^ 64)]
        rw [protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map]
        generalize helem : bufPtr + BitVec.ofNat 64 (104 * idx) = elemPtr
        conv =>
          enter [3]
          conv in ProtoChainOwn block elemPtr dqRs _ =>
            unfold ProtoChainOwn ProtoChainData.ofReceiverChain
            dsimp only
        sym_open_inv as ⟨helem104⟩
        cases hck : rs.receiverChains[idx].chainKey with
        | none =>
          simp only [Option.map, OptProtoChainKeyOwn]
          sym_open_inv as ⟨tailCk24, hck32_bnd, htail24⟩
          refine Reaches.mono_pre
            (sepConj_mono_left _ (intro_ro_atom lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom hro297)) ?_
          sym_open_inv as ⟨_, hro297Bnd⟩
          rw [@ptsToUninit_add rb0.x8 4 36 (by decide),
              @ptsToUninit_add (rb0.x8 + 4#64) 4 32 (by decide),
              @ptsToUninit_add ((rb0.x8 + 4#64) + 4#64) 16 16 (by decide)]
          refine reaches_mat_uninit (rb0.x8 + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
          refine reaches_mat_uninit (((rb0.x8 + 4#64) + 4#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
          sym_steps
          sym_stack_free
          obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs1
          sym_ret
          simp only [Except.toOption, FindRecvChainKeyResultOwn]
          let sPtr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id
          let sBs := lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes
          have hsBs_len : sBs.length = 26 := by decide
          have hsPtr_bnd : sPtr.toNat + sBs.length ≤ 2 ^ 64 := by
            dsimp only [sPtr, sBs]
            rw [hsBs_len]
            have : lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.size = 26 := rfl
            omega
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 26#64) = 26#64 from rfl,
              ← ptsToU64_pair_eq (rb0.x8 + 8#64) _ 26#64]
          have hpack_err :
              (ptsToU32 rb0.x8 .full 2#32 ∗
                ptsTo (rb0.x8 + 4#64) .full pad4 ∗
                ptsToU64 (rb0.x8 + 8#64) .full sPtr ∗
                ptsToU64 ((rb0.x8 + 8#64) + 8#64) .full 26#64 ∗
                ptsTo (rb0.x8 + 24#64) .full tail16 ∗
                ptsTo sPtr .discarded sBs) ⊢
              ∃ₛ p4 t16 : List (BitVec 8), ∃ₛ sp0 : BitVec 64, ∃ₛ sb0 : List (BitVec 8),
                ⌜rb0.x8.toNat + 40 ≤ 2 ^ 64 ∧ p4.length = 4 ∧ t16.length = 16 ∧
                  sp0 ≠ 0#64 ∧ sb0.length < 2 ^ 63 ∧ sp0.toNat + sb0.length ≤ 2 ^ 64⌝ ∗
                ptsToU32 rb0.x8 .full 2#32 ∗
                ptsTo (rb0.x8 + 4#64) .full p4 ∗
                ptsToU64 (rb0.x8 + 8#64) .full sp0 ∗
                ptsToU64 (rb0.x8 + 16#64) .full (BitVec.ofNat 64 sb0.length) ∗
                ptsTo (rb0.x8 + 24#64) .full t16 ∗
                ptsTo sp0 .discarded sb0 := by
            refine Entails.trans ?_ (sepExists_intro _ pad4)
            refine Entails.trans ?_ (sepExists_intro _ tail16)
            refine Entails.trans ?_ (sepExists_intro _ sPtr)
            refine Entails.trans ?_ (sepExists_intro _ sBs)
            rw [pure_eq_emp ⟨hsret40, hpad4, htail16, hro297Ne, by rw [hsBs_len]; decide, hsPtr_bnd⟩,
                emp_sepConj, hsBs_len,
                show (rb0.x8 + 8#64) + 8#64 = rb0.x8 + 16#64 by bv_omega]
            sep_frame
          have hpack_elem := pack_elem_none_ck block elemPtr dqRs rs.receiverChains[idx] tailCk24
            hck helem104 hck32_bnd htail24
          dsimp only [sPtr, sBs] at hpack_err
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_err hpack_elem ⊢
          sep_rw [hpack_err, hpack_elem]
          subst helem
          sep_rw [← protoChainSliceOwn_split block dqRs
              (rs.receiverChains.map ProtoChainData.ofReceiverChain) bufPtr idx (.ofReceiverChain rs.receiverChains[idx]) hget_map,
            hpack_rs]
          sep_frame
        | some ck =>
          simp only [Option.map, OptProtoChainKeyOwn, DefsLayout.ProtoChainKeyData.ofChainKey]
          conv in RustVecU8Own block _ dqRs (keyToBytes32 ck.key) => unfold RustVecU8Own
          sym_open_inv as ⟨padCk4, ckCap, ckBuf, hck32_bnd, hpadCk4, hck24_bnd, hck_le, hck_63, hck_nz, hck_bnd⟩
          have hklen : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
          have hckCap_ne0 : ¬ ckCap = 0 := by omega
          simp only [hckCap_ne0, ↓reduceIte, hklen]
          sym_steps
          sym_branch hcmn
          · exfalso
            rw [ofNat64_add_one_ne_zero hck_63] at hcmn
            cases hcmn
          · rcases list_len32_expand hklen with
              ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
               b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hkEq⟩
            have hsp_scr : (rb0.sp - 80#64).toNat + 32 ≤ 2 ^ 64 := by
              have := rb0.sp.isLt
              bv_omega
            rw [hkEq]
            sym_steps to 0x9c
            sep_rw [merge_sp_0_2_3 (rb0.sp - 80#64)]
            sym_steps
            rw [show ((rb0.sp - 80#64) + 2#64 + 1#64 + 8#64 + 13#64) = (rb0.sp - 80#64) + 24#64 by bv_omega]
            refine reaches_forget_ptsTo (rb0.sp - 80#64) 11 (by sep_frame; exact Entails.rfl) (by simp) ?_
            refine reaches_forget_ptsTo ((rb0.sp - 80#64) + 16#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
            refine reaches_forget_ptsTo ((rb0.sp - 80#64) + 24#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
            sym_stack_free
            obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs1
            sym_ret
            simp only [Except.toOption, FindRecvChainKeyResultOwn, ChainKeyAt, hkEq,
              show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
              Carbon.Pure.readSlice, List.drop, List.take,
              List.cons_append, List.nil_append,
              trunc8_zext64, trunc8_zext64_trunc32, le16_trunc_zext_w16, le32_w32_4, le64_w64_8,
              w64_lo32_8, w64_b4_8, w64_b56_8, w64_b7_8,
              show BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 from rfl]
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
            sep_rw [merge_ck32_pieces rb0.x8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
            have hpack_elem := pack_elem_some_ck block elemPtr dqRs rs.receiverChains[idx] ck
              padCk4 ckCap ckBuf
              [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
               b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
              hck hkEq hckCap_ne0 helem104 hck32_bnd hpadCk4 hck24_bnd hck_le hck_63 hck_nz hck_bnd
            rw [pure_eq_emp hsret40, emp_sepConj,
                pure_eq_emp (by bv_omega : (rb0.x8 + 4#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj]
            sep_rw [hpack_elem]
            subst helem
            sep_rw [← protoChainSliceOwn_split block dqRs
                (rs.receiverChains.map ProtoChainData.ofReceiverChain) bufPtr idx (.ofReceiverChain rs.receiverChains[idx]) hget_map,
              hpack_rs]
            sep_frame

/-- `RatchetState::find_receiver_chain_key` (`P112`) atom-level contract (`0-sorry`). -/
theorem ratchet_find_recv_chain_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat)
    (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr ratchetFindRecvChainKeyAtom.id) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed) :=
  ratchet_find_recv_chain_key_of_curve block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk
    stackNeed hstack hpl hrat hsess hro hfmtRo hro297Ne
    (fun ptrA ptrB dqA dqB pkA pkB =>
      public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb)
    (fun sretPtr slicePtr dqSlice bs =>
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)

/-- `RatchetState::find_receiver_chain_key` (`P112`) symbol-level contract (`0-sorry`). -/
theorem ratchet_find_recv_chain_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat)
    (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed) := by
  unfold ratchetFindRecvChainKeySym
  rw [hpl.sym_06]
  exact ratchet_find_recv_chain_key_atom_ok block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk
    stackNeed hstack hpl hcore hrat hsess hro hfmtRo hlog hbb hro297Ne hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.DoubleRatchet1
