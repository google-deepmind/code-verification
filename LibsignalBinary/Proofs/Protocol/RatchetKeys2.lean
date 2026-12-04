/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RootKey::create_chain` & Shared HKDF Helpers (`Protocol.RatchetKeys2`)

Proves `0-sorry` `AbiCallOk` contracts for `RootKey::create_chain` (`P110`) and exports shared
HKDF/deallocation helpers for `Protocol.RatchetKeys` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent Entails Reaches regsOwn emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full sepExists_intro
  sepExists_elim sepExists_sepConj_left pure_sepConj_elim_left sepConj_assoc emp_sepConj
  sepConj_mono_left sepConj_mono_right bupd_frame_r pers_dup
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.Ratchet (whisperRatchetInfo)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey ChainKey SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
  ProtocolMergedRoCtx subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length HkdfSaltRegs HkdfSaltMem hkdfExtractSpec
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30 hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  ptsToU64_pair_eq SimdCsEq simdCsEq_refl simdCsEq_step simdCsEq_v8_15 memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  rootKeyCreateChainAtom rootKeyCreateChainSym CreateChainResultOwn createChainEval
  hkdfExpand_length_64 keyToBytes32_bytesToKey32_of_len32 leBytes128_pair_of_len32
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30

/-! ## 0. Shared Deallocation, `.rodata`, & 144-Byte HMAC Copy Helpers -/

private theorem simdCsEq_trans_csp {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : Carbon.CalleeSavedPreserved r1' r2)
    (hv8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (hv9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (hv10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (hv11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (hv12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (hv13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (hv14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (hv15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 ⊢
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  rw [hv8] at d8; rw [hv9] at d9; rw [hv10] at d10; rw [hv11] at d11
  rw [hv12] at d12; rw [hv13] at d13; rw [hv14] at d14; rw [hv15] at d15
  exact ⟨d8.trans e8, d9.trans e9, d10.trans e10, d11.trans e11,
    d12.trans e12, d13.trans e13, d14.trans e14, d15.trans e15⟩

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private theorem whisperRatchet_ro_bytes :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.bytes = whisperRatchetInfo := by
  decide

theorem intro_ro_whisperRatchet {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id).toNat + 14 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id)
          .discarded whisperRatchetInfo) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom
  have hro : ctx ⊢ RODataAtomLoaded a pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 14 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← Carbon.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 14 := rfl; omega)]; exact Entails.rfl)
  have hbnd : RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 14 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    Carbon.assert_pure_left hpure
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperRatchetInfo := by
    rw [← whisperRatchet_ro_bytes]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

theorem split_bytes64 (bs : List (BitVec 8)) (h : bs.length = 64) :
    bs = bs.take 32 ++ (bs.drop 32).take 32 := by
  have h2 : (bs.drop 32).take 32 = bs.drop 32 := List.take_of_length_le (by simp [h])
  rw [h2, List.take_append_drop]

private theorem word64_readSlice16_3_0 (a b c : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) 0 16) 0 =
      a :=
  Carbon.word64OfBytesLE_leBytes64 a

private theorem word64_readSlice16_3_8 (a b c : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) 0 16) 8 =
      b :=
  Carbon.word64OfBytesLE_leBytes64 b

private theorem word64_readSlice16_pad8_0 (a : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    word64OfBytesLE
      (Carbon.Pure.readSlice
        (leBytes64 a ++ b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 16) 0 = a :=
  Carbon.word64OfBytesLE_leBytes64 a

private theorem append_getElem_right {m n : Nat} (x : BitVec m) (y : BitVec n)
    (i : Nat) (hi : i < n) (hmn : i < m + n := by omega) :
    (x ++ y)[i]'hmn = y[i]'hi := by
  rw [BitVec.getElem_append]
  simp [hi]

private theorem getLsbD_append_right {m n : Nat} (x : BitVec m) (y : BitVec n)
    (i : Nat) (hi : i < n) :
    (x ++ y).getLsbD i = y.getLsbD i := by
  have hmn : i < m + n := by omega
  rw [BitVec.getLsbD_eq_getElem hmn, BitVec.getLsbD_eq_getElem hi]
  exact append_getElem_right x y i hi hmn

private theorem word64_readSlice16_pad8_lo8 (a : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (word64OfBytesLE
            (Carbon.Pure.readSlice
              (leBytes64 a ++ b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 16) 8)) &&&
        1095216660735#64) = b0.zeroExtend 32 := by
  have hmask : ∀ k : Fin 32, (1095216660735#64 : BitVec 64).getLsbD k.1 = decide (k.1 < 8) := by
    decide
  change BitVec.truncate 32
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)) : BitVec 64)) &&&
      1095216660735#64) = b0.zeroExtend 32
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    hi, show i < 64 by omega, decide_true, Bool.true_and, hmask ⟨i, hi⟩]
  by_cases h8 : i < 8
  · simp only [decide_eq_true h8, Bool.and_true]
    rw [getLsbD_append_right _ _ i (by omega), getLsbD_append_right _ _ i h8]
  · simp only [decide_eq_false h8, Bool.and_false]
    exact (BitVec.getLsbD_of_ge b0 i (by omega)).symm

theorem split_hmac144_9 (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) (_hbnd : addr.toNat + 144 ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16) ++
          leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48) ++
          leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96) ++
          leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => Carbon.Pure.leBytes128_length _
  let c0 := leBytes128 (word128OfBytesLE bs 0)
  let c12 := leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)
  let c34 := leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)
  let c5 := leBytes128 (word128OfBytesLE bs 80)
  let c67 := leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)
  let c8 := leBytes128 (word128OfBytesLE bs 128)
  have heq :
      leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
        leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
        leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) ++
        leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112) ++
        leBytes128 (word128OfBytesLE bs 128) =
      c0 ++ (c12 ++ (c34 ++ (c5 ++ (c67 ++ c8)))) := by
    dsimp only [c0, c12, c34, c5, c67, c8]; simp only [List.append_assoc]
  rw [heq,
      ptsTo_append (bs1 := c0) (by simp [c0, c12, c34, c5, c67, c8, hl16]),
      show c0.length = 16 by simp [c0, hl16],
      ptsTo_append (bs1 := c12) (by simp [c12, c34, c5, c67, c8, hl16]),
      show c12.length = 32 by simp [c12, hl16],
      ptsTo_append (bs1 := c34) (by simp [c34, c5, c67, c8, hl16]),
      show c34.length = 32 by simp [c34, hl16],
      ptsTo_append (bs1 := c5) (by simp [c5, c67, c8, hl16]),
      show c5.length = 16 by simp [c5, hl16],
      ptsTo_append (bs1 := c67) (by simp [c67, c8, hl16]),
      show c67.length = 32 by simp [c67, hl16]]
  have h1 : (addr + 16#64) + 32#64 = addr + 48#64 := by bv_omega
  have h2 : (addr + 48#64) + 32#64 = addr + 80#64 := by bv_omega
  have h3 : (addr + 80#64) + 16#64 = addr + 96#64 := by bv_omega
  have h4 : (addr + 96#64) + 32#64 = addr + 128#64 := by bv_omega
  rw [h1, h2, h3, h4]

theorem ptsTo_bytes32_split16 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp [Carbon.Pure.leBytes128_length]]

theorem leBytes128_readSlice32_0 (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0) =
      leBytes128 a := by
  have ha : (leBytes128 a).length = 16 := Carbon.Pure.leBytes128_length a
  have hb : (leBytes128 b).length = 16 := Carbon.Pure.leBytes128_length b
  have h32 : (leBytes128 a ++ leBytes128 b).length = 32 := by simp [ha, hb]
  rw [Carbon.Pure.readSlice_zero_exact h32,
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_append, ha]
  simp [List.take_of_length_le (Nat.le_of_eq ha)]

theorem leBytes128_readSlice32_16 (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16) =
      leBytes128 b := by
  have ha : (leBytes128 a).length = 16 := Carbon.Pure.leBytes128_length a
  have hb : (leBytes128 b).length = 16 := Carbon.Pure.leBytes128_length b
  have h32 : (leBytes128 a ++ leBytes128 b).length = 32 := by simp [ha, hb]
  rw [Carbon.Pure.readSlice_zero_exact h32,
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_append, ha]
  simp [List.drop_eq_nil_of_le (Nat.le_of_eq ha), List.take_of_length_le (Nat.le_of_eq hb)]

theorem leBytes128_readSlice32_pair (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0) ++
      leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16) =
      leBytes128 a ++ leBytes128 b := by
  rw [leBytes128_readSlice32_0, leBytes128_readSlice32_16]

theorem leBytes128_pair_len (a b : BitVec 128) :
    (leBytes128 a ++ leBytes128 b).length = 32 := by
  simp [Carbon.Pure.leBytes128_length]

/-! ## 1. `RootKey::create_chain` (`P110`, `0x2666a8`, `115i`) -/

/-- `RootKey::create_chain(rkPtr @ x0 : 32 B, theirRk @ x1, ourPriv @ x2, sret @ x8 : 72 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.rootKeyCreateChainSpec`). -/
@[expose] def rootKeyCreateChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rkPtr ∧ rb.x1 = theirRkPtr ∧ rb.x2 = ourPrivPtr ∧
      rk.length = 32 ∧ rkPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗
    ptsTo rkPtr dqRk rk ∗
    PublicKeyAt theirRkPtr dqTrk theirRk ∗
    PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      CreateChainResultOwn block sretPtr .full (createChainEval rk theirRk ourPriv) ∗
      ptsTo rkPtr dqRk rk ∗
      PublicKeyAt theirRkPtr dqTrk theirRk ∗
      PrivateKeyAt ourPrivPtr dqPriv ourPriv ∗
      heap pa sa

@[simp] theorem rootKeyCreateChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (pa sa pn sln sn : Nat) :
    (rootKeyCreateChainSpec heap block createChainEval sretPtr rkPtr theirRkPtr ourPrivPtr
      dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rootKeyCreateChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (pa sa pn sln sn : Nat) :
    (rootKeyCreateChainSpec heap block createChainEval sretPtr rkPtr theirRkPtr ourPrivPtr
      dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

theorem pack_hmac144_dst (F : ShaCompress) (addr : BitVec 64) (prk bufPad : List (BitVec 8))
    (hal : addr.toNat % 4 = 0) (hbnd : addr.toNat + 144 ≤ 2 ^ 64)
    (hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144)
    (hpad63 : bufPad.length = 63 - ([] : List (BitVec 8)).length % 64) :
    (ptsTo addr .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 0)) ∗
      ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 16) ++
        leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 32)) ∗
      ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 48) ++
        leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 64)) ∗
      ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 80)) ∗
      ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 96) ++
        leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 112)) ∗
      ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) 128))) ⊢
    HmacSha256At F addr .full prk [] := by
  rw [← split_hmac144_9 addr (hmacSha256Bytes F prk [] bufPad) hhmac144 hbnd]
  refine Entails.trans ?_ (sepExists_intro _ bufPad)
  rw [pure_eq_emp ⟨hal, hbnd, hpad63⟩, emp_sepConj]
  exact Entails.rfl

private theorem pack_create_chain_err (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (pad4 pad32 tail16 : List (BitVec 8))
    (hsret72 : sret.toNat + 72 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) (hpad32 : pad32.length = 32) (htail16 : tail16.length = 16) :
    (ptsTo sret .full (Arm64.leBytes32 1#32) ∗ ptsTo (sret + 4#64) .full pad4 ∗
      ptsTo (sret + 8#64) .full (leBytes64 0x800000000000000a#64 ++ leBytes64 0#64) ∗
      ptsTo (sret + 24#64) .full pad32 ∗
      ptsTo (sret + 56#64) .full tail16) ⊢
    ∃ₛ p4 t16 : List (BitVec 8),
      ⌜sret.toNat + 0x48 ≤ 2 ^ 64 ∧ p4.length = 4 ∧ t16.length = 16⌝ ∗
      ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full p4 ∗
      (∃ₛ rv : SpeRuntimeVal,
        ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗
        SignalProtocolErrorValOwn block (sret + 8#64) .full rv) ∗
      ptsTo (sret + 0x38#64) .full t16 := by
  have hpack_err :
      (ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full pad4 ∗
        ptsToU64 (sret + 8#64) .full 0x800000000000000a#64 ∗
        ptsToU64 (sret + 16#64) .full 0#64 ∗
        ptsTo (sret + 24#64) .full pad32 ∗
        ptsTo (sret + 56#64) .full tail16) ⊢
      ∃ₛ p4 t16 : List (BitVec 8),
        ⌜sret.toNat + 0x48 ≤ 2 ^ 64 ∧ p4.length = 4 ∧ t16.length = 16⌝ ∗
        ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full p4 ∗
        (∃ₛ rv : SpeRuntimeVal,
          ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗
          SignalProtocolErrorValOwn block (sret + 8#64) .full rv) ∗
        ptsTo (sret + 0x38#64) .full t16 := by
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [pure_eq_emp ⟨hsret72, hpad4, htail16⟩, emp_sepConj]
    have hspe :
        (ptsToU64 (sret + 8#64) .full 0x800000000000000a#64 ∗
          ptsToU64 (sret + 16#64) .full 0#64 ∗
          ptsTo (sret + 24#64) .full pad32) ⊢
        ∃ₛ rv : SpeRuntimeVal,
          ⌜SpeMatchesModel rv .invalidKeyAgreement⌝ ∗
          SignalProtocolErrorValOwn block (sret + 8#64) .full rv := by
      refine Entails.trans ?_ (sepExists_intro _ (.copy 10 (leBytes64 0#64 ++ pad32)))
      dsimp only [SpeMatchesModel, SignalProtocolErrorValOwn]
      rw [pure_eq_emp (fun _ h => by cases h), emp_sepConj,
          pure_eq_emp ⟨by bv_omega, by decide, by simp [hpad32]⟩, emp_sepConj,
          show speTagBaseWord + BitVec.ofNat 64 10 = 0x800000000000000a#64 by decide,
          show (sret + 8#64) + 8#64 = sret + 16#64 by bv_omega,
          ptsTo_append (by simp [hpad32]), show (leBytes64 0#64).length = 8 by simp,
          show (sret + 16#64) + 8#64 = sret + 24#64 by bv_omega]
      exact Entails.rfl
    rw [show sret + 56#64 = sret + 0x38#64 from rfl]
    sep_rw [hspe]; sep_frame
  dsimp only [ptsToU32, ptsToU64] at hpack_err ⊢
  rw [ptsTo_append (addr := sret + 8#64) (bs1 := leBytes64 _) (bs2 := leBytes64 _) (by simp),
      show (leBytes64 _).length = 8 by simp,
      show (sret + 8#64) + 8#64 = sret + 16#64 by bv_omega]
  sep_rw [hpack_err]; exact Entails.rfl

private theorem merge_sret24_err (sp0 : BitVec 64) (pad15 : List (BitVec 8))
    (hp15 : pad15.length = 15) :
    (ptsToU64 ((sp0 - 576#64) + 0x150#64) .full 1#64 ∗
      ptsTo (((sp0 - 576#64) + 0x150#64) + 8#64) .full (3#8 :: pad15)) =
    ptsTo ((sp0 - 64#64) - 176#64) .full (leBytes64 1#64 ++ 3#8 :: pad15) := by
  have happ := ptsTo_append (addr := (sp0 - 576#64) + 0x150#64) (dq := .full)
    (bs1 := leBytes64 1#64) (bs2 := 3#8 :: pad15) (by simp [hp15])
  rw [show (leBytes64 1#64).length = 8 by simp] at happ
  dsimp only [ptsToU64]
  rw [← happ, show (sp0 - 576#64) + 0x150#64 = (sp0 - 64#64) - 176#64 by bv_omega]

private theorem merge_sret24_ok (sp0 boxPtr : BitVec 64) :
    (ptsToU64 ((sp0 - 576#64) + 0x150#64) .full 0#64 ∗
      ptsToU64 (((sp0 - 576#64) + 0x150#64) + 8#64) .full boxPtr ∗
      ptsToU64 ((((sp0 - 576#64) + 0x150#64) + 8#64) + 8#64) .full 32#64) =
    ptsTo ((sp0 - 64#64) - 176#64) .full
      (leBytes64 0#64 ++ (leBytes64 boxPtr ++ leBytes64 32#64)) := by
  have h1 := ptsTo_append (addr := (sp0 - 576#64) + 0x150#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 boxPtr ++ leBytes64 32#64) (by simp)
  have h2 := ptsTo_append (addr := ((sp0 - 576#64) + 0x150#64) + 8#64) (dq := .full)
    (bs1 := leBytes64 boxPtr) (bs2 := leBytes64 32#64) (by simp)
  rw [show (leBytes64 0#64).length = 8 by simp] at h1
  rw [show (leBytes64 boxPtr).length = 8 by simp] at h2
  dsimp only [ptsToU64]
  rw [← h2, ← h1, show (sp0 - 576#64) + 0x150#64 = (sp0 - 64#64) - 176#64 by bv_omega]

set_option maxHeartbeats 400000 in
private theorem create_chain_err_branch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rb0 rb1 : MachineRegs) (dqRk dqTrk dqPriv : Dfrac)
    (rk pad15 : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed minStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rootKeyCreateChainAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hmin : 576 ≤ minStack) (hsp576 : 576 ≤ rb0.sp.toNat)
    (hsret72 : rb0.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa : physNeed ≤ physAvail) (hsa : slotsNeed ≤ slotsAvail)
    (hp15 : pad15.length = 15)
    (hdhZ : ((x25519Ref ourPriv.bytes theirRk.bytes).toList == List.replicate 32 0#8) = true)
    (hrb1_sp : rb1.sp = (rb0.sp - 64#64) - 512#64)
    (hrb1_19 : rb1.x19 = rb0.x8) (hrb1_24 : rb1.x24 = rb0.x24) (hrb1_25 : rb1.x25 = rb0.x25)
    (hrb1_26 : rb1.x26 = rb0.x26) (hrb1_27 : rb1.x27 = rb0.x27) (hrb1_29 : rb1.x29 = rb0.sp - 64#64)
    (hs1 : SimdCsEq rb0 rb1) :
    Reaches onExit (pl.atomAddr rootKeyCreateChainAtom.id + 44#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow ((rb0.sp - 64#64) - 512#64) (minStack - 576) ∗
        ptsToUninit (rb0.sp - 576#64) 336 ∗
        ptsToU64 ((rb0.sp - 576#64) + 0x150#64) .full 1#64 ∗
        ptsTo (((rb0.sp - 576#64) + 0x150#64) + 8#64) .full (3#8 :: pad15) ∗
        ptsToUninit ((rb0.sp - 576#64) + 0x168#64) 152 ∗
        ptsTo (rb0.sp - 576#64 + 528#64 + 16#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsTo (rb0.sp - 576#64 + 528#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 576#64 + 528#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit rb0.x8 72 ∗ ptsTo rb0.x0 dqRk rk ∗
        PublicKeyAt rb0.x1 dqTrk theirRk ∗ PrivateKeyAt rb0.x2 dqPriv ourPriv ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp minStack ∗
        (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
          rb0.x8 rb0.x0 rb0.x1 rb0.x2 dqRk dqTrk dqPriv rk theirRk ourPriv
          physAvail slotsAvail physNeed slotsNeed minStack).post rb0 rb') := by
  have hrb1_eq : rb1 =
      { rb1 with
        sp := (rb0.sp - 64#64) - 512#64, x19 := rb0.x8, x24 := rb0.x24,
        x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x29 := rb0.sp - 64#64 } := by
    cases rb1; dsimp only at hrb1_sp hrb1_19 hrb1_24 hrb1_25 hrb1_26 hrb1_27 hrb1_29 ⊢
    rw [hrb1_sp, hrb1_19, hrb1_24, hrb1_25, hrb1_26, hrb1_27, hrb1_29]
  rw [hrb1_eq]
  have hsp_lt := rb0.sp.isLt
  sep_rw [Entails.of_eq (merge_sret24_err rb0.sp pad15 hp15)]
  rcases pad15 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, pad8⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hp15)
  sym_steps
  have hr1_0 := word64_readSlice16_pad8_0 1#64 3#8 b1 b2 b3 b4 b5 b6 b7 pad8
  have hw8_3 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (word64OfBytesLE (Carbon.Pure.readSlice
        (leBytes64 1#64 ++ 3#8 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: pad8) 0 16) 8)) &&&
      1095216660735#64) = 3#32 :=
    word64_readSlice16_pad8_lo8 1#64 3#8 b1 b2 b3 b4 b5 b6 b7 pad8
  sym_branch hbr1
  · exfalso; rw [hr1_0] at hbr1; revert hbr1; decide
  · sym_steps
    sym_branch hbr_gt
    · sym_steps
      sym_branch hbr_ne2
      · sym_steps
        rw [show (rb0.sp - 64#64) - 176#64 = (rb0.sp - 576#64) + 0x150#64 by bv_omega,
            show (rb0.sp - 64#64) - 512#64 = rb0.sp - 576#64 by bv_omega]
        refine reaches_forget_ptsTo ((rb0.sp - 576#64) + 0x150#64) 24
          (by sep_frame; exact Entails.rfl) (by simp at hp15 ⊢; omega) ?_
        sym_stack_free
        refine reaches_mat_uninit (rb0.x8 + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
        refine reaches_mat_uninit (rb0.x8 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
        refine reaches_mat_uninit (rb0.x8 + 56#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
        obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs1
        sym_ret
        refine Entails.trans ?_ (Carbon.bupd_intro _)
        dsimp only [rootKeyCreateChainSpec, createChainEval]
        rw [hdhZ]
        simp only [↓reduceIte, CreateChainResultOwn, SignalProtocolErrorOwn]
        refine Entails.trans ?_ (sepExists_intro _ physAvail)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
        dsimp only [ptsToU32, ptsToU64]
        simp only [show BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 from rfl]
        sep_rw [pack_create_chain_err m.Block rb0.x8 pad4 pad32 tail16 hsret72 hpad4 hpad32 htail16]
        sep_frame
      · exfalso; rw [hw8_3] at hbr_ne2; revert hbr_ne2; decide
    · exfalso; rw [hw8_3] at hbr_gt; revert hbr_gt; decide

set_option maxHeartbeats 400000 in
theorem root_key_create_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr rootKeyCreateChainAtom.id) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let minStack := 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed)
  refine AbiCallOk.conseq
    (spec := rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
      sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
      physAvail slotsAvail physNeed slotsNeed minStack)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded rootKeyCreateChainAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcode' :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id) .discarded
        whisperRatchetInfo ⊢
      CodeAtomLoaded rootKeyCreateChainAtom pl :=
    Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hcode2 :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id) .discarded
        whisperRatchetInfo ∗ ctx ⊢
      CodeAtomLoaded rootKeyCreateChainAtom pl :=
    Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have v28 := hpl.no_veneers rootKeyCreateChainAtom.id 0x28
  have v90 := hpl.no_veneers rootKeyCreateChainAtom.id 0x90
  have vec := hpl.no_veneers rootKeyCreateChainAtom.id 0xec
  have v154 := hpl.no_veneers rootKeyCreateChainAtom.id 0x154
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hexpand := fun hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen =>
    hkdf_expand_multi_info_atom_ok F
      (m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
      hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo
      prk info okmLen hcrypto hpl.no_veneers
      (hextCrypto.sha256_compress_ok (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
      hmemcpy hmemset
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [rootKeyCreateChainSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hrk32, hrkBnd, hsretAl, hsret72, hpa, hsa⟩ => ?_
  subst hx8 hx0 hx1 hx2
  have hpa32 : mallocPhysCost 32 ≤ physAvail := Nat.le_trans hphys hpa
  have hsa32 : mallocSlotsCost 32 ≤ slotsAvail := Nat.le_trans hslots hsa
  sym_stack_alloc 576
  let sp := rb0.sp - 576#64
  have hsp576 : 576 ≤ rb0.sp.toNat := by omega
  have hsp_lt := rb0.sp.isLt
  sym_steps
  have hagr := private_key_calculate_agreement_sym_ok m ((rb0.sp - 576#64) + 0x150#64) rb0.x2 rb0.x1
    dqPriv dqTrk ourPriv theirRk physAvail slotsAvail
    hpl rt hextCrypto hcore hro hrt hm hbb
  rw [show (rb0.sp - 64#64) - 0xb0#64 = (rb0.sp - 576#64) + 0x150#64 by bv_omega]
  sym_call hagr
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
  clear ‹Carbon.CalleeSavedPreserved _ _›
  dsimp only [CurveAgreementResultOwn]
  set dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  have hdh32 : dhBytes.length = 32 := by simp [dhBytes]
  by_cases hdhZ : (dhBytes == List.replicate 32 0#8) = true
  · simp only [hdhZ, ↓reduceIte]
    sym_open_inv as ⟨pad15, hbnd24, hp15⟩
    sym_bind_regs rb1
    exact Reaches.mono_pre (by sep_frame)
      (create_chain_err_branch_ok m F rb0 rb1 dqRk dqTrk dqPriv rk pad15 theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed minStack hcode hsp0 (by omega) hsp576
        hsret72 hpa hsa hp15 hdhZ rfl rfl rfl rfl rfl rfl rfl hs1)
  · have hdhF : (dhBytes == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdhZ
    simp only [hdhF, Bool.false_eq_true, ↓reduceIte, RustBoxSliceOwn]
    sym_open_inv as ⟨boxPtr, hbnd24, _, _, hboxNe, hbox32⟩
    rw [hdh32] at hbox32 ⊢
    simp only [show ¬ (32 = 0) by decide, ↓reduceIte]
    sep_rw [Entails.of_eq (merge_sret24_ok rb0.sp boxPtr)]
    sym_steps
    rw [word64_readSlice16_3_0, word64_readSlice16_3_8]
    sym_branch hbr_ok
    · sym_steps
      rw [show (rb0.sp - 64#64) - 176#64 = sp + 0x150#64 by dsimp [sp]; bv_omega]
      refine reaches_forget_ptsTo (sp + 0x150#64) 24 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit (sp + 0x150#64) 24 152 (by decide)
        (by rw [show (sp + 0x150#64) + BitVec.ofNat 64 24 = sp + 0x168#64 by bv_omega];
            sep_frame; exact Entails.rfl) ?_
      have hext := hkdf_extract_atom_ok F
        (m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
        ((rb0.sp - 576#64) + 0x150#64) rb0.x0 boxPtr dqRk .full
        (some rk) dhBytes hcrypto hpl.no_veneers
        (hextCrypto.sha256_compress_ok (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
        hmemcpy hmemset
      dsimp only [sp]
      have hsaltRegs : HkdfSaltRegs rb0.x0 32#64 rb0.x0 (some rk) :=
        ⟨rfl, hrkNe, by simp [hrk32], by simpa [hrk32] using hrkBnd, by omega⟩
      dsimp only [hkdfExtractSpec, HkdfSaltMem] at hext
      rw [hdh32] at hext
      sym_call hext
      have hs2 := simdCsEq_trans_csp hs1 ‹_›
      clear ‹Carbon.CalleeSavedPreserved _ _›
      set prk := hkdfExtractRawBytes F (some rk) dhBytes
      have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F (some rk) dhBytes
      dsimp only [HmacSha256Own, HmacSha256At]
      sym_open_inv as ⟨bufPad, _, hb144, hpad63⟩
      have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
        hmacSha256Bytes_length F prk [] bufPad hpad63
      rw [show (rb0.sp - 576#64) + 0x150#64 = sp + 0x150#64 from rfl,
          show rb0.sp - 576#64 + 368#64 = sp + 0x170#64 from rfl,
          split_hmac144_9 (sp + 0x170#64) (hmacSha256Bytes F prk [] bufPad) hhmac144 hb144,
          ptsTo_bytes32_split16 (sp + 0x150#64) prk hprk32]
      refine Reaches.mono_pre (by sep_rw [intro_ro_whisperRatchet hrat]; exact Entails.rfl) ?_
      sym_open_inv as ⟨hinfoBnd⟩
      dsimp only [sp]
      sym_steps
      repeat rw [leBytes128_readSlice32_pair]
      rw [show rb0.sp - 64#64 - 512#64 = rb0.sp - 576#64 by bv_omega,
          show (rb0.sp - 576#64) + 0xd0#64 = ((rb0.sp - 576#64) + 0xc0#64) + 16#64 by bv_omega,
          show rb0.sp - 576#64 + 96#64 + 32#64 + 112#64 = ((rb0.sp - 576#64) + 0xc0#64) + 48#64 by bv_omega,
          show (rb0.sp - 576#64) + 0x110#64 = ((rb0.sp - 576#64) + 0xc0#64) + 80#64 by bv_omega,
          show (rb0.sp - 576#64) + 0x120#64 = ((rb0.sp - 576#64) + 0xc0#64) + 96#64 by bv_omega,
          show rb0.sp - 576#64 + 96#64 + 32#64 + 192#64 = ((rb0.sp - 576#64) + 0xc0#64) + 128#64 by bv_omega]
      refine reaches_forget_ptsTo (sp + 0x40#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
      refine reaches_forget_ptsTo (sp + 0x60#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
      refine reaches_merge_uninit (sp + 0x40#64) 32 32 (by decide)
        (by rw [show (sp + 0x40#64) + BitVec.ofNat 64 32 = sp + 0x60#64 by bv_omega];
            sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre
        (by sep_rw [pack_hmac144_dst F ((rb0.sp - 576#64) + 0xc0#64) prk bufPad
              (by bv_omega) (by bv_omega) hhmac144 hpad63]; exact Entails.rfl) ?_
      have hexp := hexpand ((rb0.sp - 576#64) + 0xc0#64) ((rb0.sp - 576#64) + 0x150#64)
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id) ((rb0.sp - 576#64) + 0x40#64)
        .full .full .discarded prk whisperRatchetInfo 64
      rw [show (rb0.sp - 64#64) - 0xb0#64 = (rb0.sp - 576#64) + 0x150#64 by bv_omega,
          ← ptsToU64_pair_eq ((rb0.sp - 576#64) + 0x150#64),
          show ((rb0.sp - 576#64) + 0x150#64) + 8#64 = (rb0.sp - 576#64) + 0x158#64 by bv_omega,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 14#64) =
            BitVec.ofNat 64 whisperRatchetInfo.length from rfl]
      sym_call hexp
      have hs3 := simdCsEq_trans_csp hs2 ‹_›
      clear ‹Carbon.CalleeSavedPreserved _ _›
      have hdrop_ro : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id)
          .discarded whisperRatchetInfo ⊢ emp := by sep_perm
      refine Reaches.mono_pre (by sep_rw [hdrop_ro]; exact Entails.rfl) ?_
      dsimp only [HmacSha256At]
      sym_open_inv as ⟨bp2, _, _, hbp2⟩
      have hhmac2_144 : (hmacSha256Bytes F prk [] bp2).length = 144 :=
        hmacSha256Bytes_length F prk [] bp2 hbp2
      rw [show (rb0.sp - 576#64) + 0xc0#64 = sp + 0xc0#64 from rfl,
          show (rb0.sp - 576#64) + 0x40#64 = sp + 0x40#64 from rfl,
          show (rb0.sp - 576#64) + 0x150#64 = sp + 0x150#64 from rfl,
          show (rb0.sp - 576#64) + 0x158#64 = sp + 0x158#64 from rfl,
          show (rb0.sp - 576#64 + 336#64) + 16#64 = sp + 0x160#64 by dsimp [sp]; bv_omega,
          show (rb0.sp - 576#64 + 368#64) + 16#64 = sp + 0x180#64 by dsimp [sp]; bv_omega,
          show rb0.sp - 576#64 + 368#64 = sp + 0x170#64 from rfl]
      refine reaches_forget_ptsTo (sp + 0xc0#64) 144 (by sep_frame; exact Entails.rfl) hhmac2_144 ?_
      refine reaches_forget_ptsTo (sp + 0x150#64) 8 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x158#64) 8 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x160#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x170#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x180#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
      refine reaches_merge_uninit (sp + 0x150#64) 8 8 (by decide) (by rw [show (sp + 0x150#64) + BitVec.ofNat 64 8 = sp + 0x158#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x150#64) 16 16 (by decide) (by rw [show (sp + 0x150#64) + BitVec.ofNat 64 16 = sp + 0x160#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x150#64) 32 16 (by decide) (by rw [show (sp + 0x150#64) + BitVec.ofNat 64 32 = sp + 0x170#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x150#64) 48 32 (by decide) (by rw [show (sp + 0x150#64) + BitVec.ofNat 64 48 = sp + 0x180#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      set okm := hkdfExpand F prk whisperRatchetInfo 64
      have hokm64 : okm.length = 64 := hkdfExpand_length_64 F prk whisperRatchetInfo
      have hokm_rk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm64]; omega
      have hokm_ck32 : ((okm.drop 32).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm64]; omega
      rw [split_bytes64 okm hokm64, ptsTo_append (bs1 := okm.take 32) (by rw [hokm_rk32, hokm_ck32]; decide),
          hokm_rk32, show (sp + 0x40#64) + BitVec.ofNat 64 32 = sp + 0x60#64 by bv_omega,
          ← leBytes128_pair_of_len32 hokm_rk32, ← leBytes128_pair_of_len32 hokm_ck32]
      dsimp only [sp]
      sym_steps
      have hdealloc := dealloc_no_refund_ok m boxPtr 32
        (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) hpl hrt hm
      refine Reaches.bupd_left
        (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo boxPtr .full dhBytes ∗ _)
          (Entails.trans (sepConj_mono_left _ (hdh32 ▸ ptsTo_uninit_of_full boxPtr dhBytes))
            (bupd_frame_r _ _))) ?_
      sym_call hdealloc
      have hs5 := simdCsEq_trans_csp hs3 ‹_›
      sym_steps
      sym_stack_free
      rw [show ((rb0.x8 + 4#64) + 16#64) + 16#64 = rb0.x8 + 0x24#64 by bv_omega]
      obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs5
      sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _)
      dsimp only [createChainEval, dhBytes, prk, okm]
      rw [hdhF]; simp only [Bool.false_eq_true, ↓reduceIte, CreateChainResultOwn, ChainKeyAt]
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 32))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 32))
      rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj,
          pure_eq_emp ⟨hsret72, hokm_rk32⟩, emp_sepConj,
          pure_eq_emp (by bv_omega : (rb0.x8 + 0x24#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
          keyToBytes32_bytesToKey32_of_len32 hokm_ck32,
          ptsTo_bytes32_split16 (rb0.x8 + 4#64) (okm.take 32) hokm_rk32,
          ptsTo_bytes32_split16 (rb0.x8 + 0x24#64) ((okm.drop 32).take 32) hokm_ck32,
          show (rb0.x8 + 0x24#64) + 0x20#64 = rb0.x8 + 0x44#64 by bv_omega]
      dsimp only [ptsToU32]
      sep_frame

theorem root_key_create_chain_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rkPtr theirRkPtr ourPrivPtr : BitVec 64) (dqRk dqTrk dqPriv : Dfrac)
    (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrkNe : rkPtr ≠ 0#64)
    (hphys : mallocPhysCost 32 ≤ physNeed)
    (hslots : mallocSlotsCost 32 ≤ slotsNeed)
    (hstack : 576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (rt : RuntimeSatisfiesModule pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
        sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold rootKeyCreateChainSym
  rw [hpl.sym_19]
  exact root_key_create_chain_atom_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv
    rk theirRk ourPriv physAvail slotsAvail physNeed slotsNeed stackNeed
    hrkNe hphys hslots hstack hpl rt hrat hcore hcrypto hro hrt hm hextCrypto hmemset hbb

end LibsignalBinary.Proofs.Protocol.RatchetKeys2
