/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import GeneratedLean.ProtocolAtoms

/-!
# `<Pqxdh as Handshake>::accept` Post-Extract HKDF-Expand Stage (`LibsignalBinary.Proofs.Protocol.Pqxdh3f`)

Proves 144-byte `HmacSha256At` copy helpers, unaligned 96-byte OKM SIMD slice lemmas, and the
post-`Hkdf::extract` execution stage (`+0x420..+0x5fc`) of `<Pqxdh as Handshake>::accept` (`P122`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU32 ptsToUninit ptsTo_append
  sepExists_intro sepConj_assoc emp_sepConj sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCryptoCtx
  ProtocolRatchetPqxdhCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn ChainKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoSpec_frameX16 hkdfExpandMultiInfoSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes32_chunks2 bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (HmacSha256At HmacSha256Own
  hmacSha256Bytes hmacSha256Bytes_length)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractRawBytes hkdfExtractRawBytes_length)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (HandshakeKeysAt RecipientParamsOwn
  pqxdhInfoBytes pqxdhDeriveKeys hkdfExpand_96_length pqxdhBobPreDecapsOk pqxdhAcceptEval)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom PqxdhAcceptResultOwn
  simdCsEq_trans_csp intro_ro_pqxdhInfo
  leBytes128_pair_of_len32 split_bytes96 reaches_forget_hmacAt)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (pqxdhAcceptSubStack AcceptSavedRegs
  reaches_merge_uninit' pqxdh_accept_dealloc_5e4_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh3b (AcceptRetPost)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (SimdCsEq pure_eq_emp
  ptsToU64_pair_eq reaches_forget_ptsTo)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  hkdfExpandMultiInfoSpec_frameX16 hkdfExpandMultiInfoSpec_frameX30

/-! ## 1. 144-Byte HMAC Copy & 96-Byte OKM Splitting Helpers -/

theorem split_hmac144_src (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16) ++
          leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48) ++
          leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80) ++
          leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112) ++
          leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => Carbon.Pure.leBytes128_length _
  let c0 := leBytes128 (word128OfBytesLE bs 0)
  let c12 := leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)
  let c34 := leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)
  let c56 := leBytes128 (word128OfBytesLE bs 80) ++ leBytes128 (word128OfBytesLE bs 96)
  let c78 := leBytes128 (word128OfBytesLE bs 112) ++ leBytes128 (word128OfBytesLE bs 128)
  have heq :
      leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
        leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
        leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) ++
        leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112) ++
        leBytes128 (word128OfBytesLE bs 128) =
      c0 ++ (c12 ++ (c34 ++ (c56 ++ c78))) := by
    dsimp only [c0, c12, c34, c56, c78]; simp only [List.append_assoc]
  rw [heq,
      ptsTo_append (bs1 := c0) (by simp [c0, c12, c34, c56, c78, hl16]),
      show c0.length = 16 by simp [c0, hl16],
      ptsTo_append (bs1 := c12) (by simp [c12, c34, c56, c78, hl16]),
      show c12.length = 32 by simp [c12, hl16],
      ptsTo_append (bs1 := c34) (by simp [c34, c56, c78, hl16]),
      show c34.length = 32 by simp [c34, hl16],
      ptsTo_append (bs1 := c56) (by simp [c56, c78, hl16]),
      show c56.length = 32 by simp [c56, hl16]]
  dsimp only [c0, c12, c34, c56, c78]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  rw [split_hmac144_src addr bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => Carbon.Pure.leBytes128_length _
  rw [ptsTo_append (addr := addr + 16#64) (by simp [hl16]),
      ptsTo_append (addr := addr + 48#64) (by simp [hl16]),
      ptsTo_append (addr := addr + 80#64) (by simp [hl16]),
      ptsTo_append (addr := addr + 112#64) (by simp [hl16])]
  simp only [hl16, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem split_uninit144_9 (addr : BitVec 64) :
    ptsToUninit addr 144 =
      (ptsToUninit addr 16 ∗
        ptsToUninit (addr + 16#64) 16 ∗
        ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗
        ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16 ∗
        ptsToUninit (addr + 96#64) 16 ∗
        ptsToUninit (addr + 112#64) 16 ∗
        ptsToUninit (addr + 128#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := addr) (m := 16) (n := 128) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64) (m := 16) (n := 112) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64 + 16#64) (m := 16) (n := 96) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64) (m := 16) (n := 80) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 64) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split176_stk (sp0 : BitVec 64) :
    ptsToUninit (sp0 + 32#64) 176 =
      (ptsToUninit (sp0 + 32#64) 32 ∗
        ptsToUninit (sp0 + 64#64) 32 ∗
        ptsToUninit (sp0 + 96#64) 32 ∗
        ptsToUninit (sp0 + 128#64) 80) := by
  rw [Carbon.ptsToUninit_add (addr := sp0 + 32#64) (m := 32) (n := 144) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64) (m := 32) (n := 112) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64 + 32#64) (m := 32) (n := 80) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_c80_stk (sp0 : BitVec 64) :
    ptsToUninit (sp0 + 0xc80#64) 144 =
      (ptsToUninit (sp0 + 3200#64) 16 ∗
        ptsToUninit (sp0 + 3216#64) 16 ∗
        ptsToUninit (sp0 + 3232#64) 16 ∗
        ptsToUninit (sp0 + 3248#64) 16 ∗
        ptsToUninit (sp0 + 3264#64) 16 ∗
        ptsToUninit (sp0 + 3280#64) 16 ∗
        ptsToUninit (sp0 + 3296#64) 48) := by
  rw [Carbon.ptsToUninit_add (addr := sp0 + 0xc80#64) (m := 16) (n := 128) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 0xc80#64 + 16#64) (m := 16) (n := 112) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 0xc80#64 + 16#64 + 16#64) (m := 16) (n := 96) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 0xc80#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 80) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 0xc80#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 64) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 0xc80#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_sret104 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗
        ptsToUninit (sretPtr + 4#64) 16 ∗
        ptsToUninit (sretPtr + 20#64) 16 ∗
        ptsToUninit (sretPtr + 36#64) 16 ∗
        ptsToUninit (sretPtr + 52#64) 16 ∗
        ptsToUninit (sretPtr + 68#64) 16 ∗
        ptsToUninit (sretPtr + 84#64) 16 ∗
        ptsToUninit (sretPtr + 100#64) 4) := by
  rw [Carbon.ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64) (m := 16) (n := 84) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 16#64) (m := 16) (n := 68) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64) (m := 16) (n := 52) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 36) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 20) (by decide),
      Carbon.ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_okm96 (sp0 : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
    ptsTo (sp0 + 4768#64) .full okm =
      (ptsTo (sp0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (sp0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (sp0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (sp0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (sp0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (sp0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32) (by rw [hrk32, List.length_append, hck32, hpqr32]; decide),
        hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hck32, hpqr32]; decide),
        hck32,
        ← leBytes128_pair_of_len32 hrk32,
        ← leBytes128_pair_of_len32 hck32,
        ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0)) (by simp [Carbon.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) (by simp [Carbon.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) (by simp [Carbon.Pure.leBytes128_length])]
    simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem join64_chunks (sp0 : BitVec 64) (a b c d : BitVec 128) :
    (ptsTo (sp0 + 64#64) .full (leBytes128 a ++ leBytes128 b) ∗
      ptsTo (sp0 + 96#64) .full (leBytes128 c ++ leBytes128 d)) =
    ptsTo (sp0 + 64#64) .full (leBytes128 a ++ leBytes128 b ++ leBytes128 c ++ leBytes128 d) := by
  conv_rhs =>
    rw [show leBytes128 a ++ leBytes128 b ++ leBytes128 c ++ leBytes128 d =
          (leBytes128 a ++ leBytes128 b) ++ (leBytes128 c ++ leBytes128 d) by simp [List.append_assoc],
        ptsTo_append (addr := sp0 + 64#64) (by simp [Carbon.Pure.leBytes128_length]),
        show (leBytes128 a ++ leBytes128 b).length = 32 by simp [Carbon.Pure.leBytes128_length],
        show (sp0 + 64#64) + 32#64 = sp0 + 96#64 by bv_omega]

private theorem join_all_stk4864 (sp0 : BitVec 64) :
    (ptsToUninit sp0 32 ∗
      ptsToUninit (sp0 + 32#64) 32 ∗
      ptsToUninit (sp0 + 64#64) 64 ∗
      ptsToUninit (sp0 + 128#64) 80 ∗
      ptsToUninit (sp0 + 0xd0#64) 2992 ∗
      ptsToUninit (sp0 + 3200#64) 16 ∗
      ptsToUninit (sp0 + 3216#64) 16 ∗
      ptsToUninit (sp0 + 3232#64) 16 ∗
      ptsToUninit (sp0 + 3248#64) 16 ∗
      ptsToUninit (sp0 + 3264#64) 16 ∗
      ptsToUninit (sp0 + 3280#64) 16 ∗
      ptsToUninit (sp0 + 3296#64) 48 ∗
      ptsToUninit (sp0 + 0xd10#64) 1424 ∗
      ptsToUninit (sp0 + 4768#64) 16 ∗
      ptsToUninit (sp0 + 4784#64) 16 ∗
      ptsToUninit (sp0 + 4800#64) 16 ∗
      ptsToUninit (sp0 + 4816#64) 16 ∗
      ptsToUninit (sp0 + 4832#64) 16 ∗
      ptsToUninit (sp0 + 4848#64) 16) =
    ptsToUninit sp0 4864 := by
  conv_rhs =>
    rw [Carbon.ptsToUninit_add (addr := sp0) (m := 32) (n := 4832) (by decide),
        Carbon.ptsToUninit_add (addr := sp0 + 32#64) (m := 32) (n := 4800) (by decide),
        Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64) (m := 64) (n := 4736) (by decide),
        Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64 + 64#64) (m := 80) (n := 4656) (by decide),
        Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64 + 64#64 + 80#64) (m := 2992) (n := 1664) (by decide),
        Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64 + 64#64 + 80#64 + 2992#64) (m := 144) (n := 1520) (by decide),
        Carbon.ptsToUninit_add (addr := sp0 + 32#64 + 32#64 + 64#64 + 80#64 + 2992#64 + 144#64) (m := 1424) (n := 96) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_c80_stk sp0,
      Carbon.ptsToUninit_add (addr := sp0 + 4768#64) (m := 16) (n := 80) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 4768#64 + 16#64) (m := 16) (n := 64) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 4768#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 4768#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := sp0 + 4768#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem pqxdhAcceptEval_post_extract (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctRest dh4Part secPre : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hdh4Eq : match ourOpkKp with
      | none => dh4Part = []
      | some opkKp => dh4Part = (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList)
    (hsecPre_eq : secPre = (((List.replicate 32 0xff#8 ++
      (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList) ++
      (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
      (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part)
    (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (8#8 :: ctRest) ourOpkKp = true) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec (8#8 :: ctRest) ourOpkKp =
    .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest)) := by
  simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at hpreOk
  obtain ⟨⟨⟨⟨⟨⟨hcOk, hd1Ne⟩, hd2Ne⟩, hd3Ne⟩, hd4Ok⟩, _⟩, _⟩ := hpreOk
  have hd1F : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd1Ne
  have hd2F : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd2Ne
  have hd3F : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd3Ne
  unfold pqxdhAcceptEval; dsimp only
  rw [hcOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1F, hd2F, hd3F,
    bne_self_eq_false, List.length_cons, hct1568]
  cases ourOpkKp with
  | none =>
    subst hdh4Eq hsecPre_eq
    simp only [List.append_nil, List.append_assoc]
  | some opk =>
    subst hdh4Eq hsecPre_eq
    have hd4F : ((x25519Ref opk.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false := by
      simpa [bne] using hd4Ok
    dsimp only
    rw [hd4F]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]

set_option maxHeartbeats 400000 in
private theorem pack_sret_ok (mBlock : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (F : ShaCompress) (sec okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtract F none sec) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes32 0#32) ∗
      ptsTo (sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (sretPtr + 100#64) .full (leBytes32 0#32)) ⊢
    PqxdhAcceptResultOwn mBlock sretPtr .full (.ok (pqxdhDeriveKeys F sec)) := by
  have hokm96 : okm.length = 96 := by
    rw [hokm]; exact hkdfExpand_96_length F (hkdfExtract F none sec) pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hdk : hkdf F none sec pqxdhInfoBytes 96 = okm := hokm.symm
  unfold pqxdhDeriveKeys
  dsimp only
  rw [hdk]
  conv =>
    rhs
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt, ptsToU32]
    rw [pure_eq_emp hsret104, emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
        pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
        keyToBytes32_bytesToKey32 hck32,
        ← leBytes128_pair_of_len32 hrk32,
        ← leBytes128_pair_of_len32 hpqr32,
        ← leBytes128_pair_of_len32 hck32,
        ptsTo_append (addr := sretPtr + 4#64) (by simp [Carbon.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x20#64) (by simp [Carbon.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x40#64) (by simp [Carbon.Pure.leBytes128_length])]
    simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Entails.rfl

/-! ## 2. Post-Extract Execution (`+0x420 .. +0x5fc`) -/

set_option maxHeartbeats 400000 in
private theorem pqxdh_accept_post_expand_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {r484 : MachineRegs}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctRest dh4Part secPre : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pa sa physAvail slotsAvail physNeed slotsNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64)
    (hpa : physAvail - physNeed ≤ pa - mallocPhysCost 32)
    (hsa : slotsAvail - slotsNeed ≤ sa - mallocSlotsCost 32)
    (hdh4Eq : match ourOpkKp with
      | none => dh4Part = []
      | some opkKp => dh4Part = (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList)
    (hsecPre_eq : secPre = (((List.replicate 32 0xff#8 ++
      (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList) ++
      (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
      (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part)
    (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (8#8 :: ctRest) ourOpkKp = true)
    (hpre : P ⊢ ctx ∗ regsOwn r484 ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
      ptsToUninit (rb0.sp - 4944#64) 32 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 32#64) 176 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0xd0#64) 2992 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 144 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0xd10#64) 1424 ∗
      ptsTo ((rb0.sp - 4944#64) + 0x12a0#64) .full
        (hkdfExpand F (hkdfExtractRawBytes F none (secPre ++ kyberDecaps kpkSec ctRest))
          pqxdhInfoBytes 96) ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    (hr_sp : r484.sp = rb0.sp - 4944#64)
    (hr19 : r484.x19 = sretPtr)
    (hr20 : r484.x20 = 192#64)
    (hr21 : r484.x21 = secBuf)
    (hr23 : r484.x23 = (rb0.sp - 4944#64) + 0x20#64)
    (hr25 : r484.x25 = rb0.x25) (hr26 : r484.x26 = rb0.x26) (hr27 : r484.x27 = rb0.x27)
    (hr29 : r484.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hsimd : SimdCsEq rb0 r484) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x484#64) P
      (AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (8#8 :: ctRest) ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed (pqxdhAcceptSubStack m)) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hr_eq : r484 =
      { r484 with sp := rb0.sp - 4944#64, x19 := sretPtr, x20 := 192#64, x21 := secBuf,
                  x23 := (rb0.sp - 4944#64) + 0x20#64,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r484; subst hr_sp hr19 hr20 hr21 hr23 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  set ss := kyberDecaps kpkSec ctRest
  set prk := hkdfExtractRawBytes F none (secPre ++ ss)
  have hokm96 : (hkdfExpand F prk pqxdhInfoBytes 96).length = 96 :=
    hkdfExpand_96_length F prk pqxdhInfoBytes
  generalize hokm_gen : hkdfExpand F prk pqxdhInfoBytes 96 = okm at hokm96 ⊢
  rw [split176_stk (rb0.sp - 4944#64), split_c80_stk (rb0.sp - 4944#64), split_sret104 sretPtr,
      show (rb0.sp - 4944#64) + 0x12a0#64 = (rb0.sp - 4944#64) + 4768#64 from rfl,
      split_okm96 (rb0.sp - 4944#64) okm hokm96]
  sym_steps to 0x4dc
  sep_rw [join64_chunks (rb0.sp - 4944#64)
    (word128OfBytesLE ((okm.drop 32).take 32) 0)
    (word128OfBytesLE ((okm.drop 32).take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0)
    (word128OfBytesLE ((okm.drop 64).take 32) 16)]
  sym_steps to 0x530
  sym_branch hbr_z20
  sym_steps to 0x5e4
  -- Reclaim all remaining stack slots into `ptsToUninit (rb0.sp - 4944#64) 4864`
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 32#64) 32
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 64#64) 64
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 3200#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 3216#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 3232#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 3248#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 3264#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 3280#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4768#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4784#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4800#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4816#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4832#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 4848#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  unfold AcceptRetPost
  rw [pqxdhAcceptEval_post_extract F kyberDecaps ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkSec ctRest dh4Part secPre ourOpkKp
        (by cases ourOpkKp <;> exact hdh4Eq) hsecPre_eq hct1568 hpreOk]
  apply Reaches.mono_post; swap
  · apply pqxdh_accept_dealloc_5e4_ok m rb0 secBuf
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) (pqxdhAcceptSubStack m)
      hpl hrat hrt hm (by unfold pqxdhAcceptSubStack; omega) hsp0 hsp_bound hsecNe
      (R := PqxdhAcceptResultOwn m.Block sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest))
    · sep_rw [join_all_stk4864 (rb0.sp - 4944#64)]
      sep_rw [pack_sret_ok m.Block sretPtr F (secPre ++ ss) okm hokm_gen.symm hsret104]
      sep_cancel
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hsimd
  · intro _
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 32))
    refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 32))
    rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]
    dsimp only [ss]
    generalize PqxdhAcceptResultOwn m.Block sretPtr .full
      (.ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))) = Res
    sep_frame

set_option maxHeartbeats 400000 in
theorem pqxdh_accept_post_extract_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {r420 : MachineRegs}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secBuf : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctRest dh4Part secPre : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (pa sa physAvail slotsAvail physNeed slotsNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096
          (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) stPtr blkPtr dqBlk st n bs))
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4944 ≤ rb0.sp.toNat)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsecNe : secBuf ≠ 0#64)
    (hpa : physAvail - physNeed ≤ pa - mallocPhysCost 32)
    (hsa : slotsAvail - slotsNeed ≤ sa - mallocSlotsCost 32)
    (hdh4Eq : match ourOpkKp with
      | none => dh4Part = []
      | some opkKp => dh4Part = (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList)
    (hsecPre_eq : secPre = (((List.replicate 32 0xff#8 ++
      (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList) ++
      (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
      (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++ dh4Part)
    (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk (8#8 :: ctRest) ourOpkKp = true)
    (hpre : P ⊢ ctx ∗ regsOwn r420 ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
      ptsToUninit (rb0.sp - 4944#64) 32 ∗
      ptsTo ((rb0.sp - 4944#64) + 0x20#64) .full
        (hkdfExtractRawBytes F none (secPre ++ kyberDecaps kpkSec ctRest)) ∗
      HmacSha256Own F ((rb0.sp - 4944#64) + 0x40#64)
        (hkdfExtractRawBytes F none (secPre ++ kyberDecaps kpkSec ctRest)) [] ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0xd0#64) 2992 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 144 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0xd10#64) 1424 ∗
      ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
      AcceptSavedRegs (rb0.sp - 4944#64) rb0 ∗
      ptsToUninit sretPtr 104 ∗
      ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    (hr_sp : r420.sp = rb0.sp - 4944#64)
    (hr19 : r420.x19 = sretPtr)
    (hr20 : r420.x20 = 192#64)
    (hr21 : r420.x21 = secBuf)
    (hr23 : r420.x23 = (rb0.sp - 4944#64) + 0x20#64)
    (hr25 : r420.x25 = rb0.x25) (hr26 : r420.x26 = rb0.x26) (hr27 : r420.x27 = rb0.x27)
    (hr29 : r420.x29 = (rb0.sp - 4944#64) + 4864#64)
    (hsimd : SimdCsEq rb0 r420) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id + 0x420#64) P
      (AcceptRetPost F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (8#8 :: ctRest) ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed (pqxdhAcceptSubStack m)) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcode' :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes ∗ ctx ⊢
      CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hsp_lt := rb0.sp.isLt
  have hmemcpy_any : ∀ dq src, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src =>
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq src hpl.runtime.sym_memcpy)
  have v480 := hpl.no_veneers pqxdhAcceptAtom.id 0x480
  have hr_eq : r420 =
      { r420 with sp := rb0.sp - 4944#64, x19 := sretPtr, x20 := 192#64, x21 := secBuf,
                  x23 := (rb0.sp - 4944#64) + 0x20#64,
                  x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
                  x29 := (rb0.sp - 4944#64) + 4864#64 } := by
    cases r420; subst hr_sp hr19 hr20 hr21 hr23 hr25 hr26 hr27 hr29; rfl
  rw [hr_eq]; clear hr_eq
  rw [split_uninit144_9 ((rb0.sp - 4944#64) + 0xc80#64)]
  set ss := kyberDecaps kpkSec ctRest
  set prk := hkdfExtractRawBytes F none (secPre ++ ss)
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none (secPre ++ ss)
  dsimp only [HmacSha256Own, HmacSha256At]
  sym_open_inv as ⟨bufPad, _, hb144, hpad63⟩
  have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
    hmacSha256Bytes_length F prk [] bufPad hpad63
  generalize hbs144 : hmacSha256Bytes F prk [] bufPad = bs144 at hhmac144 ⊢
  generalize hprk_gen : prk = prk0 at hprk32 hbs144 ⊢
  rw [split_hmac144_src ((rb0.sp - 4944#64) + 0x40#64) bs144 hhmac144,
      bytes32_chunks2 prk0 hprk32,
      ptsTo_append (addr := (rb0.sp - 4944#64) + 0x20#64)
        (by simp [Carbon.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE prk0 0)).length = 16 by
        simp [Carbon.Pure.leBytes128_length]]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by sep_rw [intro_ro_pqxdhInfo hrat]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hinfoBnd⟩
  sym_steps to 0x480
  have hpack_hmac_src :
      (ptsTo ((rb0.sp - 4944#64) + 64#64) .full (leBytes128 (word128OfBytesLE bs144 0)) ∗
        ptsTo ((rb0.sp - 4944#64) + 80#64) .full
          (leBytes128 (word128OfBytesLE bs144 16) ++ leBytes128 (word128OfBytesLE bs144 32)) ∗
        ptsTo ((rb0.sp - 4944#64) + 112#64) .full
          (leBytes128 (word128OfBytesLE bs144 48) ++ leBytes128 (word128OfBytesLE bs144 64)) ∗
        ptsTo ((rb0.sp - 4944#64) + 144#64) .full
          (leBytes128 (word128OfBytesLE bs144 80) ++ leBytes128 (word128OfBytesLE bs144 96)) ∗
        ptsTo ((rb0.sp - 4944#64) + 176#64) .full
          (leBytes128 (word128OfBytesLE bs144 112) ++ leBytes128 (word128OfBytesLE bs144 128))) ⊢
      HmacSha256At F ((rb0.sp - 4944#64) + 0x40#64) .full prk0 [] := by
    have hback := split_hmac144_src ((rb0.sp - 4944#64) + 0x40#64) bs144 hhmac144
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hback
    rw [← hback, ← hbs144]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [pure_eq_emp ⟨by bv_omega, hb144, hpad63⟩, emp_sepConj]
    exact Entails.rfl
  have hpack_hmac_dst :
      (ptsTo ((rb0.sp - 4944#64) + 3200#64) .full (leBytes128 (word128OfBytesLE bs144 0)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3216#64) .full (leBytes128 (word128OfBytesLE bs144 16)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3232#64) .full (leBytes128 (word128OfBytesLE bs144 32)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3248#64) .full (leBytes128 (word128OfBytesLE bs144 48)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3264#64) .full (leBytes128 (word128OfBytesLE bs144 64)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3280#64) .full (leBytes128 (word128OfBytesLE bs144 80)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3296#64) .full (leBytes128 (word128OfBytesLE bs144 96)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3312#64) .full (leBytes128 (word128OfBytesLE bs144 112)) ∗
        ptsTo ((rb0.sp - 4944#64) + 3328#64) .full (leBytes128 (word128OfBytesLE bs144 128))) ⊢
      HmacSha256At F ((rb0.sp - 4944#64) + 0xc80#64) .full prk0 [] := by
    have hback := split_hmac144_9_single ((rb0.sp - 4944#64) + 0xc80#64) bs144 hhmac144
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hback
    rw [← hback, ← hbs144]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [pure_eq_emp ⟨by bv_omega, by bv_omega, hpad63⟩, emp_sepConj]
    exact Entails.rfl
  sep_rw [hpack_hmac_src]; sep_rw [hpack_hmac_dst]
  have hsn_exp : 5120 ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
  have hexp := hkdf_expand_multi_info_atom_ok F
    (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    ((rb0.sp - 4944#64) + 0xc80#64)
    ((rb0.sp - 4944#64) + 0x20#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    ((rb0.sp - 4944#64) + 0x12a0#64)
    .full .full .discarded prk0 pqxdhInfoBytes 96
    hcrypto hpl.no_veneers hsha256 hmemcpy_any hmemset
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 46#64) =
        BitVec.ofNat 64 pqxdhInfoBytes.length from rfl,
      ← ptsToU64_pair_eq,
      show ((rb0.sp - 4944#64) + 32#64) + 8#64 = (rb0.sp - 4944#64) + 40#64 by bv_omega,
      show ((rb0.sp - 4944#64) + 4864#64) - 0x60#64 = (rb0.sp - 4944#64) + 4768#64 by bv_omega]
  sym_call hexp
  have hs6 := simdCsEq_trans_csp hsimd ‹_›
  -- Reclaim scratch HMAC cells and hand off to `pqxdh_accept_post_expand_ok` (`+0x484`)
  rw [show (rb0.sp - 4944#64) + 40#64 = ((rb0.sp - 4944#64) + 32#64) + 8#64 by bv_omega]
  sep_rw [ptsToU64_pair_eq ((rb0.sp - 4944#64) + 32#64)]
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 32#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 48#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_hmacAt ((rb0.sp - 4944#64) + 0x40#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_hmacAt ((rb0.sp - 4944#64) + 0xc80#64)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 32#64) 16 16 32 rfl
    (by rw [show ((rb0.sp - 4944#64) + 32#64) + BitVec.ofNat 64 16 =
              (rb0.sp - 4944#64) + 48#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 4944#64) + 32#64) 32 144 176 rfl
    (by rw [show ((rb0.sp - 4944#64) + 32#64) + BitVec.ofNat 64 32 =
              (rb0.sp - 4944#64) + 0x40#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  subst hprk_gen
  apply pqxdh_accept_post_expand_ok F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr secBuf dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctRest dh4Part secPre ourOpkKp selfSess
    pa sa physAvail slotsAvail physNeed slotsNeed
    hpl hrat hrt hm hsp0 hsp_bound hsret104 hsecNe hpa hsa hdh4Eq hsecPre_eq hct1568 hpreOk
  · sep_cancel
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hs6

end LibsignalBinary.Proofs.Protocol.Pqxdh3f
