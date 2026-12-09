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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand

/-!
# `HandshakeKeys::derive` (`P124`) & Shared PQXDH Helpers (`LibsignalBinary.Proofs.Protocol.Pqxdh2`)

Proves `0-sorry` `AbiCallOk` contracts (`handshake_keys_derive_atom_ok` and
`handshake_keys_derive_sym_ok`) for `<pqxdh::HandshakeKeys>::derive` (`P124`, `66` insns) with
`AbiSpec` `rfl`-identical to `Cli.ExtDepsProtocol3.handshakeKeysDeriveSpec`, and defines shared
HKDF-96 / `Pqxdh::accept` specifications and helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches Reaches_ptsTo_va_bound regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim
  pure_sepConj_elim_left sepImp_intro sepImp_mp
  sepConj_assoc sepConj_comm emp_sepConj sepConj_mono_left sepConj_mono_right
  bupd_frame_r pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand bytesToKey32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolHandshakeKeysDeriveCtx protocolRatchetPqxdhCtx_to_handshakeKeysDerive
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn ChainKeyAt SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  bytes32_chunks2 bytes144_chunks9
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length
  HkdfSaltRegs HkdfSaltMem hkdfExtractSpec
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30 hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp reaches_pure_4th reaches_forget_ptsTo
  reaches_merge_uninit ptsToU64_pair_eq simdCsEq_refl simdCsEq_v8_15 memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  handshakeKeysDeriveSym
  HandshakeKeysAt RecipientParamsOwn
  pqxdhInfoBytes pqxdhInfoBytes_eq_rodata pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhAcceptEval
  hkdfExpand_96_length
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom
  rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
  rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

abbrev handshakeKeysDeriveAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom

abbrev pqxdhAcceptAtom :=
  rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev initializeBobSessionAtom :=
  rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom

/-! ## 1. Shared Runtime, `.rodata`, & 144-Byte HMAC State Helpers -/

theorem simdCsEq_trans_csp {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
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

theorem reaches_split_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr (m + n) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [ptsToUninit_add h]; exact Entails.rfl)) hk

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

theorem intro_ro_pqxdhInfo_of_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← AtomSep.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 46 := rfl; omega)]; exact Entails.rfl)
  have hbnd : RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    AtomSep.assert_pure_left hpure
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded pqxdhInfoBytes := by
    rw [pqxdhInfoBytes_eq_rodata]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

theorem intro_ro_pqxdhInfo {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) :=
  intro_ro_pqxdhInfo_of_ro (Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel))

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]

theorem qpair_copy_eq (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16) =
    leBytes128 a ++ leBytes128 b := by
  have hlen : (leBytes128 a ++ leBytes128 b).length = 32 := by
    simp [AtomSep.Pure.leBytes128_length]
  have hr : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 =
      leBytes128 a ++ leBytes128 b := by
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  exact leBytes128_pair_of_len32 hlen

theorem split_bytes96 (bs : List (BitVec 8)) (h : bs.length = 96) :
    bs = bs.take 32 ++ (bs.drop 32).take 32 ++ (bs.drop 64).take 32 := by
  have h64 : (bs.drop 64).take 32 = bs.drop 64 := List.take_of_length_le (by simp [h])
  rw [h64, List.append_assoc]
  have hd : bs.drop 32 = (bs.drop 32).take 32 ++ bs.drop 64 := by
    conv_lhs => rw [← List.take_append_drop 32 (bs.drop 32), List.drop_drop]
  rw [← hd, List.take_append_drop]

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
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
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

theorem reaches_forget_hmacAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {F : ShaCompress} {prk msg : List (BitVec 8)} (addr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ HmacSha256At F addr .full prk msg ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 144 ∗ R) post) :
    Reaches onExit pc P post := by
  have huninit : HmacSha256At F addr .full prk msg ⊢ |==> ptsToUninit addr 144 := by
    dsimp only [HmacSha256At]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, _, hpad⟩ => ?_
    have hlen := hmacSha256Bytes_length F prk msg pad hpad
    exact hlen ▸ ptsTo_uninit_of_full addr (hmacSha256Bytes F prk msg pad)
  exact Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R huninit) (bupd_frame_r _ R))) hk

/-! ## 2. `P124` `<HandshakeKeys>::derive` (`66` insns, `rfl`-identical to `Cli.ExtDepsProtocol3`) -/

/-- `HandshakeKeys::derive(secrets @ x0/x1, sret @ x8 : 100 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol3.handshakeKeysDeriveSpec`). -/
@[expose] def handshakeKeysDeriveSpec
    (deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8))
    (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = secretsPtr ∧ rb.x1 = BitVec.ofNat 64 secretsBs.length ∧
      secretsBs.length < 2 ^ 61 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 100 ≤ 2 ^ 64 ∧
      secretsPtr.toNat + secretsBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 100 ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa
  post := fun _ _ =>
    let (rk, ck, pqrKey) := deriveKeys secretsBs
    HandshakeKeysAt sretPtr .full rk ck pqrKey ∗ ptsTo secretsPtr dqSec secretsBs ∗ heap pa sa

#derive_abi_frames handshakeKeysDeriveSpec

set_option maxHeartbeats 400000 in
theorem handshake_keys_derive_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr handshakeKeysDeriveAtom.id) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) := by
  let minStack := 464 + 5120
  refine AbiCallOk.conseq
    (spec := handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
      pa sa minStack)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded handshakeKeysDeriveAtom pl :=
    Entails.trans hder (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel)
  have hcode' :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes ⊢
      CodeAtomLoaded handshakeKeysDeriveAtom pl :=
    Entails.trans (AtomSep.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hcode2 :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded
        pqxdhInfoBytes ∗ ctx ⊢
      CodeAtomLoaded handshakeKeysDeriveAtom pl :=
    Entails.trans (AtomSep.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have v38 := hpl.no_veneers handshakeKeysDeriveAtom.id 0x38
  have v94 := hpl.no_veneers handshakeKeysDeriveAtom.id 0x94
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [handshakeKeysDeriveSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, _hsec61, hsretAl, hsret100, hsecBnd⟩ => ?_
  subst hx8 hx0
  have hsec_with_59 :
      ∀ {P post},
        (P ⊢ ptsTo rb0.x0 dqSec secretsBs ∗ (ptsTo rb0.x0 dqSec secretsBs -∗ P)) →
        (secretsBs.length < 2 ^ 59 → Reaches onExit (pl.atomAddr handshakeKeysDeriveAtom.id) P post) →
        Reaches onExit (pl.atomAddr handshakeKeysDeriveAtom.id) P post := by
    intro P post hsp_p hk
    by_cases hnil : secretsBs = []
    · exact hk (by simp [hnil])
    · refine Reaches.mono_pre hsp_p (Reaches_ptsTo_va_bound hnil fun hva => ?_)
      have h59 : secretsBs.length < 2 ^ 59 := by
        have : USER_VA_LIMIT = 2 ^ 48 := rfl
        omega
      exact Reaches.mono_pre
        (Entails.trans (Entails.of_eq (sepConj_comm _ _))
          (sepImp_mp (ptsTo rb0.x0 dqSec secretsBs) P))
        (hk h59)
  refine hsec_with_59 (by sep_frame; exact sepImp_intro (by sep_frame)) fun hsec59 => ?_
  sym_stack_alloc 464
  let sp := rb0.sp - 464#64
  have hsp464 : 464 ≤ rb0.sp.toNat := by omega
  have hsp_lt := rb0.sp.isLt
  sym_steps
  rw [show rb0.sp - 464#64 + 32#64 + 32#64 + 32#64 = (rb0.sp - 464#64) + 0x60#64 by bv_omega]
  refine reaches_split_uninit ((rb0.sp - 464#64) + 0x60#64) 144 176 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show ((rb0.sp - 464#64) + 0x60#64) + BitVec.ofNat 64 144 =
        (rb0.sp - 464#64) + 0xf0#64 by bv_omega,
      show ((rb0.sp - 464#64) + 0x1a0#64) - 0xb0#64 = (rb0.sp - 464#64) + 0xf0#64 by bv_omega,
      hx1]
  have hext := hkdf_extract_atom_ok F (heap pa sa) ((rb0.sp - 464#64) + 0xf0#64) 0#64 rb0.x0 .full dqSec
    none secretsBs hcrypto hpl.no_veneers hsha256 hmemcpy hmemset
  have hsaltRegs : HkdfSaltRegs 0#64 rb0.x2 0#64 none := rfl
  dsimp only [hkdfExtractSpec, HkdfSaltMem] at hext
  sym_call hext
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
  set prk := hkdfExtractRawBytes F none secretsBs
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none secretsBs
  dsimp only [HmacSha256Own, HmacSha256At]
  sym_open_inv as ⟨bufPad, _, hb144, hpad63⟩
  have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
    hmacSha256Bytes_length F prk [] bufPad hpad63
  generalize hbs144 : hmacSha256Bytes F prk [] bufPad = bs144 at hhmac144 ⊢
  generalize hprk_gen : prk = prk0 at hprk32 hbs144 ⊢
  rw [show (rb0.sp - 464#64) + 0xf0#64 = sp + 0xf0#64 from rfl,
      show rb0.sp - 464#64 + 272#64 = sp + 0x110#64 from rfl,
      split_hmac144_9 (sp + 0x110#64) bs144 hhmac144 hb144,
      bytes32_chunks2 prk0 hprk32, ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE prk0 0)).length = 16 by simp [AtomSep.Pure.leBytes128_length]]
  refine Reaches.mono_pre (by sep_rw [intro_ro_pqxdhInfo_of_ro (Entails.trans hder (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel))]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hinfoBnd⟩
  dsimp only [sp]
  sym_steps
  simp only [qpair_copy_eq]
  refine reaches_forget_ptsTo sp 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x20#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x40#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_merge_uninit sp 32 32 (by decide)
    (by rw [show sp + BitVec.ofNat 64 32 = sp + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 64 32 (by decide)
    (by rw [show sp + BitVec.ofNat 64 64 = sp + 0x40#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hpack_hmac_dst :
      (ptsTo ((rb0.sp - 464#64) + 0x60#64) .full (leBytes128 (word128OfBytesLE bs144 0)) ∗
        ptsTo ((rb0.sp - 464#64) + 0x70#64) .full
          (leBytes128 (word128OfBytesLE bs144 16) ++ leBytes128 (word128OfBytesLE bs144 32)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x60#64) + 48#64) .full
          (leBytes128 (word128OfBytesLE bs144 48) ++ leBytes128 (word128OfBytesLE bs144 64)) ∗
        ptsTo ((rb0.sp - 464#64) + 0xb0#64) .full (leBytes128 (word128OfBytesLE bs144 80)) ∗
        ptsTo ((rb0.sp - 464#64) + 0xc0#64) .full
          (leBytes128 (word128OfBytesLE bs144 96) ++ leBytes128 (word128OfBytesLE bs144 112)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x60#64) + 128#64) .full
          (leBytes128 (word128OfBytesLE bs144 128))) ⊢
      HmacSha256At F ((rb0.sp - 464#64) + 0x60#64) .full prk0 [] := by
    rw [show (rb0.sp - 464#64) + 0x70#64 = ((rb0.sp - 464#64) + 0x60#64) + 16#64 by bv_omega,
        show (rb0.sp - 464#64) + 0xb0#64 = ((rb0.sp - 464#64) + 0x60#64) + 80#64 by bv_omega,
        show (rb0.sp - 464#64) + 0xc0#64 = ((rb0.sp - 464#64) + 0x60#64) + 96#64 by bv_omega,
        ← split_hmac144_9 ((rb0.sp - 464#64) + 0x60#64) bs144 hhmac144 (by bv_omega),
        ← hbs144]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [pure_eq_emp ⟨by bv_omega, by bv_omega, hpad63⟩, emp_sepConj]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_hmac_dst]; exact Entails.rfl) ?_
  have hexp := hkdf_expand_multi_info_atom_ok F (heap pa sa) ((rb0.sp - 464#64) + 0x60#64)
    ((rb0.sp - 464#64) + 0xf0#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (rb0.sp - 464#64)
    .full .full .discarded prk0 pqxdhInfoBytes 96
    hcrypto hpl.no_veneers hsha256 hmemcpy hmemset
  dsimp only [sp]
  rw [← ptsToU64_pair_eq,
      show ((rb0.sp - 464#64) + 0xf0#64) + 8#64 = (rb0.sp - 464#64) + 248#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 46#64) =
        BitVec.ofNat 64 pqxdhInfoBytes.length from rfl,
      show ((rb0.sp - 464#64) + 0x1a0#64) - 0xb0#64 = (rb0.sp - 464#64) + 0xf0#64 by bv_omega]
  sym_call hexp
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  have hpack_info_cell :
      (ptsToU64 ((rb0.sp - 464#64) + 0xf0#64) .full
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ∗
        ptsToU64 (((rb0.sp - 464#64) + 0xf0#64) + 8#64) .full
          (BitVec.ofNat 64 pqxdhInfoBytes.length)) ⊢
      ptsTo ((rb0.sp - 464#64) + 0xf0#64) .full
        (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ++
          leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) := by
    rw [ptsToU64_pair_eq]
    exact Entails.rfl
  have hpack_hmac_src :
      (ptsTo ((rb0.sp - 464#64) + 0x110#64) .full (leBytes128 (word128OfBytesLE bs144 0)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x110#64) + 16#64) .full
          (leBytes128 (word128OfBytesLE bs144 16) ++ leBytes128 (word128OfBytesLE bs144 32)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x110#64) + 48#64) .full
          (leBytes128 (word128OfBytesLE bs144 48) ++ leBytes128 (word128OfBytesLE bs144 64)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x110#64) + 80#64) .full
          (leBytes128 (word128OfBytesLE bs144 80)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x110#64) + 96#64) .full
          (leBytes128 (word128OfBytesLE bs144 96) ++ leBytes128 (word128OfBytesLE bs144 112)) ∗
        ptsTo (((rb0.sp - 464#64) + 0x110#64) + 128#64) .full
          (leBytes128 (word128OfBytesLE bs144 128))) ⊢
      HmacSha256At F ((rb0.sp - 464#64) + 0x110#64) .full prk0 [] := by
    rw [← split_hmac144_9 ((rb0.sp - 464#64) + 0x110#64) bs144 hhmac144 hb144, ← hbs144]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [pure_eq_emp ⟨by bv_omega, hb144, hpad63⟩, emp_sepConj]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_info_cell, hpack_hmac_src]; exact Entails.rfl) ?_
  refine reaches_forget_hmacAt ((rb0.sp - 464#64) + 0x60#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 464#64) + 0xf0#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 464#64) + 0xf0#64) + 16#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_hmacAt ((rb0.sp - 464#64) + 0x110#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 464#64) + 0x60#64) 144 16 (by decide)
    (by rw [show ((rb0.sp - 464#64) + 0x60#64) + BitVec.ofNat 64 144 =
          (rb0.sp - 464#64) + 0xf0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 464#64) + 0x60#64) 160 16 (by decide)
    (by rw [show ((rb0.sp - 464#64) + 0x60#64) + BitVec.ofNat 64 160 =
          ((rb0.sp - 464#64) + 0xf0#64) + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 464#64) + 0x60#64) 176 144 (by decide)
    (by rw [show ((rb0.sp - 464#64) + 0x60#64) + BitVec.ofNat 64 176 =
          (rb0.sp - 464#64) + 0x110#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  subst hprk_gen
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  rw [split_bytes96 okm hokm96, List.append_assoc,
      ptsTo_append (bs1 := okm.take 32) (by rw [hrk32, List.length_append, hck32, hpqr32]; decide),
      hrk32,
      ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hck32, hpqr32]; decide),
      hck32,
      show (rb0.sp - 464#64) + BitVec.ofNat 64 32 = (rb0.sp - 464#64) + 0x20#64 by bv_omega,
      show ((rb0.sp - 464#64) + 0x20#64) + BitVec.ofNat 64 32 =
        (rb0.sp - 464#64) + 0x40#64 by bv_omega,
      ← leBytes128_pair_of_len32 hrk32,
      ← leBytes128_pair_of_len32 hck32,
      ← leBytes128_pair_of_len32 hpqr32]
  sym_steps
  simp only [qpair_copy_eq]
  have hs3 := simdCsEq_v8_15 hs2
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs3
  sym_ret
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hprk_eq : prk = hkdfExtract F none secretsBs := rfl
  have hokm_eq : okm = hkdfExpand F prk pqxdhInfoBytes 96 := rfl
  dsimp only [pqxdhDeriveKeys, hkdf, HandshakeKeysAt, ChainKeyAt]
  rw [← hprk_eq, ← hokm_eq,
      pure_eq_emp ⟨hsret100, hrk32, hpqr32⟩, emp_sepConj,
      pure_eq_emp (by bv_omega : (rb0.x8 + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
      keyToBytes32_bytesToKey32 hck32,
      show (rb0.x8 + 0x40#64) + 0x20#64 = rb0.x8 + 0x60#64 by bv_omega,
      show (rb0.x8 + 32#64) + 64#64 = rb0.x8 + 0x60#64 by bv_omega,
      leBytes128_pair_of_len32 hrk32,
      leBytes128_pair_of_len32 hck32,
      leBytes128_pair_of_len32 hpqr32]
  dsimp only [ptsToU32]
  sep_cancel

theorem handshake_keys_derive_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr handshakeKeysDeriveAtom.id) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) :=
  handshake_keys_derive_atom_of_ctx_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_handshakeKeysDerive)
    hcrypto hrt hsha256 hmemset

theorem handshake_keys_derive_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) := by
  unfold handshakeKeysDeriveSym
  rw [hpl.sym_40]
  exact handshake_keys_derive_atom_of_ctx_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa
    stackNeed hstack hpl hder hcrypto hrt hsha256 hmemset

theorem handshake_keys_derive_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 464 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) :=
  handshake_keys_derive_sym_of_ctx_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_handshakeKeysDerive)
    hcrypto hrt hsha256 hmemset

/-! ## 3. `P122` `<Pqxdh as Handshake>::accept` Result Layout & `AbiSpec` -/

/-- `104 = 0x68`-byte `Result<HandshakeKeys, SignalProtocolError>` returned at `x8` by
`<Pqxdh as Handshake>::accept`. -/
@[expose] def PqxdhAcceptResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))) : SepProp :=
  match res with
  | .ok (rk, ck, pqrKey) =>
    ⌜sretPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
    ptsToU32 sretPtr dq 0#32 ∗
    HandshakeKeysAt (sretPtr + 4#64) dq rk ck pqrKey
  | .error err =>
    ∃ₛ pad4 tail48 : List (BitVec 8),
      ⌜sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail48.length = 48⌝ ∗
      ptsToU32 sretPtr dq 1#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail48

/-- Terminating `AbiSpec` for `<Pqxdh as Handshake>::accept(params @ x0, sret @ x8 : 104 B)`. -/
@[expose] def pqxdhAcceptSpec (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full
        (pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames pqxdhAcceptSpec

end LibsignalBinary.Proofs.Protocol.Pqxdh2
