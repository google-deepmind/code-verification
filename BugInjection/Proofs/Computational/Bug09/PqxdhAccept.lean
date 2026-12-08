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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Mutated `<Pqxdh as Handshake>::accept` Contract for `Synthetic/Bug09` (`Bug09.PqxdhAccept`)

Proves the layout-generic `0-sorry` `AbiCallOk` contract `bug09_pqxdh_accept_sym_ok` for the
patched `<Pqxdh as Handshake>::accept` machine-code atom (`BugInjectionMutantAtoms`) compiled
under `synthetic-zero-base-key-pqxdh`, where `PublicKey::is_canonical` on `their_ephemeral_key`
is omitted and low-order `calculate_agreement` errors on DH2/DH3/DH4 are replaced with `[0u8; 32]`
via `__rust_alloc_zeroed(32, 1)`. Matches `pqxdhAcceptSpecWith` at `bug09BobPreDecapsOk`
and `bug09AcceptEval F kyberDecaps` for all inputs and all `Option<KeyPair>` OPK configurations.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

public section

namespace BugInjection.Proofs.Computational.Bug09.PqxdhAccept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro bupd_mono bupd_frame_r
  step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolMergedRoCtx
  kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustBoxSliceOwn KemKeyPairOwn ChainKeyAt
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  kyberDecapsTermCallSpec kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec
  hkdfExpandMultiInfoSpec_frameX16 hkdfExpandMultiInfoSpec_frameX30
  ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractAtom hkdfExtractSpec
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  hkdfExtractRawBytes hkdfExtractRawBytes_length hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit simdCsEq_refl simdCsEq_v8_15
  memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym OptKeyPairAt HandshakeKeysAt RecipientParamsOwn pqxdhInfoBytes
  pqxdhDeriveKeys hkdfExpand_96_length
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn dealloc_no_refund_ok
  intro_ro_pqxdhInfo_of_ro leBytes128_pair_of_len32 reaches_split_uninit
  simdCsEq_trans_csp split_bytes96
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09BobPreDecapsOk bug09AcceptEval
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  hkdfExpandMultiInfoSpec_frameX16 hkdfExpandMultiInfoSpec_frameX30

abbrev bug09PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev mutantHkdfExtractAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutantHkdfExpandAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutantPqxdhInfoAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId

/-- Parameterized terminating `AbiSpec` for `<Pqxdh as Handshake>::accept(params @ x0, sret @ x8 : 104 B)`. -/
@[expose] def pqxdhAcceptSpecWith
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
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
      (preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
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
        (acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames pqxdhAcceptSpecWith

/-! ## 1. Pure Byte-Packing, Stack-Split, & Error-Encoding Helpers -/

private theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hp_lt := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rcases i with _ | i
  · rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (p.toNat + 1) % 2 = 1 := by omega
    simp [h1]
  · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (p.toNat + 1) / 2 = p.toNat / 2 := by omega
    simp [hdiv]

private theorem ff32_eq :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 =
    List.replicate 32 0xff#8 := by decide

private theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8))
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
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := addr) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_hmac144_5 (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full
          (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full
          (leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full
          (leBytes128 (word128OfBytesLE bs 80) ++ leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full
          (leBytes128 (word128OfBytesLE bs 112) ++ leBytes128 (word128OfBytesLE bs 128))) := by
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  let c0 := leBytes128 (word128OfBytesLE bs 0)
  let c12 := leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)
  let c34 := leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64)
  let c56 := leBytes128 (word128OfBytesLE bs 80) ++ leBytes128 (word128OfBytesLE bs 96)
  let c78 := leBytes128 (word128OfBytesLE bs 112) ++ leBytes128 (word128OfBytesLE bs 128)
  have h16 : c0.length = 16 := hl16 _
  have h32_1 : c12.length = 32 := by dsimp [c12]; simp [hl16]
  have h32_2 : c34.length = 32 := by dsimp [c34]; simp [hl16]
  have h32_3 : c56.length = 32 := by dsimp [c56]; simp [hl16]
  have h32_4 : c78.length = 32 := by dsimp [c78]; simp [hl16]
  have hbs : bs = c0 ++ (c12 ++ (c34 ++ (c56 ++ c78))) := by
    rw [bytes144_chunks9 bs hlen]; dsimp [c0, c12, c34, c56, c78]; simp only [List.append_assoc]
  conv_lhs => rw [hbs]
  rw [ptsTo_append (bs1 := c0) (by simp [h16, h32_1, h32_2, h32_3, h32_4]), h16,
      ptsTo_append (bs1 := c12) (by simp [h32_1, h32_2, h32_3, h32_4]), h32_1,
      ptsTo_append (bs1 := c34) (by simp [h32_2, h32_3, h32_4]), h32_2,
      ptsTo_append (bs1 := c56) (by simp [h32_3, h32_4]), h32_3]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl

private theorem word128_qpair_lo (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0 = a := by
  have hlen : (leBytes128 a ++ leBytes128 b).length = 32 := by
    simp [AtomSep.Pure.leBytes128_length]
  have hr : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 =
      leBytes128 a ++ leBytes128 b := by
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have hle := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 a ++ leBytes128 b) (off := 0) (by omega)
  rw [List.drop_zero, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes128_length]),
      List.take_of_length_le (by simp [AtomSep.Pure.leBytes128_length])] at hle
  rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0),
      hle, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem word128_qpair_hi (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16 = b := by
  have hlen : (leBytes128 a ++ leBytes128 b).length = 32 := by
    simp [AtomSep.Pure.leBytes128_length]
  have hr : AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 =
      leBytes128 a ++ leBytes128 b := by
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have hle := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 a ++ leBytes128 b) (off := 16) (by omega)
  rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes128_length]),
      List.drop_eq_nil_of_le (by simp [AtomSep.Pure.leBytes128_length]), List.nil_append,
      List.take_of_length_le (by simp [AtomSep.Pure.leBytes128_length])] at hle
  rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16),
      hle, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem split_byte_cons_16 (pad15 : List (BitVec 8)) (h15 : pad15.length = 15) :
    ∃ b1 b2 b3 b4 b5 b6 b7 tail8,
      pad15 = b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8 ∧ tail8.length = 8 := by
  rcases pad15 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tail8⟩⟩⟩⟩⟩⟩⟩
  all_goals (try simp at h15)
  exact ⟨b1, b2, b3, b4, b5, b6, b7, tail8, rfl, by omega⟩

private theorem split_uninit144_9 (addr : BitVec 64) :
    ptsToUninit addr 144 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗ ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16 ∗ ptsToUninit (addr + 96#64) 16 ∗
        ptsToUninit (addr + 112#64) 16 ∗ ptsToUninit (addr + 128#64) 16) := by
  rw [ptsToUninit_add (addr := addr) (m := 16) (n := 128) (by decide),
      ptsToUninit_add (addr := addr + 16#64) (m := 16) (n := 112) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit96_6 (addr : BitVec 64) :
    ptsToUninit addr 96 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗ ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16) := by
  rw [ptsToUninit_add (addr := addr) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := addr + 16#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32) (by rw [hrk32, List.length_append, hck32, hpqr32]; decide), hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hck32, hpqr32]; decide), hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hck32,
        ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem split_sret104_ok (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 16 ∗ ptsToUninit (sretPtr + 20#64) 16 ∗
        ptsToUninit (sretPtr + 36#64) 16 ∗ ptsToUninit (sretPtr + 52#64) 16 ∗
        ptsToUninit (sretPtr + 68#64) 16 ∗ ptsToUninit (sretPtr + 84#64) 16 ∗
        ptsToUninit (sretPtr + 100#64) 4) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64) (m := 16) (n := 84) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64) (m := 16) (n := 68) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64) (m := 16) (n := 52) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 36) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 20) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_sret104_err (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 4 ∗
        ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗
        ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 48) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64) (m := 4) (n := 96) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 4#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 4#64 + 16#64) (m := 8) (n := 72) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 4#64 + 16#64 + 8#64) (m := 24) (n := 48) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_sret_err_copy {block : BitVec 64 → Nat → SepProp}
    {sretPtr w1 w2 : BitVec 64} {tag : Nat} {err : SignalProtocolError}
    {pad4 pay24 tail48 : List (BitVec 8)}
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true)
    (hmatch : ∀ pl40, pl40.length = 40 → SpeMatchesModel (.copy tag pl40) err)
    (hpad4 : pad4.length = 4) (hpay24 : pay24.length = 24) (htail48 : tail48.length = 48) :
    (ptsToU32 sretPtr .full 1#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2) ∗
      ptsTo (sretPtr + 32#64) .full pay24 ∗
      ptsTo (sretPtr + 56#64) .full tail48) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.error err) := by
  let pl40 : List (BitVec 8) := leBytes64 w1 ++ leBytes64 w2 ++ pay24
  have hpl40_len : pl40.length = 40 := by
    simp [pl40, AtomSep.Pure.leBytes64_length, hpay24]
  have hsplit_tag :
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w1) =
      (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsToU64 (sretPtr + 16#64) .full w1) := by
    rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hpl40_pts :
      (ptsToU64 (sretPtr + 16#64) .full w1 ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w2) ∗
        ptsTo (sretPtr + 32#64) .full pay24) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full pl40 := by
    dsimp only [pl40, ptsToU64]
    rw [List.append_assoc,
        ptsTo_append (by simp [AtomSep.Pure.leBytes64_length, hpay24]),
        AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp [AtomSep.Pure.leBytes64_length, hpay24]),
        AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmid :
      (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsToU64 (sretPtr + 16#64) .full w1 ∗
        ptsTo (sretPtr + 24#64) .full (leBytes64 w2) ∗
        ptsTo (sretPtr + 32#64) .full pay24) ⊢
      SignalProtocolErrorOwn block (sretPtr + 8#64) .full err := by
    dsimp only [SignalProtocolErrorOwn, SignalProtocolErrorValOwn]
    refine Entails.trans ?_ (sepExists_intro _ (.copy tag pl40))
    dsimp only
    rw [pure_eq_emp (hmatch pl40 hpl40_len), emp_sepConj]
    rw [pure_eq_emp ⟨by bv_omega, hcopy, hpl40_len⟩, emp_sepConj]
    rw [← hpl40_pts]
    sep_perm
  rw [hsplit_tag]
  dsimp only [PqxdhAcceptResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail48)
  rw [pure_eq_emp ⟨hsret104, hpad4, htail48⟩, emp_sepConj]
  sep_rw [hmid]
  sep_perm

private def HighCsEq (rb0 rb : MachineRegs) : Prop :=
  rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ SimdCsEq rb0 rb

private theorem highCsEq_refl (rb : MachineRegs) : HighCsEq rb rb :=
  ⟨rfl, rfl, rfl, simdCsEq_refl rb⟩

private theorem highCsEq_trans_csp {rb0 rb1 rb1' rb2 : MachineRegs}
    (h1 : HighCsEq rb0 rb1) (h2 : CalleeSavedPreserved rb1' rb2)
    (h25 : rb1'.x25 = rb0.x25 := by first | rfl | exact h1.1 | assumption)
    (h26 : rb1'.x26 = rb0.x26 := by first | rfl | exact h1.2.1 | assumption)
    (h27 : rb1'.x27 = rb0.x27 := by first | rfl | exact h1.2.2.1 | assumption)
    (h8 : rb1'.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb1'.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb1'.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb1'.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb1'.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb1'.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb1'.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb1'.simd.v15 = rb1.simd.v15 := by rfl) :
    HighCsEq rb0 rb2 :=
  ⟨h2.x25_eq.trans h25, h2.x26_eq.trans h26, h2.x27_eq.trans h27,
   simdCsEq_trans_csp (simdCsEq_v8_15 h1.2.2.2 h8 h9 h10 h11 h12 h13 h14 h15) h2⟩

private theorem pack_rustBoxSlice {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} (dq : Dfrac) {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hlt63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      (if bs.length = 0 then emp
       else ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp)) ⊢
    RustBoxSliceOwn block hdrPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hhdr, hlt63, hne, hbnd⟩ Entails.rfl

private theorem unpack_rustBoxSlice_full {block : BitVec 64 → Nat → SepProp}
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (hnz : bs.length ≠ 0) :
    RustBoxSliceOwn block hdrPtr .full bs ⊢
      (∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full bufPtr ∗
        ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ block bufPtr bs.length) := by
  dsimp only [RustBoxSliceOwn]
  simp only [hnz, ↓reduceIte]
  exact Entails.rfl

private theorem pack_kemKeyPair {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} (dq : Dfrac) {ek dk : List (BitVec 8)}
    (h32 : ptr.toNat + 32 ≤ 2 ^ 64) (hek : ek.length = 1568) (hdk : dk.length = 3168) :
    (RustBoxSliceOwn block ptr dq ek ∗ RustBoxSliceOwn block (ptr + 16#64) dq dk) ⊢
    KemKeyPairOwn block ptr dq ek dk := by
  dsimp only [KemKeyPairOwn]
  exact pure_sepConj_intro_left ⟨h32, hek, hdk⟩ Entails.rfl

private theorem highCsEq_simd_v8_15 {rb0 rb1 rb2 : MachineRegs} (h : HighCsEq rb0 rb1)
    (h25 : rb2.x25 = rb1.x25 := by rfl) (h26 : rb2.x26 = rb1.x26 := by rfl)
    (h27 : rb2.x27 = rb1.x27 := by rfl)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    HighCsEq rb0 rb2 :=
  ⟨h25.trans h.1, h26.trans h.2.1, h27.trans h.2.2.1,
   simdCsEq_v8_15 h.2.2.2 h8 h9 h10 h11 h12 h13 h14 h15⟩

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr n ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr n hk)

private theorem merge_uninit_frame_0x1300 (sp : BitVec 64) :
    (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) 8 ∗
      ptsToUninit (sp + 24#64) 8 ∗ ptsToUninit (sp + 0x20#64) 3168 ∗
      ptsToUninit (sp + 0xc80#64) 1568 ∗ ptsToUninit (sp + 0x12a0#64) 96) ⊢
    ptsToUninit sp 0x1300 := by
  rw [show (0x1300 : Nat) = 8 + 0x12f8 from rfl, ptsToUninit_add (by decide),
      show (0x12f8 : Nat) = 8 + 0x12f0 from rfl, ptsToUninit_add (by decide),
      show (0x12f0 : Nat) = 8 + 0x12e8 from rfl, ptsToUninit_add (by decide),
      show (0x12e8 : Nat) = 8 + 0x12e0 from rfl, ptsToUninit_add (by decide),
      show (0x12e0 : Nat) = 3168 + 0x680 from rfl, ptsToUninit_add (by decide),
      show (0x680 : Nat) = 1568 + 96 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

/-! ## 2. Shared Error Deallocation Tail (`+0x574..+0x598`, Tail Call to `__rust_dealloc`) -/

private theorem bug09_err_dealloc_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hnoven598 : pl.veneerAt bug09PqxdhAcceptAtom.id 0x598 = none)
    (rb0 rb : MachineRegs) (secPtr : BitVec 64) (pa sa : Nat)
    (ResFrame : SepProp) (Q : MachineRegs → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 4944 ≤ rb0.sp.toNat)
    (hsp_rb : rb.sp = rb0.sp - 4944#64)
    (hx20 : rb.x20 = secPtr) (_hx1 : rb.x1 = 192#64)
    (hsimd : HighCsEq rb0 rb)
    (hsec_ne : secPtr ≠ 0#64) (hsec_bnd : secPtr.toNat + 192 ≤ 2 ^ 64)
    (hQ : ∀ rb',
      (StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗ ResFrame ∗ m.Heap pa sa) ⊢ Q rb') :
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x574#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
        ptsToUninit (rb0.sp - 4944#64) 0x1300 ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1310#64) .full (leBytes64 rb0.x28) ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1318#64) 8 ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit secPtr 192 ∗ m.Block secPtr 192 ∗ m.Heap pa sa ∗ ResFrame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ Q rb') := by
  have hsp_rb_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
  sym_steps to 0x598
  sym_bind_regs rbTail
  have hsp_eq : rbTail.sp = rb0.sp := by
    dsimp only [rbTail]; rw [hsp_rb]; bv_omega
  have hcs0 : CalleeSavedPreserved rb0 rbTail := by
    obtain ⟨hx25, hx26, hx27, d8, d9, d10, d11, d12, d13, d14, d15⟩ := hsimd
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx25, hx26, hx27, rfl, rfl, hsp_eq,
      d8, d9, d10, d11, d12, d13, d14, d15⟩
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x1300#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x1310#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x1320#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x1330#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 4944#64) + 0x1340#64) 16 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hmerge :
      (ptsToUninit (rb0.sp - 4944#64) 0x1300 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1300#64) 16 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1310#64) 8 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1318#64) 8 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1320#64) 16 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1330#64) 16 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1340#64) 16) ⊢
      ptsToUninit (rb0.sp - 4944#64) 4944 := by
    have h1 := ptsToUninit_add (addr := rb0.sp - 4944#64) (m := 0x1300) (n := 80) (by decide)
    have h2 := ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x1300#64) (m := 16) (n := 64) (by decide)
    have h3 := ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x1310#64) (m := 8) (n := 56) (by decide)
    have h4 := ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x1318#64) (m := 8) (n := 48) (by decide)
    have h5 := ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x1320#64) (m := 16) (n := 32) (by decide)
    have h6 := ptsToUninit_add (addr := (rb0.sp - 4944#64) + 0x1330#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6
    rw [show (4944 : Nat) = 0x1300 + 80 from rfl, h1, h2, h3, h4, h5, h6]
    sep_cancel
  refine Reaches.mono_pre (by sep_rw [hmerge]; exact Entails.rfl) ?_
  sym_stack_free
  have hdealloc := dealloc_no_refund_ok m secPtr 192 pa sa hpl hrt hm
  have hx0_eq : rbTail.x0 = secPtr := by dsimp only [rbTail]; exact hx20
  have hcap_dealloc : (freeBlockNoRefundSpec m.Heap m.Block secPtr 192 pa sa m.freeStackNeed).stackNeed ≤
      4944 + pqxdhAcceptSubStack m := by
    dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega
  rw [Nat.add_comm (pqxdhAcceptSubStack m) 4944]
  have htail_sp : rbTail.sp = rb0.sp := hsp_eq
  sym_call hdealloc
  rw [show rb.sp + 4944#64 = rb0.sp by rw [hsp_rb]; bv_omega]
  exact Entails.trans (by sep_perm) (hQ rb_ret)

/-! ## 3. Post-Validation Stage (`+0x320..+0x514`, `+0x59c..+0x5b8`): Decaps + HKDF + `sret` -/

private theorem bug09_post_decaps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) ctx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec
          F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hkyber : ∀ dkPtr ctPtr sretPtr dqDk dqCt dk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct))
    (hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hrel_ext : pl.atomAddr mutantHkdfExtractAtomId = pl.atomAddr hkdfExtractAtom.id)
    (hrel_exp : pl.atomAddr mutantHkdfExpandAtomId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (hrel_info : pl.atomAddr mutantPqxdhInfoAtomId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs,
      pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none)
    (rb0 rb : MachineRegs)
    (sretPtr paramsPtr secPtr kpkSecBuf ctBuf : BitVec 64) (dqP dqCt : Dfrac)
    (kpkSec ctRest secPre : List (BitVec 8)) (pa sa physAvail slotsAvail : Nat)
    (RestFrame : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 4944 ≤ rb0.sp.toNat)
    (hsp_rb : rb.sp = rb0.sp - 4944#64)
    (hx29 : rb.x29 = rb0.sp - 80#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = secPtr)
    (hx21 : rb.x21 = paramsPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 secPre.length)
    (hx23 : rb.x23 = ctBuf)
    (hsimd : HighCsEq rb0 rb)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsec_ne : secPtr ≠ 0#64) (hsec_bnd : secPtr.toNat + 192 ≤ 2 ^ 64)
    (hsecPre_len : secPre.length = 128 ∨ secPre.length = 160)
    (hkpk_len : kpkSec.length = 3168) (hkpk_bnd : kpkSecBuf.toNat + 3168 ≤ 2 ^ 64)
    (hkpk_term : Kyber1024DecapsTerminates kpkSec)
    (hct_len : ctRest.length = 1568) (hct_bnd : ctBuf.toNat + 1569 ≤ 2 ^ 64)
    (hpa_ge : mallocPhysCost 32 ≤ pa) (hsa_ge : mallocSlotsCost 32 ≤ sa)
    (hpa_lo : physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (hsa_lo : slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32) :
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x320#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
        ptsToUninit (rb0.sp - 4944#64) 8 ∗
        ptsToU64 ((rb0.sp - 4944#64) + 8#64) .full 192#64 ∗
        ptsToU64 ((rb0.sp - 4944#64) + 16#64) .full secPtr ∗
        ptsToU64 ((rb0.sp - 4944#64) + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 3168 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 1568 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1310#64) .full (leBytes64 rb0.x28) ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1318#64) 8 ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit sretPtr 104 ∗
        ptsTo secPtr .full secPre ∗
        ptsToUninit (secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        m.Block secPtr 192 ∗
        ptsToU64 (paramsPtr + 0xd0#64) dqP kpkSecBuf ∗
        ptsTo kpkSecBuf dqP kpkSec ∗
        ptsTo ctBuf dqCt (8#8 :: ctRest) ∗
        m.Heap pa sa ∗ RestFrame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        ∃ₛ pa' sa' : Nat,
          ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn m.Block sretPtr .full
            (.ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))) ∗
          ptsToU64 (paramsPtr + 0xd0#64) dqP kpkSecBuf ∗
          ptsTo kpkSecBuf dqP kpkSec ∗
          ptsTo ctBuf dqCt (8#8 :: ctRest) ∗
          m.Heap pa' sa' ∗ RestFrame) := by
  let sp := rb0.sp - 4944#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_lt := rb0.sp.isLt
  have hsp_20_al : (sp + 0x20#64).toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_c80_al : (sp + 0xc80#64).toNat % 16 = 0 := by dsimp [sp]; bv_omega
  rcases kpkSec with _ | ⟨k0, kRest⟩; · simp at hkpk_len
  have hkRest_len : kRest.length = 3167 := by simp at hkpk_len; omega
  rcases ctRest with _ | ⟨c1, cRest⟩; · simp at hct_len
  have hcRest_len : cRest.length = 1567 := by simp at hct_len; omega
  have hnv : ∀ off, (bug09PqxdhAcceptAtom.relocs.any (fun r => r.offset == off)) = true →
      pl.veneerAt bug09PqxdhAcceptAtom.id off = none := fun off hany => by
    obtain ⟨r, hr, ho⟩ := List.any_eq_true.mp hany
    exact (beq_iff_eq.mp ho) ▸ hnoven r hr
  have v338 := hnv 0x338 (by decide)
  have v354 := hnv 0x354 (by decide)
  have v364 := hnv 0x364 (by decide)
  have v368 := hnv 0x368 (by decide)
  have v374 := hnv 0x374 (by decide)
  have v3b8 := hnv 0x3b8 (by decide)
  have v3e8 := hnv 0x3e8 (by decide)
  have v44c := hnv 0x44c (by decide)
  have v50c := hnv 0x50c (by decide)
  have hmc_k := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok (onExit := onExit) dqP kRest hpl.runtime.sym_memcpy)
  have hmc_c := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok (onExit := onExit) dqCt cRest hpl.runtime.sym_memcpy)
  have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
  have halloc := rt.rust_alloc_ok m pa sa hrt hm
  have hk_split : ptsTo kpkSecBuf dqP (k0 :: kRest) =
      (ptsToU8 kpkSecBuf dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) dqP kRest) := by
    rw [show k0 :: kRest = [k0] ++ kRest from rfl, ptsTo_append (by simp [hkRest_len])]
    rfl
  have hc_split : ptsTo ctBuf dqCt (8#8 :: c1 :: cRest) =
      (ptsToU8 ctBuf dqCt 8#8 ∗ ptsToU8 (ctBuf + 1#64) dqCt c1 ∗ ptsTo (ctBuf + 2#64) dqCt cRest) := by
    rw [show (8#8 :: c1 :: cRest) = [8#8] ++ ([c1] ++ cRest) from rfl,
        ptsTo_append (by simp [hcRest_len]), ptsTo_append (by simp [hcRest_len])]
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hk_split, hc_split]
  refine reaches_split_uninit (sp + 0x20#64) 1 3167 (by decide)
    (by dsimp [sp]; sep_cancel; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 1 1567 (by decide)
    (by dsimp [sp]; sep_cancel; exact Entails.rfl) ?_
  have hsp_rb_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
  have hx25_eq : rb.x25 = rb0.x25 := hsimd.1
  have hx26_eq : rb.x26 = rb0.x26 := hsimd.2.1
  have hx27_eq : rb.x27 = rb0.x27 := hsimd.2.2.1
  sym_steps to 0x338
  rw [hsp_rb, orr_one_of_align16 (sp + 0x20#64) hsp_20_al]
  dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call hmc_k; have hs1 := highCsEq_trans_csp hsimd hcs
  sym_steps to 0x354
  rw [hx23, orr_one_of_align16 (sp + 0xc80#64) hsp_c80_al]
  dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_call hmc_c; have hs2 := highCsEq_trans_csp hs1 hcs
  have hk_join :
      (ptsTo (sp + 0x20#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 k0)] ∗
        ptsTo (sp + 33#64) .full kRest) ⊢
      ptsTo (sp + 0x20#64) .full (k0 :: kRest) := by
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 by bv_omega,
        show k0 :: kRest = [k0] ++ kRest from rfl, ptsTo_append (by simp [hkRest_len])]
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hc_join :
      (ptsTo (sp + 0xc80#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 c1)] ∗
        ptsTo (sp + 3201#64) .full cRest) ⊢
      ptsTo (sp + 0xc80#64) .full (c1 :: cRest) := by
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 c1) = c1 by bv_omega,
        show c1 :: cRest = [c1] ++ cRest from rfl, ptsTo_append (by simp [hcRest_len])]
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine Reaches.mono_pre (by dsimp only [sp] at hk_join hc_join; sep_rw [hk_join, hc_join]; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x12a0#64) 32 64 (by decide)
    (by dsimp [sp]; sep_cancel; exact Entails.rfl) ?_
  sym_steps to 0x364
  have hx29_sub : (rb0.sp - 80#64) - 0x60#64 = sp + 0x12a0#64 := by dsimp [sp]; bv_omega
  rw [hx29, hx29_sub]
  have hsp_dec1 : (sp + 0x20#64).toNat + 3168 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hsp_dec2 : (sp + 0xc80#64).toNat + 1568 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hsp_dec3 : (sp + 0x12a0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hdec_st : 65536 ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
  have hdec := hkyber (sp + 0x20#64) (sp + 0xc80#64) (sp + 0x12a0#64) .full .full
    (k0 :: kRest) (c1 :: cRest)
  sym_call hdec; have hs3 := highCsEq_trans_csp hs2 hcs
  sym_call hshim; have hs4 := highCsEq_trans_csp hs3 hcs
  sym_steps to 0x374
  sym_call halloc; have hs5 := highCsEq_trans_csp hs4 hcs
  sym_open_inv as ⟨hss_ne, _, _, hss_bnd⟩
  sym_branch hoom_ss
  · exfalso; simp [hss_ne] at hoom_ss
  · set ss := kyberDecaps (k0 :: kRest) (c1 :: cRest)
    have hss32 : ss.length = 32 := hdecapsLen _ _ hkpk_len hct_len
    have hss_split : ptsTo (sp + 0x12a0#64) .full ss =
        (ptsTo (sp + 0x12a0#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
          ptsTo ((sp + 0x12a0#64) + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) := by
      conv_lhs => rw [← leBytes128_pair_of_len32 hss32]
      rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
    rw [hss_split]
    have h32n : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
    rw [h32n] at hss_bnd ⊢
    sym_steps to 0x398
    sym_branch hgrow_ss
    · exfalso
      rw [hx22] at hgrow_ss
      rcases hsecPre_len with h | h <;> rw [h] at hgrow_ss <;> revert hgrow_ss <;> decide
    · have hrem_eq : 192 - secPre.length = 32 + (192 - (secPre.length + 32)) := by
        rcases hsecPre_len with h128 | h160 <;> omega
      rw [hrem_eq]
      refine reaches_split_uninit (secPtr + BitVec.ofNat 64 secPre.length) 32
        (192 - (secPre.length + 32)) (by rcases hsecPre_len with h128 | h160 <;> omega)
        (by sep_cancel; exact Entails.rfl) ?_
      rw [hx20, hx22]
      sym_steps to 0x3b8
      have hpa1_def : pa - mallocPhysCost 32 = pa - mallocPhysCost 32 := rfl
      have hdealloc_ss := dealloc_no_refund_ok m rb_ret.x0 32
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm
      refine reaches_forget_ptsTo rb_ret.x0 32 (by sep_cancel; exact Entails.rfl)
        (by simp [AtomSep.Pure.leBytes128_length]) ?_
      sym_call hdealloc_ss
      have hs6 := highCsEq_trans_csp hs5 hcs (h25 := hx25_eq) (h26 := hx26_eq) (h27 := hx27_eq)
      -- Join secPre ++ ss in secPtr
      have hsec_join :
          (ptsTo secPtr .full secPre ∗
            ptsTo (secPtr + BitVec.ofNat 64 secPre.length) .full
              (leBytes128 (word128OfBytesLE ss 0) ++ leBytes128 (word128OfBytesLE ss 16))) ⊢
          ptsTo secPtr .full (secPre ++ ss) := by
        rw [leBytes128_pair_of_len32 hss32,
            ptsTo_append (by rcases hsecPre_len with h128 | h160 <;> omega)]
        exact Entails.rfl
      refine Reaches.mono_pre (by sep_rw [hsec_join]; exact Entails.rfl) ?_
      -- Forget kpkSec at sp+0x20 and ss at sp+0x12a0, split for zeroing & hkdf::extract
      refine reaches_forget_ptsTo (sp + 0x20#64) 3168 (by sep_cancel; exact Entails.rfl) hkpk_len ?_
      refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_cancel; exact Entails.rfl)
        (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo ((sp + 0x12a0#64) + 16#64) 16 (by sep_cancel; exact Entails.rfl)
        (AtomSep.Pure.leBytes128_length _) ?_
      have hmerge96 :
          (ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit ((sp + 0x12a0#64) + 16#64) 16 ∗
            ptsToUninit ((sp + 0x12a0#64) + 32#64) 64) ⊢
          ptsToUninit (sp + 0x12a0#64) 96 := by
        rw [show (96 : Nat) = 16 + 80 from rfl, ptsToUninit_add (by decide),
            show (80 : Nat) = 16 + 64 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      refine Reaches.mono_pre (by sep_rw [hmerge96]; exact Entails.rfl) ?_
      rw [split_uninit96_6 (sp + 0x12a0#64)]
      refine reaches_split_uninit (sp + 0x20#64) 176 2992 (by decide)
        (by sep_cancel; exact Entails.rfl) ?_
      dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x3e8
      -- Merge 6 zeroed 16B slots at sp+0x12a0 back to ptsToUninit (sp + 0x12a0) 96
      refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12b0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12c0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12d0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12e0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12f0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      have hremerge96 :
          (ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 16 ∗
            ptsToUninit (sp + 0x12c0#64) 16 ∗ ptsToUninit (sp + 0x12d0#64) 16 ∗
            ptsToUninit (sp + 0x12e0#64) 16 ∗ ptsToUninit (sp + 0x12f0#64) 16) ⊢
          ptsToUninit (sp + 0x12a0#64) 96 := by
        rw [split_uninit96_6 (sp + 0x12a0#64)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      refine Reaches.mono_pre (by sep_rw [hremerge96]; exact Entails.rfl) ?_
      -- Call hkdf::extract
      have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
      have hext_call := hkdf_extract_atom_ok F (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
        (sp + 0x20#64) 0#64 secPtr .full .full none (secPre ++ ss) hcrypto hpl.no_veneers
        (hsha256 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) hmemcpy hmemset
      rw [← hrel_ext] at hext_call
      have hsec_len_eq : BitVec.ofNat 64 secPre.length + 32#64 =
          BitVec.ofNat 64 (secPre ++ ss).length := by
        rw [List.length_append, hss32]
        rcases hsecPre_len with h | h <;> simp [h]
      have hsec_lt59 : (secPre ++ ss).length < 2 ^ 59 := by
        rw [List.length_append, hss32]; rcases hsecPre_len with h | h <;> omega
      have hsec_tot_bnd : secPtr.toNat + (secPre ++ ss).length ≤ 2 ^ 64 := by
        rw [List.length_append, hss32]; rcases hsecPre_len with h | h <;> omega
      have hsp20_176_bnd : (sp + 0x20#64).toNat + 176 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have hsp20_al8 : (sp + 0x20#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have hext_st : (hkdfExtractSpec F (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
          (sp + 0x20#64) 0#64 secPtr .full .full none (secPre ++ ss)).stackNeed ≤ pqxdhAcceptSubStack m := by
        dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega
      dsimp only [mutantHkdfExtractAtomId, hkdfExtractSpec, HkdfSaltMem] at hext_call
      have hsaltRegs : HkdfSaltRegs 0#64 rb_ret.x2 0#64 none := rfl
      rw [hsec_len_eq]
      sym_call hext_call
      have hs7 := highCsEq_trans_csp hs6 hcs (h25 := hx25_eq) (h26 := hx26_eq) (h27 := hx27_eq)
      -- Unpack HmacSha256Own at sp+0x40 and copy 144B to sp+0xc80 + load pqxdhInfoBytes
      set prk := hkdfExtractRawBytes F none (secPre ++ ss)
      have hprk_len : prk.length = 32 := hkdfExtractRawBytes_length F none (secPre ++ ss)
      refine reaches_forget_ptsTo (sp + 0x20#64) 32 (by sep_cancel; exact Entails.rfl) hprk_len ?_
      refine reaches_split_uninit (sp + 0x20#64) 16 16 (by decide) (by sep_cancel; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (sp + 0xc80#64) 1568 (by sep_cancel; exact Entails.rfl) hct_len ?_
      refine reaches_split_uninit (sp + 0xc80#64) 144 1424 (by decide) (by sep_cancel; exact Entails.rfl) ?_
      rw [split_uninit144_9 (sp + 0xc80#64)]
      refine Reaches.mono_pre (by sep_rw [intro_ro_pqxdhInfo_of_ro hinfoRo]; exact Entails.rfl) ?_
      sym_open_inv as ⟨hinfo_bnd⟩
      dsimp only [HmacSha256Own, HmacSha256At]
      sym_open_inv as ⟨hmacPad4, _, _, hpad4_len⟩
      set hmacBs := hmacSha256Bytes F prk [] hmacPad4
      have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] hmacPad4 hpad4_len
      rw [split_hmac144_5 (sp + 64#64) hmacBs hhmac144]
      dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x44c
      try simp only [word128_qpair_lo, word128_qpair_hi]
      rw [hrel_info, hx29_sub]
      -- Rejoin 144B HmacSha256At at sp+0xc80
      have hhmac_rejoin :
          (ptsTo (sp + 0xc80#64) .full (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
            ptsTo (sp + 0xc90#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
            ptsTo (sp + 0xca0#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
            ptsTo (sp + 0xcb0#64) .full (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
            ptsTo (sp + 0xcc0#64) .full (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
            ptsTo (sp + 0xcd0#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
            ptsTo (sp + 0xce0#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
            ptsTo (sp + 0xcf0#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
            ptsTo (sp + 0xd00#64) .full (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
          HmacSha256At F (sp + 0xc80#64) .full prk [] := by
        have hsp_eq := split_hmac144_9_single (sp + 0xc80#64) hmacBs hhmac144
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp_eq
        rw [← hsp_eq]
        dsimp only [HmacSha256At]
        refine Entails.trans ?_ (sepExists_intro _ hmacPad4)
        exact pure_sepConj_intro_left ⟨by dsimp [sp]; bv_omega, by dsimp [sp]; bv_omega, hpad4_len⟩ Entails.rfl
      have hinfo_split :
          ptsTo (sp + 0x20#64) .full
            (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ++
              leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64))) =
          (ptsToU64 (sp + 0x20#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ∗
            ptsToU64 ((sp + 0x20#64) + 8#64) .full (BitVec.ofNat 64 pqxdhInfoBytes.length)) := by
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
        rfl
      rw [hinfo_split]
      dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Reaches.mono_pre (by dsimp only [sp] at hhmac_rejoin; sep_rw [hhmac_rejoin]; exact Entails.rfl) ?_
      -- Call hkdf::expand_multi_info
      have hcode2 :
          ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
            .discarded pqxdhInfoBytes ∗ ctx ⊢
          CodeAtomLoaded bug09PqxdhAcceptAtom pl :=
        Entails.trans (AtomSep.sepConj_mono hcode Entails.rfl) (by sep_cancel)
      have hexp_call := AbiCallOk.mono_ctx
        (by sep_cancel :
          ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
            .discarded pqxdhInfoBytes ∗ ctx ⊢ ctx)
        (hkdf_expand_multi_info_atom_ok F
          (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
          (sp + 0xc80#64) (sp + 0x20#64)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (sp + 0x12a0#64)
          .full .full .discarded prk pqxdhInfoBytes 96 hcrypto hpl.no_veneers
          (hsha256 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) hmemcpy hmemset)
      rw [← hrel_exp] at hexp_call
      dsimp only [mutantHkdfExpandAtomId] at hexp_call
      have hsp12a0_96_bnd : (sp + 0x12a0#64).toNat + 96 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have hexp_st : (hkdfExpandMultiInfoSpec F
          (m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
          (sp + 0xc80#64) (sp + 0x20#64)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (sp + 0x12a0#64)
          .full .full .discarded prk pqxdhInfoBytes 96).stackNeed ≤ pqxdhAcceptSubStack m := by
        dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega
      sym_call hexp_call
      have hs8 := highCsEq_trans_csp hs7 hcs (h25 := hx25_eq) (h26 := hx26_eq) (h27 := hx27_eq)
      -- Prepare 96B OKM and scratch areas for final shuffle into sretPtr
      set okm := hkdfExpand F prk pqxdhInfoBytes 96
      have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
      rw [split_okm96 (sp + 0x12a0#64) okm hokm96]
      -- Forget infoCell, old HMAC copy at sp+0x40..0xd0 (5 chunks), and HmacSha256At at sp+0xc80..0xd10
      dsimp only [HmacSha256At]
      sym_open_inv as ⟨hmacPad4', _, _, hpad4_len'⟩
      refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x40#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x50#64) 32 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x70#64) 32 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x90#64) 32 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo (sp + 0xb0#64) 32 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo (sp + 0xc80#64) 144 (by dsimp [sp]; sep_cancel; exact Entails.rfl)
        (hmacSha256Bytes_length F prk [] hmacPad4' hpad4_len') ?_
      have hsp20_176 :
          (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 8 ∗
            ptsToUninit (sp + 0x30#64) 16 ∗ ptsToUninit (sp + 0x40#64) 16 ∗
            ptsToUninit (sp + 0x50#64) 32 ∗ ptsToUninit (sp + 0x70#64) 32 ∗
            ptsToUninit (sp + 0x90#64) 32 ∗ ptsToUninit (sp + 0xb0#64) 32) ⊢
          (ptsToUninit (sp + 0x20#64) 32 ∗ ptsToUninit (sp + 0x40#64) 32 ∗
            ptsToUninit (sp + 0x60#64) 32 ∗ ptsToUninit (sp + 0x80#64) 80) := by
        have h1 : ptsToUninit (sp + 0x20#64) 176 =
            (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 8 ∗
              ptsToUninit (sp + 0x30#64) 16 ∗ ptsToUninit (sp + 0x40#64) 16 ∗
              ptsToUninit (sp + 0x50#64) 32 ∗ ptsToUninit (sp + 0x70#64) 32 ∗
              ptsToUninit (sp + 0x90#64) 32 ∗ ptsToUninit (sp + 0xb0#64) 32) := by
          have h64 := ptsToUninit_add (addr := sp + 0x90#64) (m := 32) (n := 32) (by decide)
          rw [show (176 : Nat) = 8 + 168 from rfl, ptsToUninit_add (by decide),
              show (168 : Nat) = 8 + 160 from rfl, ptsToUninit_add (by decide),
              show (160 : Nat) = 16 + 144 from rfl, ptsToUninit_add (by decide),
              show (144 : Nat) = 16 + 128 from rfl, ptsToUninit_add (by decide),
              show (128 : Nat) = 32 + 96 from rfl, ptsToUninit_add (by decide),
              show (96 : Nat) = 32 + 64 from rfl, ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h64 ⊢
          rw [h64]
        have h2 : ptsToUninit (sp + 0x20#64) 176 =
            (ptsToUninit (sp + 0x20#64) 32 ∗ ptsToUninit (sp + 0x40#64) 32 ∗
              ptsToUninit (sp + 0x60#64) 32 ∗ ptsToUninit (sp + 0x80#64) 80) := by
          rw [show (176 : Nat) = 32 + 144 from rfl, ptsToUninit_add (by decide),
              show (144 : Nat) = 32 + 112 from rfl, ptsToUninit_add (by decide),
              show (112 : Nat) = 32 + 80 from rfl, ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [← h1, h2]; exact Entails.rfl
      refine Reaches.mono_pre (by dsimp only [sp] at hsp20_176; sep_rw [hsp20_176]; exact Entails.rfl) ?_
      rw [split_uninit144_9 (sp + 0xc80#64), split_sret104_ok sretPtr]
      dsimp only [sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x4a8
      -- Re-group sp+0x40 (ck0, ck1) and sp+0x60 (pq0, pq1) into [16B ck0, 32B (ck1 ++ pq0), 16B pq1] for ldp q0, q1, [sp, #80]
      have hregroup64 :
          (ptsTo (sp + 0x40#64) .full
              (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0) ++
                leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
            ptsTo (sp + 0x60#64) .full
              (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0) ++
                leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ⊢
          (ptsTo (sp + 0x40#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
            ptsTo (sp + 0x50#64) .full
              (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16) ++
                leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
            ptsTo (sp + 0x70#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
        have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
        rw [ptsTo_append (addr := sp + 0x40#64) (by simp [hl16]), hl16,
            ptsTo_append (addr := sp + 0x60#64) (by simp [hl16]), hl16,
            ptsTo_append (addr := sp + 0x50#64) (by simp [hl16]), hl16]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
        exact Entails.rfl
      refine Reaches.mono_pre (by dsimp only [sp] at hregroup64; sep_rw [hregroup64]; exact Entails.rfl) ?_
      sym_steps to 0x50c
      try simp only [word128_qpair_lo, word128_qpair_hi]
      -- Dealloc secPtr (192, 1)
      refine reaches_forget_ptsTo secPtr (secPre ++ ss).length (by sep_cancel; exact Entails.rfl) rfl ?_
      have hsec_merge :
          (ptsToUninit secPtr (secPre ++ ss).length ∗
            ptsToUninit (secPtr + BitVec.ofNat 64 (secPre ++ ss).length)
              (192 - (secPre.length + 32))) ⊢
          ptsToUninit secPtr 192 := by
        rw [List.length_append, hss32]
        rcases hsecPre_len with h128 | h160
        · rw [h128]; simp only [Nat.reduceAdd, Nat.reduceSub]
          rw [show (192 : Nat) = 160 + 32 from rfl, ptsToUninit_add (by decide)]
          sep_cancel
        · rw [h160]; simp only [Nat.reduceAdd, Nat.reduceSub, ptsToUninit_zero]; sep_cancel
      refine Reaches.mono_pre (by sep_rw [hsec_merge]; exact Entails.rfl) ?_
      have hdealloc_sec := AbiCallOk.mono_ctx
        (by sep_cancel :
          ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
            .discarded pqxdhInfoBytes ∗ ctx ⊢ ctx)
        (dealloc_no_refund_ok m secPtr 192
          (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl hrt hm)
      sym_call hdealloc_sec
      have hs9 := highCsEq_trans_csp hs8 hcs (h25 := hx25_eq) (h26 := hx26_eq) (h27 := hx27_eq)
      sym_steps to 0x5b8
      -- Forget entire 4944B stack frame and return
      refine reaches_forget_ptsTo (sp + 8#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 16#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 24#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x20#64) 32 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x40#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x50#64) 32 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x70#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0xc80#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0xc90#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0xca0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0xcb0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0xcc0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0xcd0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12b0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12c0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12d0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12e0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x12f0#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x1300#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x1310#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (sp + 0x1320#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x1330#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x1340#64) 16 (by dsimp [sp]; sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
      have hmerge_all :
          (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) 8 ∗
            ptsToUninit (sp + 24#64) 8 ∗ ptsToUninit (sp + 0x20#64) 32 ∗
            ptsToUninit (sp + 0x40#64) 16 ∗ ptsToUninit (sp + 0x50#64) 32 ∗
            ptsToUninit (sp + 0x70#64) 16 ∗ ptsToUninit (sp + 0x80#64) 80 ∗
            ptsToUninit (sp + 0xd0#64) 2992 ∗
            ptsToUninit (sp + 0xc80#64) 16 ∗ ptsToUninit (sp + 0xc90#64) 16 ∗
            ptsToUninit (sp + 0xca0#64) 16 ∗ ptsToUninit (sp + 0xcb0#64) 16 ∗
            ptsToUninit (sp + 0xcc0#64) 16 ∗ ptsToUninit (sp + 0xcd0#64) 16 ∗
            ptsToUninit (sp + 0xce0#64) 16 ∗ ptsToUninit (sp + 0xcf0#64) 16 ∗
            ptsToUninit (sp + 0xd00#64) 16 ∗ ptsToUninit (sp + 0xd10#64) 1424 ∗
            ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 16 ∗
            ptsToUninit (sp + 0x12c0#64) 16 ∗ ptsToUninit (sp + 0x12d0#64) 16 ∗
            ptsToUninit (sp + 0x12e0#64) 16 ∗ ptsToUninit (sp + 0x12f0#64) 16 ∗
            ptsToUninit (sp + 0x1300#64) 16 ∗ ptsToUninit (sp + 0x1310#64) 8 ∗
            ptsToUninit (sp + 0x1318#64) 8 ∗ ptsToUninit (sp + 0x1320#64) 16 ∗
            ptsToUninit (sp + 0x1330#64) 16 ∗ ptsToUninit (sp + 0x1340#64) 16) ⊢
          ptsToUninit sp 4944 := by
        conv_rhs =>
          rw [show (4944 : Nat) = 8 + 4936 from rfl, ptsToUninit_add (by decide),
              show (4936 : Nat) = 8 + 4928 from rfl, ptsToUninit_add (by decide),
              show (4928 : Nat) = 8 + 4920 from rfl, ptsToUninit_add (by decide),
              show (4920 : Nat) = 8 + 4912 from rfl, ptsToUninit_add (by decide),
              show (4912 : Nat) = 32 + 4880 from rfl, ptsToUninit_add (by decide),
              show (4880 : Nat) = 16 + 4864 from rfl, ptsToUninit_add (by decide),
              show (4864 : Nat) = 32 + 4832 from rfl, ptsToUninit_add (by decide),
              show (4832 : Nat) = 16 + 4816 from rfl, ptsToUninit_add (by decide),
              show (4816 : Nat) = 80 + 4736 from rfl, ptsToUninit_add (by decide),
              show (4736 : Nat) = 2992 + 1744 from rfl, ptsToUninit_add (by decide),
              show (1744 : Nat) = 16 + 1728 from rfl, ptsToUninit_add (by decide),
              show (1728 : Nat) = 16 + 1712 from rfl, ptsToUninit_add (by decide),
              show (1712 : Nat) = 16 + 1696 from rfl, ptsToUninit_add (by decide),
              show (1696 : Nat) = 16 + 1680 from rfl, ptsToUninit_add (by decide),
              show (1680 : Nat) = 16 + 1664 from rfl, ptsToUninit_add (by decide),
              show (1664 : Nat) = 16 + 1648 from rfl, ptsToUninit_add (by decide),
              show (1648 : Nat) = 16 + 1632 from rfl, ptsToUninit_add (by decide),
              show (1632 : Nat) = 16 + 1616 from rfl, ptsToUninit_add (by decide),
              show (1616 : Nat) = 16 + 1600 from rfl, ptsToUninit_add (by decide),
              show (1600 : Nat) = 1424 + 176 from rfl, ptsToUninit_add (by decide),
              show (176 : Nat) = 16 + 160 from rfl, ptsToUninit_add (by decide),
              show (160 : Nat) = 16 + 144 from rfl, ptsToUninit_add (by decide),
              show (144 : Nat) = 16 + 128 from rfl, ptsToUninit_add (by decide),
              show (128 : Nat) = 16 + 112 from rfl, ptsToUninit_add (by decide),
              show (112 : Nat) = 16 + 96 from rfl, ptsToUninit_add (by decide),
              show (96 : Nat) = 16 + 80 from rfl, ptsToUninit_add (by decide)]
        have h80 := ptsToUninit_add (addr := sp + 0x1300#64) (m := 16) (n := 64) (by decide)
        have h64 := ptsToUninit_add (addr := sp + 0x1310#64) (m := 8) (n := 56) (by decide)
        have h56 := ptsToUninit_add (addr := sp + 0x1318#64) (m := 8) (n := 48) (by decide)
        have h48 := ptsToUninit_add (addr := sp + 0x1320#64) (m := 16) (n := 32) (by decide)
        have h32 := ptsToUninit_add (addr := sp + 0x1330#64) (m := 16) (n := 16) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h80 h64 h56 h48 h32 ⊢
        rw [h80, h64, h56, h48, h32]; sep_cancel
      refine Reaches.mono_pre (by dsimp only [sp] at hmerge_all; sep_rw [hmerge_all]; exact Entails.rfl) ?_
      sym_stack_free
      obtain ⟨hx25, hx26, hx27, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := highCsEq_simd_v8_15 hs9
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 32))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 32))
      rw [pure_eq_emp ⟨hpa_lo, hsa_lo⟩, emp_sepConj]
      have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
      have hck32 : ((okm.drop 32).take 32).length = 32 := by
        rw [List.length_take, List.length_drop, hokm96]; omega
      have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
        rw [List.length_take, List.length_drop, hokm96]; omega
      have hprk_eq : prk = hkdfExtract F none (secPre ++ ss) := rfl
      have hokm_eq : okm = hkdfExpand F prk pqxdhInfoBytes 96 := rfl
      have hjoin_pair : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 32 →
          (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
            ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) =
          ptsTo p .full bs := fun p bs hbs => by
        conv_rhs =>
          rw [← leBytes128_pair_of_len32 hbs,
              ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
      have hsret_ck_bnd : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
      have hsret_off1 : (sretPtr + 4#64) + 0x20#64 = sretPtr + 36#64 := by bv_omega
      have hsret_off2 : (sretPtr + 4#64) + 0x40#64 = sretPtr + 68#64 := by bv_omega
      have hsret_off3 : (sretPtr + 68#64) + 0x20#64 = sretPtr + 100#64 := by bv_omega
      have hsret_hk_bnd : (sretPtr + 4#64).toNat + 100 ≤ 2 ^ 64 := by bv_omega
      dsimp only [PqxdhAcceptResultOwn, pqxdhDeriveKeys, hkdf, HandshakeKeysAt, ChainKeyAt]
      rw [← hprk_eq, ← hokm_eq,
          pure_eq_emp hsret104, emp_sepConj,
          pure_eq_emp ⟨hsret_hk_bnd, hrk32, hpqr32⟩, emp_sepConj,
          pure_eq_emp hsret_ck_bnd, emp_sepConj,
          keyToBytes32_bytesToKey32 hck32,
          hsret_off1, hsret_off2, hsret_off3,
          ← hjoin_pair (sretPtr + 4#64) (okm.take 32) hrk32,
          ← hjoin_pair (sretPtr + 36#64) ((okm.drop 64).take 32) hpqr32,
          ← hjoin_pair (sretPtr + 68#64) ((okm.drop 32).take 32) hck32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU32]
      sep_cancel

/-! ## 4. Kyber Ciphertext Header Validation Stage (`+0x2e8..+0x320`) -/

private def bug09CtEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (kpkSec ctBs secPre : List (BitVec 8)) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  match ctBs with
  | [] => .error .noKeyTypeIdentifier
  | b0 :: ctRest =>
    if b0 != 8#8 then .error (.badKeyType b0)
    else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
    else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))

private theorem bug09_from_2e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) ctx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec
          F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hkyber : ∀ dkPtr ctPtr sretPtr dqDk dqCt dk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct))
    (hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hrel_ext : pl.atomAddr mutantHkdfExtractAtomId = pl.atomAddr hkdfExtractAtom.id)
    (hrel_exp : pl.atomAddr mutantHkdfExpandAtomId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (hrel_info : pl.atomAddr mutantPqxdhInfoAtomId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs,
      pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none)
    (rb0 rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr secPtr : BitVec 64) (dqP dqCt : Dfrac)
    (kpkPub kpkSec ctBs secPre : List (BitVec 8)) (pa sa physAvail slotsAvail : Nat)
    (RestFrame : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_ge : 4944 ≤ rb0.sp.toNat)
    (hsp_rb : rb.sp = rb0.sp - 4944#64)
    (hx29 : rb.x29 = rb0.sp - 80#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = secPtr)
    (hx21 : rb.x21 = paramsPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 secPre.length)
    (hsimd : HighCsEq rb0 rb)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hsec_ne : secPtr ≠ 0#64) (hsec_bnd : secPtr.toNat + 192 ≤ 2 ^ 64)
    (hsecPre_len : secPre.length = 128 ∨ secPre.length = 160)
    (hkpk_term : (ctBs.head? == some 8#8) = true → (ctBs.length == 1569) = true →
      Kyber1024DecapsTerminates kpkSec)
    (hpa_ge : mallocPhysCost 32 ≤ pa) (hsa_ge : mallocSlotsCost 32 ≤ sa)
    (hpa_lo : physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (hsa_lo : slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32) :
    let res : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
      bug09CtEval F kyberDecaps kpkSec ctBs secPre
    Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x2e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 4944#64) (pqxdhAcceptSubStack m) ∗
        ptsToUninit (rb0.sp - 4944#64) 8 ∗
        ptsToU64 ((rb0.sp - 4944#64) + 8#64) .full 192#64 ∗
        ptsToU64 ((rb0.sp - 4944#64) + 16#64) .full secPtr ∗
        ptsToU64 ((rb0.sp - 4944#64) + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x20#64) 3168 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0xc80#64) 1568 ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x12a0#64) 96 ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1310#64) .full (leBytes64 rb0.x28) ∗
        ptsToUninit ((rb0.sp - 4944#64) + 0x1318#64) 8 ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 4944#64) + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit sretPtr 104 ∗
        ptsTo secPtr .full secPre ∗
        ptsToUninit (secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        m.Block secPtr 192 ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap pa sa ∗ RestFrame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
        ∃ₛ pa' sa' : Nat,
          ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
          PqxdhAcceptResultOwn m.Block sretPtr .full res ∗
          KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
          ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap pa' sa' ∗ RestFrame) := by
  intro res
  let sp := rb0.sp - 4944#64
  have hsp_rb_al : rb.sp.toNat % 16 = 0 := by rw [hsp_rb]; bv_omega
  have hnoven598 : pl.veneerAt bug09PqxdhAcceptAtom.id 0x598 = none :=
    hnoven { offset := 0x598, kind := .jump26, target := .sym rustDeallocSym false, addend := 0 }
      (by decide)
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  sym_open_inv as ⟨kpkPubBuf, kpkSecBuf, ctBuf, hkem32, hkpkPub_len, hkpkSec_len,
    hkpkPub_hdr16, hkpkPub_lt63, hkpkPub_ne, hkpkPub_bnd,
    hkpkSec_hdr16, hkpkSec_lt63, hkpkSec_ne, hkpkSec_bnd,
    hct_hdr16, hct_lt63, hct_ne, hct_bnd⟩
  have hsec_merge_err :
      (ptsTo secPtr .full secPre ∗
        ptsToUninit (secPtr + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ⊢
      |==> ptsToUninit secPtr 192 := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full secPtr secPre)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have h192 : (192 : Nat) = secPre.length + (192 - secPre.length) := by
      rcases hsecPre_len with h128 | h160 <;> omega
    conv_rhs => rw [h192, ptsToUninit_add (by rcases hsecPre_len with h128 | h160 <;> omega)]
    exact Entails.rfl
  sym_steps to 0x2f0
  cases ctBs with
  | nil =>
    sym_branch hct0
    -- ctBs = [] -> +0x514 -> +0x558 -> +0x574 (tag 7 = NoKeyTypeIdentifier)
    rw [split_sret104_err sretPtr]
    refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_cancel; exact Entails.rfl) fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (sretPtr + 32#64) 24 (by sep_cancel; exact Entails.rfl) fun pay24 hpay24 => ?_
    refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_
    sym_steps to 0x570
    sym_branch hcap0
    sym_bind_regs rbErr
    refine Reaches.bupd_left
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hsec_merge_err) (bupd_frame_r _ _))) ?_
    refine reaches_forget_ptsTo (sp + 8#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
    refine reaches_forget_ptsTo (sp + 16#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
    refine reaches_forget_ptsTo (sp + 24#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
    refine Reaches.mono_pre (by sep_rw [merge_uninit_frame_0x1300 sp]; exact Entails.rfl) ?_
    have hsret_pack := pack_sret_err_copy (block := m.Block) (sretPtr := sretPtr)
      (w1 := ctBoxPtr) (w2 := 1568#64) (tag := 7) (err := .noKeyTypeIdentifier)
      hsret104 (by decide) (fun _ _ => by intro _ h; cases h) hpad4 hpay24 htail48
    refine Reaches.mono_pre ?_
      (bug09_err_dealloc_tail m hpl hcode hrt hm hnoven598 rb0 rbErr secPtr pa sa
        (PqxdhAcceptResultOwn m.Block sretPtr .full (.error .noKeyTypeIdentifier) ∗
          KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
          ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt [] ∗ RestFrame)
        _ hsp0 hsp_ge hsp_rb hx20 rfl hsimd hsec_ne hsec_bnd
        (fun _ => by
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
          rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
          dsimp only [KemKeyPairOwn, RustBoxSliceOwn, res, bug09CtEval]; sep_perm))
    · rw [show (9223372036854775815#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 7 by decide,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 by decide,
          show ptsTo sretPtr .full (leBytes32 (BitVec.truncate 32 1#64)) = ptsToU32 sretPtr .full 1#32 from rfl]
      have hpPub := pack_rustBoxSlice (block := m.Block) dqP hkpkPub_hdr16 hkpkPub_lt63 hkpkPub_ne hkpkPub_bnd
      have hpSec := pack_rustBoxSlice (block := m.Block) dqP hkpkSec_hdr16 hkpkSec_lt63 hkpkSec_ne hkpkSec_bnd
      have hpKpk := pack_kemKeyPair (block := m.Block) dqP hkem32 hkpkPub_len hkpkSec_len
      have hpCt := pack_rustBoxSlice (block := m.Block) dqCt hct_hdr16 hct_lt63 hct_ne hct_bnd
      sep_rw [hsret_pack, hpPub, hpSec, hpKpk, hpCt]
      sep_perm
  | cons b0 ctRest =>
    have hct_nz : (b0 :: ctRest).length ≠ 0 := by simp
    simp only [hct_nz, ↓reduceIte]
    sym_branch hct0
    · exfalso; simp only [beq_iff_eq] at hct0
      have h0 : ((BitVec.ofNat 64 (b0 :: ctRest).length) : BitVec 64).toNat = 0 := by
        simp only [List.length_cons]; rw [hct0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; simp at h0
    · have hct_split_hd : ptsTo ctBuf dqCt (b0 :: ctRest) =
          (ptsToU8 ctBuf dqCt b0 ∗ ptsTo (ctBuf + 1#64) dqCt ctRest) := by
        rw [show b0 :: ctRest = [b0] ++ ctRest from rfl,
            ptsTo_append (by simp only [List.length_cons] at hct_lt63; simp; omega)]; rfl
      rw [hct_split_hd]
      sym_steps to 0x300
      by_cases hb0 : b0 = 8#8
      · subst hb0
        sym_branch hbad_ty
        sym_steps to 0x310
        by_cases hlen1569 : (8#8 :: ctRest).length = 1569
        · have hctRest_len : ctRest.length = 1568 := by simp at hlen1569; omega
          sym_branch hbad_len
          · exfalso; rw [hctRest_len] at hbad_len; simp at hbad_len
          · dsimp only [res, bug09CtEval]
            simp only [show (8#8 != (8#8 : BitVec 8)) = false by decide,
              show ((8#8 :: ctRest).length != 1569) = false by simp [hlen1569],
              Bool.false_eq_true, ↓reduceIte]
            sym_steps to 0x31c
            sym_branch hbad_kpk
            · exfalso; simp [hkpkSec_len] at hbad_kpk
            · sym_bind_regs rbDec
              refine Reaches.mono_pre (by sep_rw [← hct_split_hd]; exact Entails.rfl) ?_
              have hkterm' : Kyber1024DecapsTerminates kpkSec :=
                hkpk_term rfl (by simp [hlen1569])
              have hinner := bug09_post_decaps F kyberDecaps m hpl rt hdecapsLen hsha256 hkyber
                hcode hcrypto hinfoRo hrt hm hmemset hrel_ext hrel_exp hrel_info hnoven rb0 rbDec
                sretPtr paramsPtr secPtr kpkSecBuf ctBuf dqP dqCt kpkSec ctRest secPre
                pa sa physAvail slotsAvail
                (RustBoxSliceOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub ∗
                  ptsToU64 ((paramsPtr + 0xc0#64) + 16#64 + 8#64) dqP (BitVec.ofNat 64 kpkSec.length) ∗
                  (if dqP = .full then m.Block kpkSecBuf kpkSec.length else emp) ∗
                  ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                  ptsToU64 ctBoxPtr dqCt ctBuf ∗
                  ptsToU64 (ctBoxPtr + 8#64) dqCt (BitVec.ofNat 64 (8#8 :: ctRest).length) ∗
                  (if dqCt = .full then m.Block ctBuf (8#8 :: ctRest).length else emp) ∗
                  RestFrame)
                hsp0 hsp_ge hsp_rb hx29 hx19 hx20 hx21 hx22 rfl hsimd hsret104 hsec_ne hsec_bnd
                hsecPre_len hkpkSec_len (by rw [hkpkSec_len] at hkpkSec_bnd; exact hkpkSec_bnd)
                hkterm' hctRest_len (by rw [hlen1569] at hct_bnd; exact hct_bnd)
                hpa_ge hsa_ge hpa_lo hsa_lo
              refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hinner)
              · simp only [show kpkSec.length ≠ 0 by omega, ↓reduceIte,
                  show ((paramsPtr + 0xc0#64) + 16#64) = paramsPtr + 0xd0#64 by bv_omega]
                dsimp only [RustBoxSliceOwn]
                sep_cancel
                refine Entails.trans ?_ (sepExists_intro _ kpkPubBuf)
                rw [pure_eq_emp ⟨hkpkPub_hdr16, hkpkPub_lt63, hkpkPub_ne, hkpkPub_bnd⟩, emp_sepConj]
                sep_perm
              · intro pc'
                apply sepConj_mono_right; apply sepExists_mono; intro rb'
                apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
                apply sepExists_mono; intro pa'; apply sepExists_mono; intro sa'
                apply sepConj_mono_right; apply sepConj_mono_right
                have hpSec := pack_rustBoxSlice (block := m.Block) dqP hkpkSec_hdr16 hkpkSec_lt63 hkpkSec_ne hkpkSec_bnd
                have hpKpk := pack_kemKeyPair (block := m.Block) dqP hkem32 hkpkPub_len hkpkSec_len
                have hpCt := pack_rustBoxSlice (block := m.Block) dqCt hct_hdr16 hct_lt63 hct_ne hct_bnd
                simp only [show kpkSec.length ≠ 0 by omega, ↓reduceIte] at hpSec
                simp only [hct_nz, ↓reduceIte] at hpCt
                have hsec_addr : paramsPtr + 0xd0#64 = (paramsPtr + 0xc0#64) + 16#64 := by bv_omega
                rw [hsec_addr]
                sep_rw [hpSec, hpKpk, hpCt]
                dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
                simp only [hct_nz, ↓reduceIte]
                sep_perm
        · -- ctBs.length ≠ 1569 -> +0x540 -> +0x558 -> +0x574 (tag 34 = InvalidLength)
          have hne_bv : BitVec.ofNat 64 (8#8 :: ctRest).length ≠ 1569#64 := by
            intro h; apply hlen1569
            have h1 := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
          sym_branch hbad_len
          · refine Reaches.mono_pre (by sep_rw [← hct_split_hd]; exact Entails.rfl) ?_
            dsimp only [res, bug09CtEval]
            simp only [show (8#8 != (8#8 : BitVec 8)) = false by decide,
              show ((8#8 :: ctRest).length != 1569) = true from bne_iff_ne.mpr hlen1569,
              Bool.false_eq_true, ↓reduceIte]
            rw [split_sret104_err sretPtr]
            refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_cancel; exact Entails.rfl) fun pad4 hpad4 => ?_
            refine reaches_mat_uninit (sretPtr + 32#64) 24 (by sep_cancel; exact Entails.rfl) fun pay24 hpay24 => ?_
            refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_
            sym_steps to 0x570
            sym_branch hcap0
            sym_bind_regs rbErr
            refine Reaches.bupd_left
              (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hsec_merge_err) (bupd_frame_r _ _))) ?_
            refine reaches_forget_ptsTo (sp + 8#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
            refine reaches_forget_ptsTo (sp + 16#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
            refine reaches_forget_ptsTo (sp + 24#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
            refine Reaches.mono_pre (by sep_rw [merge_uninit_frame_0x1300 sp]; exact Entails.rfl) ?_
            have hsret_pack := pack_sret_err_copy (block := m.Block) (sretPtr := sretPtr)
              (w1 := BitVec.ofNat 64 (ctRest.length + 1)) (w2 := 1568#64) (tag := 34)
              (err := .badKeyLength (8#8 :: ctRest).length)
              hsret104 (by decide) (fun _ _ => by intro _ h; cases h) hpad4 hpay24 htail48
            refine Reaches.mono_pre ?_
              (bug09_err_dealloc_tail m hpl hcode hrt hm hnoven598 rb0 rbErr secPtr pa sa
                (PqxdhAcceptResultOwn m.Block sretPtr .full (.error (.badKeyLength (8#8 :: ctRest).length)) ∗
                  KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                  ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                  RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) ∗ RestFrame)
                _ hsp0 hsp_ge hsp_rb hx20 rfl hsimd hsec_ne hsec_bnd
                (fun _ => by
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
                  rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
                  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]; simp only [hct_nz, ↓reduceIte]; sep_perm))
            · rw [show (9223372036854775842#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 34 by decide,
                  show BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 by decide,
                  show ptsTo sretPtr .full (leBytes32 (BitVec.truncate 32 1#64)) = ptsToU32 sretPtr .full 1#32 from rfl]
              have hpPub := pack_rustBoxSlice (block := m.Block) dqP hkpkPub_hdr16 hkpkPub_lt63 hkpkPub_ne hkpkPub_bnd
              have hpSec := pack_rustBoxSlice (block := m.Block) dqP hkpkSec_hdr16 hkpkSec_lt63 hkpkSec_ne hkpkSec_bnd
              have hpKpk := pack_kemKeyPair (block := m.Block) dqP hkem32 hkpkPub_len hkpkSec_len
              have hpCt := pack_rustBoxSlice (block := m.Block) dqCt hct_hdr16 hct_lt63 hct_ne hct_bnd
              simp only [hct_nz, ↓reduceIte] at hpCt
              sep_rw [hsret_pack, hpPub, hpSec, hpKpk, hpCt]
              sep_perm
          · exfalso; exact hne_bv (by simpa using hbad_len)
      · -- b0 ≠ 8 -> +0x51c -> +0x558 -> +0x574 (tag 31 = BadKeyType)
        have hne_zext : BitVec.zeroExtend 64 b0 ≠ 8#64 := by
          intro h; apply hb0
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b0.isLt; omega)] at h1
          exact BitVec.eq_of_toNat_eq h1
        sym_branch hbad_ty
        · refine Reaches.mono_pre (by sep_rw [← hct_split_hd]; exact Entails.rfl) ?_
          dsimp only [res, bug09CtEval]
          simp only [show (b0 != (8#8 : BitVec 8)) = true from bne_iff_ne.mpr hb0, ↓reduceIte]
          rw [split_sret104_err sretPtr]
          refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_cancel; exact Entails.rfl) fun pad4 hpad4 => ?_
          refine reaches_mat_uninit (sretPtr + 32#64) 24 (by sep_cancel; exact Entails.rfl) fun pay24 hpay24 => ?_
          refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_
          sym_steps to 0x570
          sym_branch hcap0
          sym_bind_regs rbErr
          refine Reaches.bupd_left
            (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hsec_merge_err) (bupd_frame_r _ _))) ?_
          refine reaches_forget_ptsTo (sp + 8#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo (sp + 16#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo (sp + 24#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine Reaches.mono_pre (by sep_rw [merge_uninit_frame_0x1300 sp]; exact Entails.rfl) ?_
          have hsret_pack := pack_sret_err_copy (block := m.Block) (sretPtr := sretPtr)
            (w1 := BitVec.zeroExtend 64 b0) (w2 := 1568#64) (tag := 31) (err := .badKeyType b0)
            hsret104 (by decide) (fun _ _ => by intro _ h; cases h) hpad4 hpay24 htail48
          refine Reaches.mono_pre ?_
            (bug09_err_dealloc_tail m hpl hcode hrt hm hnoven598 rb0 rbErr secPtr pa sa
              (PqxdhAcceptResultOwn m.Block sretPtr .full (.error (.badKeyType b0)) ∗
                KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                RustBoxSliceOwn m.Block ctBoxPtr dqCt (b0 :: ctRest) ∗ RestFrame)
              _ hsp0 hsp_ge hsp_rb hx20 rfl hsimd hsec_ne hsec_bnd
              (fun _ => by
                refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
                refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
                rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
                dsimp only [KemKeyPairOwn, RustBoxSliceOwn]; simp only [hct_nz, ↓reduceIte]; sep_perm))
          · rw [show (9223372036854775839#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 31 by decide,
                show BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 by decide,
                show ptsTo sretPtr .full (leBytes32 (BitVec.truncate 32 1#64)) = ptsToU32 sretPtr .full 1#32 from rfl]
            have hpPub := pack_rustBoxSlice (block := m.Block) dqP hkpkPub_hdr16 hkpkPub_lt63 hkpkPub_ne hkpkPub_bnd
            have hpSec := pack_rustBoxSlice (block := m.Block) dqP hkpkSec_hdr16 hkpkSec_lt63 hkpkSec_ne hkpkSec_bnd
            have hpKpk := pack_kemKeyPair (block := m.Block) dqP hkem32 hkpkPub_len hkpkSec_len
            have hpCt := pack_rustBoxSlice (block := m.Block) dqCt hct_hdr16 hct_lt63 hct_ne hct_bnd
            simp only [hct_nz, ↓reduceIte] at hpCt
            sep_rw [hsret_pack, hpPub, hpSec, hpKpk, hpCt]
            sep_perm
        · exfalso; exact hne_zext (by simpa using hbad_ty)

/-! ## 5. Complete `<Pqxdh as Handshake>::accept` Contract (`bug09_pqxdh_accept_sym_ok`) -/

/-- Atom-addressed `AbiCallOk` contract for `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`,
matching `pqxdhAcceptSpecWith` at `bug09BobPreDecapsOk` and `bug09AcceptEval F kyberDecaps`. -/
theorem bug09_pqxdh_accept_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (halloc_zeroed : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928))
    (hrel_ext : pl.atomAddr mutantHkdfExtractAtomId = pl.atomAddr hkdfExtractAtom.id)
    (hrel_exp : pl.atomAddr mutantHkdfExpandAtomId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (hrel_info : pl.atomAddr mutantPqxdhInfoAtomId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs,
      pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none) :
    AbiCallOk onExit (pl.atomAddr bug09PqxdhAcceptAtom.id) ctx
      (pqxdhAcceptSpecWith bug09BobPreDecapsOk (bug09AcceptEval F kyberDecaps)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  have hnv : ∀ off, (bug09PqxdhAcceptAtom.relocs.any (fun r => r.offset == off)) = true →
      pl.veneerAt bug09PqxdhAcceptAtom.id off = none := fun off hany => by
    obtain ⟨r, hr, ho⟩ := List.any_eq_true.mp hany
    exact (beq_iff_eq.mp ho) ▸ hnoven r hr
  have v02c := hnv 0x2c (by decide)
  have v038 := hnv 0x38 (by decide)
  have v068 := hnv 0x68 (by decide)
  have v0b8 := hnv 0xb8 (by decide)
  have v0d0 := hnv 0xd0 (by decide)
  have v104 := hnv 0x104 (by decide)
  have v114 := hnv 0x114 (by decide)
  have v120 := hnv 0x120 (by decide)
  have v168 := hnv 0x168 (by decide)
  have v180 := hnv 0x180 (by decide)
  have v190 := hnv 0x190 (by decide)
  have v1a0 := hnv 0x1a0 (by decide)
  have v1ac := hnv 0x1ac (by decide)
  have v1f4 := hnv 0x1f4 (by decide)
  have v20c := hnv 0x20c (by decide)
  have v228 := hnv 0x228 (by decide)
  have v234 := hnv 0x234 (by decide)
  have v240 := hnv 0x240 (by decide)
  have v2cc := hnv 0x2cc (by decide)
  have v2e4 := hnv 0x2e4 (by decide)
  have v598 := hnv 0x598 (by decide)
  have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
  have halloc192 := rt.rust_alloc_ok m physAvail slotsAvail hrt hm
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [pqxdhAcceptSpecWith, RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt]
  sym_open_inv as ⟨pad6, hx8, hx0, hsretAl, hsret104, hkterm, hphysNeed, hslotsNeed, hpar304, hpad6,
    hidKp64, hspkKp64⟩
  sym_stack_alloc 4944
  let sp := rb0.sp - 4944#64
  have hsp_lt := rb0.sp.isLt
  have hsub_stack : 4944 ≤ rb0.sp.toNat := by omega
  have hsp20_bnd : (sp + 0x20#64).toNat + 24 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hsub_0x1350 : rb0.sp - 80#64 - 0x1000#64 = sp + 0x300#64 := by dsimp [sp]; bv_omega
  -- Split 4944B stack frame: 8, 16 (sp+8..24 for stp x8, x0), 8, 0x2e0 (0x20..0x300), 8 (probe @ 0x300), 0x978, 0x620, 96, 80
  stack_frame split (rb0.sp - 4944#64) [8, 16, 8, 0x2e0, 8, 0x978, 0x620, 96, 16, 8, 8, 16, 16, 16]
  sym_steps to 0x2c
  rw [hx8, hx0]
  -- Merge the stack-probe slot at sp+0x300 back into ptsToUninit (sp + 0x20) 3168
  refine reaches_forget_ptsTo (sp + 0x300#64) 8 (by dsimp [sp]; sep_cancel; exact Entails.rfl)
    (AtomSep.Pure.leBytes64_length _) ?_
  have hmerge_3168 :
      (ptsToUninit (sp + 0x20#64) 0x2e0 ∗ ptsToUninit (sp + 0x300#64) 8 ∗
        ptsToUninit (sp + 0x308#64) 0x978) ⊢
      ptsToUninit (sp + 0x20#64) 3168 := by
    conv_rhs =>
      rw [show (3168 : Nat) = 0x2e0 + 0x980 from rfl, ptsToUninit_add (by decide),
          show (0x980 : Nat) = 8 + 0x978 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Reaches.mono_pre (by sep_rw [hmerge_3168]; exact Entails.rfl) ?_
  -- Allocate 192B secrets buffer
  sym_call hshim
  have hs1 : HighCsEq rb0 rb_ret := ⟨hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, simdCsEq_trans_csp (simdCsEq_refl rb0) hcs⟩
  sym_steps to 0x38
  rw [Nat.add_sub_cancel_left 4944 (pqxdhAcceptSubStack m)]
  have hpa192 : mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat ≤ physAvail := by
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 by decide]
    dsimp [pqxdhAcceptPhysNeed] at hphysNeed; omega
  have hsa192 : mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat ≤ slotsAvail := by
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 by decide]
    dsimp [pqxdhAcceptSlotsNeed] at hslotsNeed; omega
  have hst_alloc : m.mallocStackNeed ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  have hfree_st : m.freeStackNeed ≤ pqxdhAcceptSubStack m := by
    unfold pqxdhAcceptSubStack; omega
  sym_call halloc192; have hs2 := highCsEq_trans_csp hs1 hcs
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd⟩
  sym_branch hoom192
  · exfalso; simp [hsec_ne] at hoom192
  · sym_bind_regs rbAlloc
    set secPtr := rbAlloc.x0
    have h192n : (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 := rfl
    rw [h192n] at hsec_bnd ⊢
    refine reaches_split_uninit secPtr 32 160 (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_split_uninit (sp + 0x20#64) 24 3144 (by decide) (by dsimp [sp]; sep_cancel; exact Entails.rfl) ?_
    -- Write 32B 0xff and call DH1 = calculate_agreement(ourSpk.sk, theirIk.pk)
    sym_steps to 0x68
    rw [ff32_eq]
    have hsp_norm : rb0.sp - 80#64 - 4096#64 - 768#64 = sp := by dsimp [sp]; bv_omega
    have h192_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) = 192#64 := by decide
    have h32_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := by decide
    have hstp_split :
        ptsTo (rb0.sp - 4944#64 + 8#64) .full (leBytes64 192#64 ++ leBytes64 secPtr) =
        (ptsToU64 (sp + 8#64) .full 192#64 ∗ ptsToU64 (sp + 16#64) .full secPtr) := by
      dsimp only [sp, ptsToU64]
      rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hsp_norm, h192_64, h32_64, hstp_split,
        show (paramsPtr + 64#64) + 32#64 = paramsPtr + 0x60#64 by bv_omega]
    dsimp only [IdentityKeyAt]
    set pa1 := physAvail - mallocPhysCost 192
    set sa1 := slotsAvail - mallocSlotsCost 192
    have hpa1_ge : mallocPhysCost 32 ≤ pa1 := by dsimp [pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega
    have hsa1_ge : mallocSlotsCost 32 ≤ sa1 := by dsimp [sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega
    have hdh1_st : (privateKeyCalculateAgreementSpec m (sp + 0x20#64)
        (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) dqP dqP ourSpkKp.privateKey theirIk.publicKey
        pa1 sa1).stackNeed ≤ pqxdhAcceptSubStack m := by
      dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega
    have hdh1_call := private_key_calculate_agreement_sym_ok m (sp + 0x20#64)
      (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) dqP dqP ourSpkKp.privateKey theirIk.publicKey
      pa1 sa1 hpl rt hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok
    sym_call hdh1_call; have hs3 := highCsEq_trans_csp hs2 hcs
    dsimp only [CurveAgreementResultOwn]
    set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    have hdh1_len : dh1.length = 32 := List.Vector.toList_length _
    by_cases hdh1_zero : dh1 = List.replicate 32 0#8
    · -- DH1 == 0^32 -> error InvalidKeyAgreement (tag 10) -> bug09_err_dealloc_tail
      have hdh1_beq : (dh1 == List.replicate 32 0#8) = true := beq_iff_eq.mpr hdh1_zero
      simp only [hdh1_beq, ↓reduceIte]
      sym_open_inv as ⟨dh1Pad15, _, hdh1_pad15⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, tail8, rfl, htail8⟩ :=
        split_byte_cons_16 dh1Pad15 hdh1_pad15
      -- Merge sp+0x20 (8B tag) + first 8B of sp+0x28 into 16B for ldp x8, x24, [sp+0x20]; ldr x23, [sp+0x30]
      have hdh1_16 :
          (ptsToU64 (sp + 0x20#64) .full 1#64 ∗
            ptsTo ((sp + 0x20#64) + 8#64) .full (3#8 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8)) ⊢
          (ptsTo (sp + 0x20#64) .full (leBytes64 1#64 ++ [3#8, b1, b2, b3, b4, b5, b6, b7]) ∗
            ptsTo ((sp + 0x20#64) + 16#64) .full tail8) := by
        have hsp16 : ptsTo ((sp + 0x20#64) + 8#64) .full
              (3#8 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8) =
            (ptsTo ((sp + 0x20#64) + 8#64) .full [3#8, b1, b2, b3, b4, b5, b6, b7] ∗
              ptsTo ((sp + 0x20#64) + 16#64) .full tail8) := by
          rw [show (3#8 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail8) =
                [3#8, b1, b2, b3, b4, b5, b6, b7] ++ tail8 from rfl,
              ptsTo_append (by simp [htail8])]
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
        rw [hsp16, ← sepConj_assoc]
        refine sepConj_mono_left _ (Entails.of_eq ?_)
        dsimp only [ptsToU64]
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
      refine Reaches.mono_pre (by sep_rw [hdh1_16]; exact Entails.rfl) ?_
      rw [split_sret104_err sretPtr]
      refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_cancel; exact Entails.rfl) fun pad4 hpad4 => ?_
      refine reaches_mat_uninit (sretPtr + 24#64) 8 (by sep_cancel; exact Entails.rfl) fun w2bs hw2bs => ?_
      refine reaches_mat_uninit (sretPtr + 32#64) 24 (by sep_cancel; exact Entails.rfl) fun pay24 hpay24 => ?_
      refine reaches_mat_uninit (sretPtr + 56#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_
      have hlo3 :
          BitVec.zeroExtend 64
              (BitVec.truncate 32
                (word64OfBytesLE [3#8, b1, b2, b3, b4, b5, b6, b7] 0)) &&&
            1095216660735#64 = 3#64 := by
        have hle := AtomSep.Pure.leBytes64_word64OfBytesLE
          (xs := [3#8, b1, b2, b3, b4, b5, b6, b7]) (off := 0) (by simp)
        have hhd : BitVec.extractLsb' 0 8 (word64OfBytesLE [3#8, b1, b2, b3, b4, b5, b6, b7] 0) = 3#8 := by
          simpa [leBytes64] using congrArg List.head? hle
        have hmask : ∀ w : BitVec 64,
            BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& 1095216660735#64 =
            BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 w) := fun w => by
          apply BitVec.eq_of_getLsbD_eq
          intro i
          dsimp only [BitVec.zeroExtend, BitVec.truncate]
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
            Nat.zero_add]
          by_cases h8 : i < 8
          · have hm : (1095216660735#64 : BitVec 64).getLsbD i = true := by
              interval_cases i <;> decide
            have h32 : i < 32 := by omega
            have h64 : i < 64 := by omega
            simp [h8, h32, h64, hm]
          · by_cases h32 : i < 32
            · have hm : (1095216660735#64 : BitVec 64).getLsbD i = false := by
                interval_cases i <;> decide
              simp [h8, hm]
            · simp [h8, h32]
        rw [hmask, hhd]; decide
      sym_steps to 0x84
      sym_branch hgt1
      · sym_steps to 0xdc
        sym_branch hne2
        · sym_steps to 0x574
          sym_bind_regs rbErr1
          refine reaches_forget_ptsTo secPtr 32 (by sep_cancel; exact Entails.rfl) (by decide) ?_
          have hsec_m : (ptsToUninit secPtr 32 ∗ ptsToUninit (secPtr + 32#64) 160) ⊢
              ptsToUninit secPtr 192 := by
            conv_rhs => rw [show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide)]
            sep_cancel
          refine Reaches.mono_pre (by sep_rw [hsec_m]; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo (sp + 8#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo (sp + 16#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo (sp + 24#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo (sp + 0x20#64) 16 (by sep_cancel; exact Entails.rfl)
            (by simp [AtomSep.Pure.leBytes64_length]) ?_
          refine reaches_forget_ptsTo ((sp + 0x20#64) + 16#64) 8 (by sep_cancel; exact Entails.rfl) htail8 ?_
          have hmerge_dh1_sp :
              (ptsToUninit (sp + 0x20#64) 16 ∗ ptsToUninit ((sp + 0x20#64) + 16#64) 8 ∗
                ptsToUninit ((sp + 0x20#64) + 24#64) 3144) ⊢
              ptsToUninit (sp + 0x20#64) 3168 := by
            conv_rhs =>
              rw [show (3168 : Nat) = 16 + 3152 from rfl, ptsToUninit_add (by decide),
                  show (3152 : Nat) = 8 + 3144 from rfl, ptsToUninit_add (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
          refine Reaches.mono_pre (by sep_rw [hmerge_dh1_sp, merge_uninit_frame_0x1300 sp]; exact Entails.rfl) ?_
          have heval_err : bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
              .error .invalidKeyAgreement := by
            dsimp only [bug09AcceptEval]
            rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl,
                hdh1_beq]
            rfl
          rw [heval_err]
          have hw2_eq : ptsTo (sretPtr + 24#64) .full w2bs =
              ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE w2bs 0)) := by
            rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := w2bs) (off := 0) (by omega),
                List.drop_zero, List.take_of_length_le (by omega)]
          rw [hw2_eq]
          have hpack1 := pack_sret_err_copy (block := m.Block) (sretPtr := sretPtr)
            (w1 := 0#64) (w2 := word64OfBytesLE w2bs 0) (tag := 10) (err := .invalidKeyAgreement)
            hsret104 (by decide) (fun _ _ => by intro _ h; cases h) hpad4 hpay24 htail48
          refine Reaches.mono_pre ?_
            (bug09_err_dealloc_tail m hpl hcode hrt hm v598 rb0 rbErr1 secPtr pa1 sa1
              (PqxdhAcceptResultOwn m.Block sretPtr .full (.error .invalidKeyAgreement) ∗
                RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                  ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
                RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs)
              _ hsp0 hsub_stack rfl rfl rfl ⟨rfl, rfl, rfl, simdCsEq_v8_15 hs3.2.2.2⟩ hsec_ne hsec_bnd
              (fun _ => by
                refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa1))
                refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa1))
                rw [pure_eq_emp ⟨by dsimp [pa1, pqxdhAcceptPhysNeed]; omega,
                    by dsimp [sa1, pqxdhAcceptSlotsNeed]; omega⟩, emp_sepConj]
                dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                sep_perm))
          · rw [show (9223372036854775818#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 10 by decide,
                show ptsTo sretPtr .full (leBytes32 (BitVec.truncate 32 1#64)) = ptsToU32 sretPtr .full 1#32 from rfl]
            sep_rw [hpack1]
            dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
            sep_cancel
            refine Entails.trans ?_ (sepExists_intro _ pad6)
            rw [pure_eq_emp ⟨hpar304, hpad6⟩, emp_sepConj, pure_eq_emp hidKp64, emp_sepConj,
                pure_eq_emp hspkKp64, emp_sepConj]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_cancel
        · exfalso; rw [hlo3] at hne2; revert hne2; decide
      · exfalso; rw [hlo3] at hgt1; revert hgt1; decide
    · -- DH1 ≠ 0^32 -> copy 32B dh1 into secPtr + 32, dealloc dh1Buf
      have hdh1_beq : (dh1 == List.replicate 32 0#8) = false := beq_false_of_ne hdh1_zero
      simp only [hdh1_beq, Bool.false_eq_true, ↓reduceIte]
      refine Reaches.mono_pre
        (by sep_rw [unpack_rustBoxSlice_full ((sp + 0x20#64) + 8#64) dh1 (by omega)]; exact Entails.rfl) ?_
      sym_open_inv as ⟨dh1Buf, _, _, hdh1_ne, hdh1_bnd⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hdh1_pair :
          (ptsToU64 (sp + 0x20#64) .full 0#64 ∗
            ptsToU64 (sp + 0x28#64) .full dh1Buf) ⊢
          ptsTo (sp + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 dh1Buf) := by
        dsimp only [ptsToU64]
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine Reaches.mono_pre (by sep_rw [hdh1_pair]; exact Entails.rfl) ?_
      refine reaches_split_uninit (secPtr + 32#64) 32 128 (by decide) (by sep_cancel; exact Entails.rfl) ?_
      rw [hdh1_len]
      sym_steps to 0xb8
      rw [h32_64]
      have hsec32_le : (secPtr + 32#64).toNat ≤ 18446744073709551584 := by bv_omega
      have hsec64_le : (secPtr + 64#64).toNat ≤ 18446744073709551584 := by bv_omega
      have hsec96_le : (secPtr + 96#64).toNat ≤ 18446744073709551584 := by bv_omega
      have hsec128_le : (secPtr + 128#64).toNat ≤ 18446744073709551584 := by bv_omega
      dsimp only [secPtr, rbAlloc] at hsec32_le hsec64_le hsec96_le hsec128_le
      have hmc1 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok (onExit := onExit) .full dh1 hpl.runtime.sym_memcpy)
      sym_call hmc1; have hs4 := highCsEq_trans_csp hs3 hcs
      sym_steps to 0xd0
      set pa2 := pa1 - mallocPhysCost 32
      set sa2 := sa1 - mallocSlotsCost 32
      have hdealloc1 := dealloc_no_refund_ok m dh1Buf 32 pa2 sa2 hpl hrt hm
      refine reaches_forget_ptsTo dh1Buf 32 (by sep_cancel; exact Entails.rfl) hdh1_len ?_
      sym_call hdealloc1; have hs5 := highCsEq_trans_csp hs4 hcs
      -- Join 0xff^32 ++ dh1 at secPtr
      have hsec64 : (ptsTo secPtr .full (List.replicate 32 0xff#8) ∗
          ptsTo (secPtr + 32#64) .full dh1) ⊢
          ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1) := by
        rw [ptsTo_append (by simp [hdh1_len])]; exact Entails.rfl
      refine Reaches.mono_pre (by sep_rw [hsec64]; exact Entails.rfl) ?_
      -- Forget sret24 at sp+0x20 for DH2
      refine reaches_forget_ptsTo (sp + 0x20#64) 16 (by sep_cancel; exact Entails.rfl)
        (by simp [AtomSep.Pure.leBytes64_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x30#64) 8 (by sep_cancel; exact Entails.rfl)
        (AtomSep.Pure.leBytes64_length _) ?_
      have hsp20_16_8 : (ptsToUninit (sp + 0x20#64) 16 ∗ ptsToUninit (sp + 0x30#64) 8) ⊢
          ptsToUninit (sp + 0x20#64) 24 := by
        conv_rhs => rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      have hsp20_24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 8 ∗
          ptsToUninit ((sp + 0x20#64) + 16#64) 8) ⊢ ptsToUninit (sp + 0x20#64) 24 := by
        conv_rhs =>
          rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide),
              show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
      refine Reaches.mono_pre (by sep_rw [hsp20_16_8]; exact Entails.rfl) ?_
      -- DH2: calculate_agreement(ourIdSk, theirEk) at +0x104
      sym_steps to 0x104
      have hpa2_ge : mallocPhysCost 32 ≤ pa2 := by
        dsimp [pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega
      have hsa2_ge : mallocSlotsCost 32 ≤ sa2 := by
        dsimp [sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega
      have hdh2_call := private_key_calculate_agreement_sym_ok m (sp + 0x20#64)
        (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64) dqP dqP ourIdSk theirEk
        pa2 sa2 hpl rt hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok
      sym_call hdh2_call; have hs6 := highCsEq_trans_csp hs5 hcs
      set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      have hdh2_len : dh2.length = 32 := List.Vector.toList_length _
      set pa3 := pa2 - mallocPhysCost 32
      set sa3 := sa2 - mallocSlotsCost 32
      -- Both DH2 branches (error -> alloc_zeroed(32), ok -> dh2Buf) produce `ptsTo secPtr .full (0xff^32 ++ dh1 ++ dh2)` and reach +0x184!
      have hdh2_cont : ∀ (rb2 : MachineRegs),
          rb2.sp = sp → rb2.x29 = rb0.sp - 80#64 → rb2.x19 = sretPtr →
          rb2.x20 = secPtr → rb2.x21 = paramsPtr → rb2.x22 = 96#64 →
          HighCsEq rb0 rb2 →
          Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x184#64)
            (ctx ∗ regsOwn rb2 ∗ StackBelow sp (pqxdhAcceptSubStack m) ∗
              ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗
              ptsToU64 (sp + 16#64) .full secPtr ∗ ptsToU64 (sp + 24#64) .full 96#64 ∗
              ptsToUninit (sp + 0x20#64) 24 ∗ ptsToUninit (sp + 0x38#64) 3144 ∗
              ptsToUninit (sp + 0xc80#64) 1568 ∗ ptsToUninit (sp + 0x12a0#64) 96 ∗
              ptsTo (sp + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (sp + 0x1310#64) .full (leBytes64 rb0.x28) ∗ ptsToUninit (sp + 0x1318#64) 8 ∗
              ptsTo (sp + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
              ptsTo (sp + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
              ptsTo (sp + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
              ptsToUninit sretPtr 104 ∗
              ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗
              ptsToUninit (secPtr + 96#64) 96 ∗ m.Block secPtr 192 ∗
              IdentityKeyAt paramsPtr dqP ourIk ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
              PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
              PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
              IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
              PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
              KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
              ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
              OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
              ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
              ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa3 sa3)
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
              ∃ₛ pa' sa' : Nat,
                ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
                PqxdhAcceptResultOwn m.Block sretPtr .full
                  (bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
                RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                  ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
                RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa' sa') := by
        intro rb2 hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hs_2
        have hx25_2 : rb2.x25 = rb0.x25 := hs_2.1
        have hx26_2 : rb2.x26 = rb0.x26 := hs_2.2.1
        have hx27_2 : rb2.x27 = rb0.x27 := hs_2.2.2.1
        -- DH3: calculate_agreement(ourSpk.sk, theirEk) at +0x190
        sym_steps to 0x190
        have hpa3_ge : mallocPhysCost 32 ≤ pa3 := by
          dsimp [pa3, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega
        have hsa3_ge : mallocSlotsCost 32 ≤ sa3 := by
          dsimp [sa3, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega
        have hdh3_st : (privateKeyCalculateAgreementSpec m (sp + 0x20#64)
            (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64) dqP dqP ourSpkKp.privateKey theirEk
            pa3 sa3).stackNeed ≤ pqxdhAcceptSubStack m := by
          dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega
        have hdh3_call := private_key_calculate_agreement_sym_ok m (sp + 0x20#64)
          (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64) dqP dqP ourSpkKp.privateKey theirEk
          pa3 sa3 hpl rt hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok
        rw [hsp2, hx21_2]
        sym_call hdh3_call; have hs_3a := highCsEq_trans_csp hs_2 hcs
        set dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        have hdh3_len : dh3.length = 32 := List.Vector.toList_length _
        set pa4 := pa3 - mallocPhysCost 32
        set sa4 := sa3 - mallocSlotsCost 32
        have hdh3_cont : ∀ (rb3 : MachineRegs),
            rb3.sp = sp → rb3.x29 = rb0.sp - 80#64 → rb3.x19 = sretPtr →
            rb3.x20 = secPtr → rb3.x21 = paramsPtr → rb3.x22 = 128#64 →
            HighCsEq rb0 rb3 →
            Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x210#64)
              (ctx ∗ regsOwn rb3 ∗ StackBelow sp (pqxdhAcceptSubStack m) ∗
                ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗
                ptsToU64 (sp + 16#64) .full secPtr ∗ ptsToU64 (sp + 24#64) .full 128#64 ∗
                ptsToUninit (sp + 0x20#64) 24 ∗ ptsToUninit (sp + 0x38#64) 3144 ∗
                ptsToUninit (sp + 0xc80#64) 1568 ∗ ptsToUninit (sp + 0x12a0#64) 96 ∗
                ptsTo (sp + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsTo (sp + 0x1310#64) .full (leBytes64 rb0.x28) ∗ ptsToUninit (sp + 0x1318#64) 8 ∗
                ptsTo (sp + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
                ptsTo (sp + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                ptsTo (sp + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                ptsToUninit sretPtr 104 ∗
                ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
                ptsToUninit (secPtr + 128#64) 64 ∗ m.Block secPtr 192 ∗
                IdentityKeyAt paramsPtr dqP ourIk ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
                PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
                IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
                PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
                ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
                RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa4 sa4)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
                StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
                ∃ₛ pa' sa' : Nat,
                  ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
                  PqxdhAcceptResultOwn m.Block sretPtr .full
                    (bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
                  RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
                  RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa' sa') := by
          intro rb3 hsp3 hx29_3 hx19_3 hx20_3 hx21_3 hx22_3 hs_3
          have hx25_3 : rb3.x25 = rb0.x25 := hs_3.1
          have hx26_3 : rb3.x26 = rb0.x26 := hs_3.2.1
          have hx27_3 : rb3.x27 = rb0.x27 := hs_3.2.2.1
          have hmerge24 : (ptsToUninit (sp + 0x20#64) 24 ∗ ptsToUninit (sp + 0x38#64) 3144) ⊢
              ptsToUninit (sp + 0x20#64) 3168 := by
            rw [show (3168 : Nat) = 24 + 3144 from rfl, ptsToUninit_add (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
          -- Optional DH4
          cases ourOpkKp with
          | none =>
            dsimp only [OptKeyPairAt]
            sym_open_inv as ⟨opkTail64, hopk65, htail64⟩
            sym_steps to 0x2e8
            sym_bind_regs rbNone
            refine Reaches.mono_pre (by sep_rw [hmerge24]; exact Entails.rfl) ?_
            have hsec128 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 := by
              simp [hdh1_len, hdh2_len, hdh3_len]
            have heval_eq :
                bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs none =
                bug09CtEval F kyberDecaps kpkSec ctBs
                  (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
              dsimp only [bug09AcceptEval, bug09CtEval]
              rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl,
                  hdh1_beq]
              simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; rfl
            rw [heval_eq]
            have h2e8 := bug09_from_2e8 F kyberDecaps m hpl rt hextCrypto.decaps_len
              hextCrypto.sha256_compress_ok hextSupp.kyber_decaps_term_ok
              hcode hcrypto hinfoRo hrt hm hmemset hrel_ext hrel_exp hrel_info hnoven rb0 rbNone
              sretPtr paramsPtr ctBoxPtr secPtr dqP dqCt kpkPub kpkSec ctBs
              (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) pa4 sa4 physAvail slotsAvail
              (IdentityKeyAt paramsPtr dqP ourIk ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
                PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
                IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
                PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗
                ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP opkTail64 ∗
                ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                ptsTo (paramsPtr + 0x12a#64) dqP pad6)
              hsp0 hsub_stack hsp3 hx29_3 hx19_3 hx20_3 hx21_3 (by rw [hsec128]; exact hx22_3)
              (highCsEq_simd_v8_15 hs_3)
              hsret104 hsec_ne hsec_bnd (Or.inl hsec128)
              (fun hh hl => hkterm (by
                dsimp only [bug09BobPreDecapsOk]
                rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl,
                    bne_iff_ne.mpr hdh1_zero, hh, hl]
                rfl))
              (by dsimp [pa4, pa3, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega)
              (by dsimp [sa4, sa3, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega)
              (by dsimp [pa4, pa3, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega)
              (by dsimp [sa4, sa3, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega)
            refine Reaches.mono_pre (by rw [hsec128]; simp only [Nat.reduceSub]; sep_perm) (Reaches.mono_post ?_ h2e8)
            intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
            apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
            apply sepExists_mono; intro pa'; apply sepExists_mono; intro sa'
            apply sepConj_mono_right; apply sepConj_mono_right
            dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, OptKeyPairAt]
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad6))
            rw [pure_eq_emp ⟨hpar304, hpad6⟩, emp_sepConj, pure_eq_emp hidKp64, emp_sepConj,
                pure_eq_emp hspkKp64, emp_sepConj]
            refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ opkTail64)))))))))
            rw [pure_eq_emp ⟨hopk65, htail64⟩, emp_sepConj]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_perm
          | some opk =>
            dsimp only [OptKeyPairAt, KeyPairAt]
            sym_open_inv as ⟨hopk65, hopk64⟩
            sym_steps to 0x228
            have hpa4_ge : mallocPhysCost 32 ≤ pa4 := by
              dsimp [pa4, pa3, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega
            have hsa4_ge : mallocSlotsCost 32 ≤ sa4 := by
              dsimp [sa4, sa3, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega
            have hdh4_st : (privateKeyCalculateAgreementSpec m (sp + 0x20#64)
                (paramsPtr + 0x109#64) (paramsPtr + 0xa0#64) dqP dqP opk.privateKey theirEk
                pa4 sa4).stackNeed ≤ pqxdhAcceptSubStack m := by
              dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega
            have hdh4_call := private_key_calculate_agreement_sym_ok m (sp + 0x20#64)
              (paramsPtr + 0x109#64) (paramsPtr + 0xa0#64) dqP dqP opk.privateKey theirEk
              pa4 sa4 hpl rt hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok
            rw [hsp3, hx21_3]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sym_call hdh4_call; have hs_4a := highCsEq_trans_csp hs_3 hcs
            set dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
            have hdh4_len : dh4.length = 32 := List.Vector.toList_length _
            set pa5 := pa4 - mallocPhysCost 32
            set sa5 := sa4 - mallocSlotsCost 32
            have hdh4_finish : ∀ (rb4 : MachineRegs),
                rb4.sp = sp → rb4.x29 = rb0.sp - 80#64 → rb4.x19 = sretPtr →
                rb4.x20 = secPtr → rb4.x21 = paramsPtr → rb4.x22 = 160#64 →
                HighCsEq rb0 rb4 →
                Reaches onExit (pl.atomAddr bug09PqxdhAcceptAtom.id + 0x2e8#64)
                  (ctx ∗ regsOwn rb4 ∗ StackBelow sp (pqxdhAcceptSubStack m) ∗
                    ptsToUninit sp 8 ∗ ptsToU64 (sp + 8#64) .full 192#64 ∗
                    ptsToU64 (sp + 16#64) .full secPtr ∗ ptsToU64 (sp + 24#64) .full 160#64 ∗
                    ptsToUninit (sp + 0x20#64) 3168 ∗ ptsToUninit (sp + 0xc80#64) 1568 ∗
                    ptsToUninit (sp + 0x12a0#64) 96 ∗
                    ptsTo (sp + 0x1300#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                    ptsTo (sp + 0x1310#64) .full (leBytes64 rb0.x28) ∗ ptsToUninit (sp + 0x1318#64) 8 ∗
                    ptsTo (sp + 0x1320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
                    ptsTo (sp + 0x1330#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                    ptsTo (sp + 0x1340#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                    ptsToUninit sretPtr 104 ∗
                    ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) ∗
                    ptsToUninit (secPtr + 160#64) 32 ∗ m.Block secPtr 192 ∗
                    IdentityKeyAt paramsPtr dqP ourIk ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
                    PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                    PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
                    IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
                    PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                    KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                    ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                    ptsToU8 (paramsPtr + 0xe8#64) dqP 1#8 ∗
                    PublicKeyAt (paramsPtr + 0xe9#64) dqP opk.publicKey ∗
                    PrivateKeyAt (paramsPtr + 0x109#64) dqP opk.privateKey ∗
                    ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                    ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
                    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa5 sa5)
                  (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
                    StackBelow rb0.sp (4944 + pqxdhAcceptSubStack m) ∗
                    ∃ₛ pa' sa' : Nat,
                      ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa' ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa'⌝ ∗
                      PqxdhAcceptResultOwn m.Block sretPtr .full
                        (bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs (some opk)) ∗
                      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec (some opk) selfSess ∗
                      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap pa' sa') := by
              intro rb4 hsp4 hx29_4 hx19_4 hx20_4 hx21_4 hx22_4 hs_4
              have hsec160 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4).length = 160 := by
                simp [hdh1_len, hdh2_len, hdh3_len, hdh4_len]
              have heval_eq :
                  bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs (some opk) =
                  bug09CtEval F kyberDecaps kpkSec ctBs
                    (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) := by
                dsimp only [bug09AcceptEval, bug09CtEval]
                rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl,
                    hdh1_beq]
                simp only [Bool.false_eq_true, ↓reduceIte]; rfl
              rw [heval_eq]
              have h2e8 := bug09_from_2e8 F kyberDecaps m hpl rt hextCrypto.decaps_len
                hextCrypto.sha256_compress_ok hextSupp.kyber_decaps_term_ok
                hcode hcrypto hinfoRo hrt hm hmemset hrel_ext hrel_exp hrel_info hnoven rb0 rb4
                sretPtr paramsPtr ctBoxPtr secPtr dqP dqCt kpkPub kpkSec ctBs
                (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) pa5 sa5 physAvail slotsAvail
                (IdentityKeyAt paramsPtr dqP ourIk ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
                  PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                  PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
                  IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
                  PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                  ptsToU8 (paramsPtr + 0xe8#64) dqP 1#8 ∗
                  PublicKeyAt (paramsPtr + 0xe9#64) dqP opk.publicKey ∗
                  PrivateKeyAt (paramsPtr + 0x109#64) dqP opk.privateKey ∗
                  ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                  ptsTo (paramsPtr + 0x12a#64) dqP pad6)
                hsp0 hsub_stack hsp4 hx29_4 hx19_4 hx20_4 hx21_4 (by rw [hsec160]; exact hx22_4) hs_4
                hsret104 hsec_ne hsec_bnd (Or.inr hsec160)
                (fun hh hl => hkterm (by
                  dsimp only [bug09BobPreDecapsOk]
                  rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl,
                      bne_iff_ne.mpr hdh1_zero, hh, hl]
                  rfl))
                (by dsimp [pa5, pa4, pa3, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega)
                (by dsimp [sa5, sa4, sa3, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega)
                (by dsimp [pa5, pa4, pa3, pa2, pa1, pqxdhAcceptPhysNeed] at hphysNeed ⊢; omega)
                (by dsimp [sa5, sa4, sa3, sa2, sa1, pqxdhAcceptSlotsNeed] at hslotsNeed ⊢; omega)
              refine Reaches.mono_pre (by rw [hsec160]; simp only [Nat.reduceSub]; sep_perm) (Reaches.mono_post ?_ h2e8)
              intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
              apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
              apply sepExists_mono; intro pa'; apply sepExists_mono; intro sa'
              apply sepConj_mono_right; apply sepConj_mono_right
              dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, OptKeyPairAt]
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad6))
              rw [pure_eq_emp ⟨hpar304, hpad6⟩, emp_sepConj, pure_eq_emp hidKp64, emp_sepConj,
                  pure_eq_emp hspkKp64, emp_sepConj, pure_eq_emp hopk65, emp_sepConj,
                  pure_eq_emp hopk64, emp_sepConj]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              sep_perm
            -- Split DH4 result: zero -> alloc_zeroed(32), nonzero -> dh4Buf
            dsimp only [CurveAgreementResultOwn]
            refine reaches_split_uninit (secPtr + 128#64) 32 32 (by decide) (by sep_cancel; exact Entails.rfl) ?_
            have hst_zeroed : 4928 ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
            have h32_calloc : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ CALLOC_ALLZEROP_ZERO_MAX := by decide
            have h32n : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
            by_cases hdh4_zero : dh4 = List.replicate 32 0#8
            · simp only [show (x25519Ref opk.privateKey.bytes theirEk.bytes).toList = dh4 from rfl,
                beq_iff_eq.mpr hdh4_zero, ↓reduceIte]
              sym_open_inv as ⟨dh4Pad15, _, hdh4_pad15⟩
              sym_steps to 0x234
              sym_call hshim; have hs_4b := highCsEq_trans_csp hs_4a hcs
              sym_steps to 0x240
              sym_call (halloc_zeroed pa4 sa4); have hs_4c := highCsEq_trans_csp hs_4b hcs
              set z4Ptr := rb_ret.x0
              sym_open_inv as ⟨hz4_ne, _, _, hz4_bnd⟩
              rw [h32n] at hz4_bnd ⊢
              sym_branch hoom_z4
              · exfalso; simp [hz4_ne] at hoom_z4
              · rw [hx20_3, hx22_3]
                sym_steps to 0x2cc
                have hmc4 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
                  (memcpy_uninit_sym_ok (onExit := onExit) .full (List.replicate 32 0#8) hpl.runtime.sym_memcpy)
                sym_call hmc4; have hs_4d := highCsEq_trans_csp hs_4c hcs
                sym_steps to 0x2e4
                have hdealloc4 := dealloc_no_refund_ok m z4Ptr 32 pa5 sa5 hpl hrt hm
                refine reaches_forget_ptsTo z4Ptr 32 (by sep_cancel; exact Entails.rfl) (by decide) ?_
                sym_call hdealloc4; have hs_4e := highCsEq_trans_csp hs_4d hcs
                have hsec160_join :
                    (ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
                      ptsTo (secPtr + 128#64) .full (List.replicate 32 0#8)) ⊢
                    ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) := by
                  rw [← hdh4_zero,
                      ptsTo_append (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
                        (by simp [hdh1_len, hdh2_len, hdh3_len, hdh4_len]),
                      show (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 by
                        simp [hdh1_len, hdh2_len, hdh3_len]]
                  exact Entails.rfl
                refine Reaches.mono_pre (by sep_rw [hsec160_join]; exact Entails.rfl) ?_
                refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
                refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [hdh4_pad15]) ?_
                have hm24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 16 ∗
                    ptsToUninit (sp + 0x38#64) 3144) ⊢ ptsToUninit (sp + 0x20#64) 3168 := by
                  conv_rhs =>
                    rw [show (3168 : Nat) = 8 + 3160 from rfl, ptsToUninit_add (by decide),
                        show (3160 : Nat) = 16 + 3144 from rfl, ptsToUninit_add (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
                refine Reaches.mono_pre (by sep_rw [hm24]; exact Entails.rfl) ?_
                rw [h32_64]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                sym_bind_regs rb4Out
                refine Reaches.mono_pre (by sep_perm)
                  (hdh4_finish rb4Out rfl hx29_3 hx19_3 rfl rfl rfl
                    ⟨hx25_3, hx26_3, hx27_3, simdCsEq_v8_15 hs_4e.2.2.2⟩)
            · simp only [show (x25519Ref opk.privateKey.bytes theirEk.bytes).toList = dh4 from rfl,
                beq_false_of_ne hdh4_zero, Bool.false_eq_true, ↓reduceIte]
              refine Reaches.mono_pre
                (by sep_rw [unpack_rustBoxSlice_full ((sp + 0x20#64) + 8#64) dh4 (by omega)]; exact Entails.rfl) ?_
              sym_open_inv as ⟨dh4Buf, _, _, hdh4_ne, hdh4_bnd⟩
              rw [hdh4_len]
              have hdh4_pair :
                  (ptsToU64 ((sp + 0x20#64) + 8#64) .full dh4Buf ∗
                    ptsToU64 (((sp + 0x20#64) + 8#64) + 8#64) .full 32#64) ⊢
                  ptsTo ((sp + 0x20#64) + 8#64) .full (leBytes64 dh4Buf ++ leBytes64 32#64) := by
                dsimp only [ptsToU64]
                rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
                exact Entails.rfl
              refine Reaches.mono_pre (by sep_rw [hdh4_pair]; exact Entails.rfl) ?_
              rw [hx20_3, hx22_3]
              sym_steps to 0x2cc
              have hmc4 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
                (memcpy_uninit_sym_ok (onExit := onExit) .full dh4 hpl.runtime.sym_memcpy)
              sym_call hmc4; have hs_4b := highCsEq_trans_csp hs_4a hcs
              sym_steps to 0x2e4
              have hdealloc4 := dealloc_no_refund_ok m dh4Buf 32 pa5 sa5 hpl hrt hm
              refine reaches_forget_ptsTo dh4Buf 32 (by sep_cancel; exact Entails.rfl) hdh4_len ?_
              sym_call hdealloc4; have hs_4c := highCsEq_trans_csp hs_4b hcs
              have hsec160_join :
                  (ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
                    ptsTo (secPtr + 128#64) .full dh4) ⊢
                  ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) := by
                rw [ptsTo_append (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
                      (by simp [hdh1_len, hdh2_len, hdh3_len, hdh4_len]),
                    show (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128 by
                      simp [hdh1_len, hdh2_len, hdh3_len]]
                exact Entails.rfl
              refine Reaches.mono_pre (by sep_rw [hsec160_join]; exact Entails.rfl) ?_
              refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
              refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
              have hm24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 16 ∗
                  ptsToUninit (sp + 0x38#64) 3144) ⊢ ptsToUninit (sp + 0x20#64) 3168 := by
                conv_rhs =>
                  rw [show (3168 : Nat) = 8 + 3160 from rfl, ptsToUninit_add (by decide),
                      show (3160 : Nat) = 16 + 3144 from rfl, ptsToUninit_add (by decide)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
              refine Reaches.mono_pre (by sep_rw [hm24]; exact Entails.rfl) ?_
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              sym_bind_regs rb4Out
              refine Reaches.mono_pre (by sep_perm)
                (hdh4_finish rb4Out rfl hx29_3 hx19_3 rfl rfl rfl
                  ⟨hx25_3, hx26_3, hx27_3, simdCsEq_v8_15 hs_4c.2.2.2⟩)
        -- Split DH3 result: zero -> alloc_zeroed(32), nonzero -> dh3Buf
        dsimp only [CurveAgreementResultOwn]
        refine reaches_split_uninit (secPtr + 96#64) 32 64 (by decide) (by sep_cancel; exact Entails.rfl) ?_
        have hst_zeroed : 4928 ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
        have h32_calloc : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ CALLOC_ALLZEROP_ZERO_MAX := by decide
        have h32n : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
        by_cases hdh3_zero : dh3 = List.replicate 32 0#8
        · simp only [show (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList = dh3 from rfl,
            beq_iff_eq.mpr hdh3_zero, ↓reduceIte]
          sym_open_inv as ⟨dh3Pad15, _, hdh3_pad15⟩
          sym_steps to 0x1a0
          sym_call hshim; have hs_3b := highCsEq_trans_csp hs_3a hcs
          sym_steps to 0x1ac
          sym_call (halloc_zeroed pa3 sa3); have hs_3c := highCsEq_trans_csp hs_3b hcs
          set z3Ptr := rb_ret.x0
          sym_open_inv as ⟨hz3_ne, _, _, hz3_bnd⟩
          rw [h32n] at hz3_bnd ⊢
          sym_branch hoom_z3
          · exfalso; simp [hz3_ne] at hoom_z3
          · rw [hx20_2, hx22_2]
            sym_steps to 0x1f4
            have hmc3 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
              (memcpy_uninit_sym_ok (onExit := onExit) .full (List.replicate 32 0#8) hpl.runtime.sym_memcpy)
            sym_call hmc3; have hs_3d := highCsEq_trans_csp hs_3c hcs
            sym_steps to 0x20c
            have hdealloc3 := dealloc_no_refund_ok m z3Ptr 32 pa4 sa4 hpl hrt hm
            refine reaches_forget_ptsTo z3Ptr 32 (by sep_cancel; exact Entails.rfl) (by decide) ?_
            sym_call hdealloc3; have hs_3e := highCsEq_trans_csp hs_3d hcs
            have hsec128_join :
                (ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗
                  ptsTo (secPtr + 96#64) .full (List.replicate 32 0#8)) ⊢
                ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
              rw [← hdh3_zero,
                  ptsTo_append (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2)
                    (by simp [hdh1_len, hdh2_len, hdh3_len]),
                  show (List.replicate 32 0xff#8 ++ dh1 ++ dh2).length = 96 by simp [hdh1_len, hdh2_len]]
              exact Entails.rfl
            refine Reaches.mono_pre (by sep_rw [hsec128_join]; exact Entails.rfl) ?_
            refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
            refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [hdh3_pad15]) ?_
            have hm24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 16) ⊢
                ptsToUninit (sp + 0x20#64) 24 := by
              conv_rhs => rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide)]
              sep_cancel
            refine Reaches.mono_pre (by sep_rw [hm24]; exact Entails.rfl) ?_
            rw [h32_64]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sym_bind_regs rb3Out
            refine Reaches.mono_pre (by sep_perm)
              (hdh3_cont rb3Out rfl hx29_2 hx19_2 rfl rfl rfl
                ⟨hx25_2, hx26_2, hx27_2, simdCsEq_v8_15 hs_3e.2.2.2⟩)
        · simp only [show (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList = dh3 from rfl,
            beq_false_of_ne hdh3_zero, Bool.false_eq_true, ↓reduceIte]
          refine Reaches.mono_pre
            (by sep_rw [unpack_rustBoxSlice_full ((sp + 0x20#64) + 8#64) dh3 (by omega)]; exact Entails.rfl) ?_
          sym_open_inv as ⟨dh3Buf, _, _, hdh3_ne, hdh3_bnd⟩
          rw [hdh3_len]
          have hdh3_pair :
              (ptsToU64 ((sp + 0x20#64) + 8#64) .full dh3Buf ∗
                ptsToU64 (((sp + 0x20#64) + 8#64) + 8#64) .full 32#64) ⊢
              ptsTo ((sp + 0x20#64) + 8#64) .full (leBytes64 dh3Buf ++ leBytes64 32#64) := by
            dsimp only [ptsToU64]
            rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
            exact Entails.rfl
          refine Reaches.mono_pre (by sep_rw [hdh3_pair]; exact Entails.rfl) ?_
          rw [hx20_2, hx22_2]
          sym_steps to 0x1f4
          have hmc3 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
            (memcpy_uninit_sym_ok (onExit := onExit) .full dh3 hpl.runtime.sym_memcpy)
          sym_call hmc3; have hs_3b := highCsEq_trans_csp hs_3a hcs
          sym_steps to 0x20c
          have hdealloc3 := dealloc_no_refund_ok m dh3Buf 32 pa4 sa4 hpl hrt hm
          refine reaches_forget_ptsTo dh3Buf 32 (by sep_cancel; exact Entails.rfl) hdh3_len ?_
          sym_call hdealloc3; have hs_3c := highCsEq_trans_csp hs_3b hcs
          have hsec128_join :
              (ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗
                ptsTo (secPtr + 96#64) .full dh3) ⊢
              ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
            rw [ptsTo_append (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2)
                  (by simp [hdh1_len, hdh2_len, hdh3_len]),
                show (List.replicate 32 0xff#8 ++ dh1 ++ dh2).length = 96 by simp [hdh1_len, hdh2_len]]
            exact Entails.rfl
          refine Reaches.mono_pre (by sep_rw [hsec128_join]; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
          have hm24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 16) ⊢
              ptsToUninit (sp + 0x20#64) 24 := by
            conv_rhs => rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide)]
            sep_cancel
          refine Reaches.mono_pre (by sep_rw [hm24]; exact Entails.rfl) ?_
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sym_bind_regs rb3Out
          refine Reaches.mono_pre (by sep_perm)
            (hdh3_cont rb3Out rfl hx29_2 hx19_2 rfl rfl rfl
              ⟨hx25_2, hx26_2, hx27_2, simdCsEq_v8_15 hs_3c.2.2.2⟩)
      -- Split DH2 result: zero -> alloc_zeroed(32), nonzero -> dh2Buf
      dsimp only [CurveAgreementResultOwn]
      refine reaches_split_uninit (secPtr + 64#64) 32 96 (by decide) (by sep_cancel; exact Entails.rfl) ?_
      have hst_zeroed : 4928 ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
      have h32_calloc : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ CALLOC_ALLZEROP_ZERO_MAX := by decide
      have h32n : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
      by_cases hdh2_zero : dh2 = List.replicate 32 0#8
      · simp only [show (x25519Ref ourIdSk.bytes theirEk.bytes).toList = dh2 from rfl,
          beq_iff_eq.mpr hdh2_zero, ↓reduceIte]
        sym_open_inv as ⟨dh2Pad15, _, hdh2_pad15⟩
        sym_steps to 0x114
        sym_call hshim; have hs7 := highCsEq_trans_csp hs6 hcs
        sym_steps to 0x120
        sym_call (halloc_zeroed pa2 sa2); have hs8 := highCsEq_trans_csp hs7 hcs
        set z2Ptr := rb_ret.x0
        sym_open_inv as ⟨hz2_ne, _, _, hz2_bnd⟩
        rw [h32n] at hz2_bnd ⊢
        sym_branch hoom_z2
        · exfalso; simp [hz2_ne] at hoom_z2
        · sym_steps to 0x168
          have hmc2 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
            (memcpy_uninit_sym_ok (onExit := onExit) .full (List.replicate 32 0#8) hpl.runtime.sym_memcpy)
          sym_call hmc2; have hs9 := highCsEq_trans_csp hs8 hcs
          sym_steps to 0x180
          have hdealloc2 := dealloc_no_refund_ok m z2Ptr 32 pa3 sa3 hpl hrt hm
          refine reaches_forget_ptsTo z2Ptr 32 (by sep_cancel; exact Entails.rfl) (by decide) ?_
          sym_call hdealloc2; have hs10 := highCsEq_trans_csp hs9 hcs
          have hsec96_join :
              (ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1) ∗
                ptsTo (secPtr + 64#64) .full (List.replicate 32 0#8)) ⊢
              ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) := by
            rw [← hdh2_zero,
                ptsTo_append (bs1 := List.replicate 32 0xff#8 ++ dh1)
                  (by simp [hdh1_len, hdh2_len]),
                show (List.replicate 32 0xff#8 ++ dh1).length = 64 by simp [hdh1_len]]
            exact Entails.rfl
          refine Reaches.mono_pre (by sep_rw [hsec96_join]; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
          refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [hdh2_pad15]) ?_
          have hm24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 16) ⊢
              ptsToUninit (sp + 0x20#64) 24 := by
            conv_rhs => rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide)]
            sep_cancel
          refine Reaches.mono_pre (by sep_rw [hm24]; exact Entails.rfl) ?_
          rw [h32_64]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sym_bind_regs rb2Out
          refine Reaches.mono_pre (by dsimp only [sp, IdentityKeyAt, ptsToU64]; sep_perm)
            (Reaches.mono_post
              (fun pc' => by
                dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                exact Entails.rfl)
              (hdh2_cont rb2Out rfl rfl rfl rfl rfl rfl
                ⟨rfl, rfl, rfl, simdCsEq_v8_15 hs10.2.2.2⟩))
      · simp only [show (x25519Ref ourIdSk.bytes theirEk.bytes).toList = dh2 from rfl,
          beq_false_of_ne hdh2_zero, Bool.false_eq_true, ↓reduceIte]
        refine Reaches.mono_pre
          (by sep_rw [unpack_rustBoxSlice_full ((sp + 0x20#64) + 8#64) dh2 (by omega)]; exact Entails.rfl) ?_
        sym_open_inv as ⟨dh2Buf, _, _, hdh2_ne, hdh2_bnd⟩
        rw [hdh2_len]
        have hdh2_pair :
            (ptsToU64 ((sp + 0x20#64) + 8#64) .full dh2Buf ∗
              ptsToU64 (((sp + 0x20#64) + 8#64) + 8#64) .full 32#64) ⊢
            ptsTo ((sp + 0x20#64) + 8#64) .full (leBytes64 dh2Buf ++ leBytes64 32#64) := by
          dsimp only [ptsToU64]
          rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
          exact Entails.rfl
        refine Reaches.mono_pre (by sep_rw [hdh2_pair]; exact Entails.rfl) ?_
        sym_steps to 0x168
        have hmc2 := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
          (memcpy_uninit_sym_ok (onExit := onExit) .full dh2 hpl.runtime.sym_memcpy)
        sym_call hmc2; have hs7 := highCsEq_trans_csp hs6 hcs
        sym_steps to 0x180
        have hdealloc2 := dealloc_no_refund_ok m dh2Buf 32 pa3 sa3 hpl hrt hm
        refine reaches_forget_ptsTo dh2Buf 32 (by sep_cancel; exact Entails.rfl) hdh2_len ?_
        sym_call hdealloc2; have hs8 := highCsEq_trans_csp hs7 hcs
        have hsec96_join :
            (ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1) ∗
              ptsTo (secPtr + 64#64) .full dh2) ⊢
            ptsTo secPtr .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) := by
          rw [ptsTo_append (bs1 := List.replicate 32 0xff#8 ++ dh1)
                (by simp [hdh1_len, hdh2_len]),
              show (List.replicate 32 0xff#8 ++ dh1).length = 64 by simp [hdh1_len]]
          exact Entails.rfl
        refine Reaches.mono_pre (by sep_rw [hsec96_join]; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_cancel; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
        refine reaches_forget_ptsTo ((sp + 0x20#64) + 8#64) 16 (by sep_cancel; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes64_length]) ?_
        have hm24 : (ptsToUninit (sp + 0x20#64) 8 ∗ ptsToUninit ((sp + 0x20#64) + 8#64) 16) ⊢
            ptsToUninit (sp + 0x20#64) 24 := by
          conv_rhs => rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide)]
          sep_cancel
        refine Reaches.mono_pre (by sep_rw [hm24]; exact Entails.rfl) ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_bind_regs rb2Out
        refine Reaches.mono_pre (by dsimp only [sp, IdentityKeyAt, ptsToU64]; sep_perm)
          (Reaches.mono_post
            (fun pc' => by
              dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.rfl)
            (hdh2_cont rb2Out rfl rfl rfl rfl rfl rfl
              ⟨rfl, rfl, rfl, simdCsEq_v8_15 hs8.2.2.2⟩))

/-- Symbol-addressed `AbiCallOk` contract for `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`. -/
theorem bug09_pqxdh_accept_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcode : ctx ⊢ CodeAtomLoaded bug09PqxdhAcceptAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hinfoRo : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (halloc_zeroed : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa 4928))
    (hsym : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug09PqxdhAcceptAtom.id)
    (hrel_ext : pl.atomAddr mutantHkdfExtractAtomId = pl.atomAddr hkdfExtractAtom.id)
    (hrel_exp : pl.atomAddr mutantHkdfExpandAtomId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (hrel_info : pl.atomAddr mutantPqxdhInfoAtomId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoven : ∀ r ∈ bug09PqxdhAcceptAtom.relocs,
      pl.veneerAt bug09PqxdhAcceptAtom.id r.offset = none) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpecWith bug09BobPreDecapsOk (bug09AcceptEval F kyberDecaps)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rw [hsym]
  exact bug09_pqxdh_accept_atom_ok m sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail hpl rt hextCrypto hextSupp hcode hcore hcrypto hinfoRo hro hrt hm
    hmemset halloc_zeroed hrel_ext hrel_exp hrel_info hnoven

end BugInjection.Proofs.Computational.Bug09.PqxdhAccept
