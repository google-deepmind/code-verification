/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05InitBob -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.BundleSpec
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.Pqxdh2
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import BugInjection.Proofs.Computational.SynOpk.MdpCommon

/-!
# Straight-Line Mutant `<Pqxdh as Handshake>::accept` Proof for `Natural/Bug05`

Verifies `Natural/Bug05`'s mutated `<Pqxdh as Handshake>::accept` atom
(`bug05PqxdhAcceptAtom`) on the straight-line `bug05BobPre` happy path
(`ourOpkKp = none`, `ctBs.length = 1570 ≥ 1569`, prefix `ctBs.take 1569` valid)
via the 7 literal sub-atom windows in `PrekeyReject.Bug05Atoms`, then wires it
into `Bug05InitBob.bug05_initialize_bob_session_of_ctx_ok` for `RecvWiring`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05Pqxdh

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac GName MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  pers_dup emp bupd_intro ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rdlAllocSpec rustNoAllocShimSpec
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.SignalSession (realCrypto)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolSessionCtx ProtocolMergedRoCtx kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn KemKeyPairOwn ChainKeyAt PublicKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
  publicKeyIsCanonicalSpec_frameX16 publicKeyIsCanonicalSpec_frameX30
  kyberDecapsTermCallSpec kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec
  hkdfExpandMultiInfoSpec_frameX16 hkdfExpandMultiInfoSpec_frameX30
  ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSym CurveAgreementResultOwn
  privateKeyCalculateAgreementSpec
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
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  publicKeyIsCanonicalSym pqxdhAcceptSym initializeBobSessionSym
  OptKeyPairAt HandshakeKeysAt RecipientParamsOwn pqxdhInfoBytes
  pqxdhDeriveKeys hkdfExpand_96_length pqxdhBobPreDecapsOk pqxdhAcceptEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn intro_ro_pqxdhInfo_of_ro dealloc_no_refund_ok
  leBytes128_pair_of_len32 split_bytes96
  simdCsEq_trans_csp reaches_split_uninit reaches_forget_hmacAt
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptSubStack initializeBobSessionSpec
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 reaches_forget_ptsTo reaches_merge_uninit
  pure_eq_emp ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  regs_eq_of_fields split_uninit reaches_bupd_sub
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolExtRoCtx_to_mergedRo)
open LibsignalBinary.Proofs.Protocol.BundleSpec (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem cryptoFullLoadedCtx_sym
)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (
  Sha256HwStorageInv compress256Spec sha256StateAt sha256StateBytes
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Sha512HwStorageInv compress512Spec sha512StateAt
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (
  sha256CompressState_eq_spqrSha256Compress
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement cliInputs0)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full cli_memset_uninit_of_nonProtocol
  nonProtocol_to_cryptoFull nonProtocol_to_protocolExtRo nonProtocol_to_runtime
  nonProtocol_to_wire
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (
  cli_getauxval_hwcap_callee_auxv_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_loaded mainCtx_to_mCtx mainCtx_to_maxLogOff
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cli_decode_varint_slow_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliSpqrInitB2A)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
)
open BugInjection.Proofs.Computational.SynOpk.MdpCommon (
  liftSubSymOk liftSubAtomOk reaches_with_sub exit_sub
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Witness (
  bug05BobPreDecapsOk bug05BobPre bug05BobEval
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05InitBob (
  bug05PqxdhAcceptSpec bug05_initialize_bob_session_of_ctx_ok
)
open BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms (
  bug05PqxdhAcceptAtom bug05HkdfExtractId bug05HkdfExpandId bug05PqxdhInfoId
  b05Win0000Atom b05Win0000_sub b05Win011cAtom b05Win011c_sub
  b05Win0260Atom b05Win0260_sub b05Win031cAtom b05Win031c_sub
  b05Win039cAtom b05Win039c_sub b05Win0474Atom b05Win0474_sub
  b05Win05dcAtom b05Win05dc_sub
)

attribute [local irreducible] fpInv recoverXEven edSmul RuntimeLoadedCtx

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  publicKeyIsCanonicalSpec_frameX16 publicKeyIsCanonicalSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  kyberDecapsTermCallSpec_frameX16 kyberDecapsTermCallSpec_frameX30
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30
  hkdfExpandMultiInfoSpec_frameX16 hkdfExpandMultiInfoSpec_frameX30

/-! ## 1. Pure Packing, Alignment, & Byte-Slice Helpers -/

private theorem qpair_copy_eq (w : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 w) 0) = leBytes128 w := by
  simp [AtomSep.Pure.word128OfBytesLE_leBytes128]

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

private theorem replicate32_ff_eq :
    leBytes128 (~~~(0#128 : BitVec 128)) ++ leBytes128 (~~~(0#128 : BitVec 128)) =
      List.replicate 32 0xff#8 := by decide

private theorem split_ct1570 {ctBs : List (BitVec 8)} (h1570 : ctBs.length = 1570) :
    ∃ b0 c0 cMid cLast,
      ctBs = b0 :: c0 :: (cMid ++ [cLast]) ∧
      cMid.length = 1567 ∧
      ctBs.take 1569 = b0 :: c0 :: cMid := by
  rcases ctBs with _ | ⟨b0, _ | ⟨c0, rest⟩⟩
  · simp at h1570
  · simp at h1570
  · have hrest : rest.length = 1568 := by simp at h1570; omega
    have hne : rest ≠ [] := by intro h; simp [h] at hrest
    let cMid := rest.dropLast
    let cLast := rest.getLast hne
    have hcat : cMid ++ [cLast] = rest := List.dropLast_append_getLast hne
    have hmid : cMid.length = 1567 := by simp [cMid, hrest]
    refine ⟨b0, c0, cMid, cLast, by rw [hcat], hmid, ?_⟩
    rw [← hcat]
    simp only [List.take_succ_cons, List.take_left' hmid]

private theorem split_kpk3168 {kpkSec : List (BitVec 8)} (h3168 : kpkSec.length = 3168) :
    ∃ k0 kTail, kpkSec = k0 :: kTail ∧ kTail.length = 3167 := by
  rcases kpkSec with _ | ⟨k0, kTail⟩
  · simp at h3168
  · exact ⟨k0, kTail, rfl, by simp at h3168; omega⟩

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
  rw [split_hmac144_9_single addr bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  rw [ptsTo_append (addr := addr + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 48#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 80#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 112#64) (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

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

private theorem split_sret104 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 16 ∗
        ptsToUninit (sretPtr + 20#64) 16 ∗ ptsToUninit (sretPtr + 36#64) 16 ∗
        ptsToUninit (sretPtr + 52#64) 16 ∗ ptsToUninit (sretPtr + 68#64) 16 ∗
        ptsToUninit (sretPtr + 84#64) 16 ∗ ptsToUninit (sretPtr + 100#64) 4) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64) (m := 16) (n := 84) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64) (m := 16) (n := 68) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64) (m := 16) (n := 52) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 36) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 20) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8))
    (hokm96 : okm.length = 96) :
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
        ptsTo_append (bs1 := okm.take 32)
          (by rw [hrk32, List.length_append, hck32, hpqr32]; decide), hrk32,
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

private theorem pack_sret_ok (mBlock : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (F : ShaCompress) (sec okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtract F none sec) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsToU32 (sretPtr + 100#64) .full 0#32) ⊢
    PqxdhAcceptResultOwn mBlock sretPtr .full (.ok (pqxdhDeriveKeys F sec)) := by
  have hokm96 : okm.length = 96 := by rw [hokm]; exact hkdfExpand_96_length F _ pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  unfold pqxdhDeriveKeys; dsimp only
  rw [show hkdf F none sec pqxdhInfoBytes 96 = okm from hokm.symm]
  conv =>
    rhs
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    rw [pure_eq_emp hsret104, emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
        pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
        keyToBytes32_bytesToKey32 hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hpqr32,
        ← leBytes128_pair_of_len32 hck32,
        ptsTo_append (addr := sretPtr + 4#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x20#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x40#64) (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Entails.rfl

private theorem pqxdhAcceptEval_post_none (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctRest : List (BitVec 8))
    (hct1568 : ctRest.length = 1568)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk
      (8#8 :: ctRest) none = true) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
      (8#8 :: ctRest) none =
    .ok (pqxdhDeriveKeys F
      (List.replicate 32 0xff#8 ++
        (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
        (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
        kyberDecaps kpkSec ctRest)) := by
  simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at hpreOk
  obtain ⟨⟨⟨⟨⟨⟨hcOk, hd1Ne⟩, hd2Ne⟩, hd3Ne⟩, _⟩, _⟩, _⟩ := hpreOk
  have hd1F : ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd1Ne
  have hd2F : ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd2Ne
  have hd3F : ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false := beq_false_of_ne hd3Ne
  unfold pqxdhAcceptEval; dsimp only; rw [hcOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1F, hd2F, hd3F,
    bne_self_eq_false, List.length_cons, hct1568, List.append_nil, List.append_assoc]

/-! ## 2. Stage 3: `+0x0474` -> `hkdf::expand_multi_info` -> `sret` -> `dealloc(192)` -> `ret` -/

set_option maxHeartbeats 800000 in
private theorem b05_accept_stage3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (rb0 r3 : MachineRegs) (sretPtr secBuf : BitVec 64)
    (sec160 : List (BitVec 8)) (pa' sa' rem : Nat) (Frame : SepProp)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) ctx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec
          F 4096 (m.Heap pa' sa') stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hsp0_lo : 4944 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (_hsp0_hi : rb0.sp.toNat ≤ 2 ^ 64)
    (hrem : Nat.max m.freeStackNeed 5120 ≤ rem)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) (hsecNe : secBuf ≠ 0#64)
    (_hsecLen : sec160.length = 160)
    (hr3_sp : r3.sp = rb0.sp - 4944#64)
    (hr3_x29 : r3.x29 = rb0.sp - 80#64)
    (hr3_x19 : r3.x19 = sretPtr)
    (hr3_x20 : r3.x20 = 192#64)
    (hr3_x21 : r3.x21 = secBuf)
    (hr3_x23 : r3.x23 = (rb0.sp - 4944#64) + 0x20#64)
    (hr3_x25 : r3.x25 = rb0.x25)
    (hr3_x26 : r3.x26 = rb0.x26)
    (hr3_x27 : r3.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r3) :
    let sp := rb0.sp - 4944#64
    let prk := hkdfExtractRawBytes F none sec160
    Reaches onExit (pl.atomAddr bug05PqxdhAcceptAtom.id + 0x0474#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow sp rem ∗
        ptsToUninit sp 32 ∗
        ptsTo (sp + 0x20#64) .full prk ∗
        HmacSha256Own F (sp + 0x40#64) prk [] ∗
        ptsToUninit (sp + 0xd0#64) 2992 ∗
        ptsToUninit (sp + 0xc80#64) 1568 ∗
        ptsTo (sp + 0x12a0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x12b0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x12c0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x12d0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x12e0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x12f0#64) .full (leBytes128 0#128) ∗
        ptsToU64 (sp + 0x1300#64) .full rb0.x29 ∗
        ptsToU64 (sp + 0x1308#64) .full rb0.x30 ∗
        ptsToU64 (sp + 0x1310#64) .full rb0.x28 ∗
        ptsToUninit (sp + 0x1318#64) 8 ∗
        ptsToU64 (sp + 0x1320#64) .full rb0.x24 ∗
        ptsToU64 (sp + 0x1328#64) .full rb0.x23 ∗
        ptsToU64 (sp + 0x1330#64) .full rb0.x22 ∗
        ptsToU64 (sp + 0x1338#64) .full rb0.x21 ∗
        ptsToU64 (sp + 0x1340#64) .full rb0.x20 ∗
        ptsToU64 (sp + 0x1348#64) .full rb0.x19 ∗
        ptsToUninit sretPtr 104 ∗
        ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        m.Heap pa' sa' ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (4944 + rem) ∗
        PqxdhAcceptResultOwn m.Block sretPtr .full (.ok (pqxdhDeriveKeys F sec160)) ∗
        m.Heap pa' sa' ∗ Frame) := by
  intro sp prk
  have hr3_sp' : r3.sp = sp := hr3_sp
  have hr3_x23' : r3.x23 = sp + 0x20#64 := hr3_x23
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none sec160
  have hsp_lt := rb0.sp.isLt
  have hsp_al : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hr3_sp_al : r3.sp.toNat % 16 = 0 := by rw [hr3_sp']; exact hsp_al
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  -- Unpack `HmacSha256Own` at `sp + 0x40` (`144` B)
  dsimp only [HmacSha256Own, HmacSha256At]
  sym_open_inv as ⟨bufPad, _, _, hpad63⟩
  set hmacBs := hmacSha256Bytes F prk [] bufPad
  have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hpad63
  rw [split_hmac144_5 (sp + 0x40#64) hmacBs hhmac144]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Prepare `sp + 0x20` (forget `prk` 32B -> 16+16), `sp + 0xc80` (144 + 1424), `sp + 0x12a0` (96B uninit)
  refine reaches_forget_ptsTo (sp + 0x20#64) 32 (by sep_frame; exact Entails.rfl) hprk32 ?_
  refine reaches_split_uninit (sp + 0x20#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 144 1424 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [split_uninit144_9 (sp + 0xc80#64)]
  -- Forget zeroed 96B at `sp + 0x12a0..0x1300` back to `ptsToUninit 96`
  refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x12b0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x12c0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x12d0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x12e0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x12f0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_merge_uninit (sp + 0x12a0#64) 16 16 (by decide)
    (by rw [show (sp + 0x12a0#64) + BitVec.ofNat 64 16 = sp + 0x12b0#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x12a0#64) 32 16 (by decide)
    (by rw [show (sp + 0x12a0#64) + BitVec.ofNat 64 32 = sp + 0x12c0#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x12a0#64) 48 16 (by decide)
    (by rw [show (sp + 0x12a0#64) + BitVec.ofNat 64 48 = sp + 0x12d0#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x12a0#64) 64 16 (by decide)
    (by rw [show (sp + 0x12a0#64) + BitVec.ofNat 64 64 = sp + 0x12e0#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x12a0#64) 80 16 (by decide)
    (by rw [show (sp + 0x12a0#64) + BitVec.ofNat 64 80 = sp + 0x12f0#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  -- Introduce read-only `pqxdhInfoBytes`
  refine Reaches.mono_pre
    (by sep_rw [intro_ro_pqxdhInfo_of_ro
          (Entails.trans hder (by unfold ProtocolHandshakeKeysDeriveCtx; sep_cancel))]
        exact Entails.rfl) ?_
  sym_open_inv as ⟨hinfoBnd⟩
  -- Enter Window `0x0474`
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win0474Atom 0x0474 0 hcode hpl.no_veneers
    b05Win0474_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win0474Atom.id 0x60
  let plSub := shiftAtomPl pl bug05PqxdhAcceptAtom.id b05Win0474Atom.id 0x0474
  have hinfo_sub : plSub.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id := by
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_ne pl bug05PqxdhAcceptAtom.id b05Win0474Atom.id
          bug05PqxdhInfoId 0x0474 (by decide), haddr_info]
  rw [regs_eq_of_fields r3
    { r3 with sp := sp, x19 := sretPtr, x20 := 192#64, x21 := secBuf,
              x23 := sp + 0x20#64, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27,
              x29 := rb0.sp - 80#64 }
    (h19 := hr3_x19) (h20 := hr3_x20) (h21 := hr3_x21) (h23 := hr3_x23)
    (h25 := hr3_x25) (h26 := hr3_x26) (h27 := hr3_x27) (h29 := hr3_x29) (hsp := hr3_sp)]
  sym_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Pack `HmacSha256At` at `sp + 0xc80`
  have hpack_hmac :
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
    dsimp only [HmacSha256At]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [show hmacSha256Bytes F prk [] bufPad = hmacBs from rfl,
        split_hmac144_9_single (sp + 0xc80#64) hmacBs hhmac144]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hpad63⟩ Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_hmac]; exact Entails.rfl) ?_
  -- Call `hkdf::expand_multi_info`
  have hexp_raw := hkdf_expand_multi_info_atom_ok F (m.Heap pa' sa')
    (sp + 0xc80#64) (sp + 0x20#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (sp + 0x12a0#64) .full .full .discarded prk pqxdhInfoBytes 96
    hcrypto hpl.no_veneers hsha256 hmemcpy hmemset
  have hexp : AbiCallOk onExit (plSub.atomAddr bug05HkdfExpandId)
      (CodeAtomLoaded b05Win0474Atom plSub ∗ ctx)
      (hkdfExpandMultiInfoSpec F (m.Heap pa' sa') (sp + 0xc80#64) (sp + 0x20#64)
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
        (sp + 0x12a0#64) .full .full .discarded prk pqxdhInfoBytes 96) := by
    have h1 := liftSubAtomOk bug05PqxdhAcceptAtom.id b05Win0474Atom 0x0474
      (calleeId := bug05HkdfExpandId) (haddr_expand ▸ hexp_raw) (by decide)
    exact h1
  rw [hinfo_sub, ← ptsToU64_pair_eq (sp + 0x20#64),
      show (sp + 0x20#64) + 8#64 = sp + 0x28#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 46#64) =
        BitVec.ofNat 64 pqxdhInfoBytes.length from rfl,
      show (rb0.sp - 80#64) - 0x60#64 = sp + 0x12a0#64 by dsimp only [sp]; bv_omega]
  sym_call hexp
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  -- Post `hkdf::expand_multi_info`: forget `sp + 0x20..0x30`, `sp + 0x40..0xd0`, `HmacSha256At` at `sp + 0xc80`
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  have hpack_info :
      (ptsToU64 (sp + 0x20#64) .full
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ∗
        ptsToU64 ((sp + 0x20#64) + 8#64) .full (BitVec.ofNat 64 pqxdhInfoBytes.length)) ⊢
      ptsTo (sp + 0x20#64) .full
        (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ++
          leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) := by
    rw [ptsToU64_pair_eq]; exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_info]; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x20#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x40#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x50#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x70#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x90#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0xb0#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_split_uninit (sp + 0x50#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x70#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x90#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xb0#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_hmacAt (sp + 0xc80#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 96 48 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [split_uninit96_6 (sp + 0xc80#64), split_okm96 (sp + 0x12a0#64) okm hokm96,
      split_sret104 sretPtr]
  -- Merge `[0x20..0x40]` (32B), `[0x40..0x60]` (32B), `[0x60..0x80]` (32B) for `stp q, q`
  refine reaches_merge_uninit (sp + 0x20#64) 16 16 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 16 = sp + 0x30#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x40#64) 16 16 (by decide)
    (by rw [show (sp + 0x40#64) + BitVec.ofNat 64 16 = sp + 0x50#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x60#64) 16 16 (by decide)
    (by rw [show (sp + 0x60#64) + BitVec.ofNat 64 16 = sp + 0x70#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  -- Step `+0x04d8..+0x052c` (22 instructions), then merge `[sp+0x40..0x80]` for `ldp q0, q1, [sp, #80]`
  sym_steps 22
  set q2_0 := word128OfBytesLE (List.take 32 (List.drop 32 okm)) 0
  set q2_1 := word128OfBytesLE (List.take 32 (List.drop 32 okm)) 16
  set q3_0 := word128OfBytesLE (List.take 32 (List.drop 64 okm)) 0
  set q3_1 := word128OfBytesLE (List.take 32 (List.drop 64 okm)) 16
  have hmerge_40_60 :
      (ptsTo (sp + 0x40#64) .full (leBytes128 q2_0 ++ leBytes128 q2_1) ∗
        ptsTo (sp + 0x60#64) .full (leBytes128 q3_0 ++ leBytes128 q3_1)) ⊢
      ptsTo (sp + 0x40#64) .full
        ((leBytes128 q2_0 ++ leBytes128 q2_1) ++ (leBytes128 q3_0 ++ leBytes128 q3_1)) := by
    conv_rhs =>
      rw [ptsTo_append (addr := sp + 0x40#64) (by simp [AtomSep.Pure.leBytes128_length])]
    rw [show (leBytes128 q2_0 ++ leBytes128 q2_1).length = 32 by simp [AtomSep.Pure.leBytes128_length],
        show (sp + 0x40#64) + BitVec.ofNat 64 32 = sp + 0x60#64 by bv_omega]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hmerge_40_60]; exact Entails.rfl) ?_
  -- Step `+0x0530..+0x0590` (ends with `b +0x05dc`)
  sym_steps
  have hrs_0 : AtomSep.Pure.readSlice
      ((leBytes128 q2_0 ++ leBytes128 q2_1) ++ (leBytes128 q3_0 ++ leBytes128 q3_1)) 0 16 =
      leBytes128 q2_0 := by
    unfold AtomSep.Pure.readSlice
    simp only [List.append_assoc, List.drop_zero]
    exact List.take_left' (AtomSep.Pure.leBytes128_length q2_0)
  have hrs_16 : AtomSep.Pure.readSlice
      ((leBytes128 q2_0 ++ leBytes128 q2_1) ++ (leBytes128 q3_0 ++ leBytes128 q3_1)) 16 32 =
      leBytes128 q2_1 ++ leBytes128 q3_0 := by
    unfold AtomSep.Pure.readSlice
    simp only [List.append_assoc]
    rw [List.drop_left' (AtomSep.Pure.leBytes128_length q2_0),
        ← List.append_assoc (leBytes128 q2_1) (leBytes128 q3_0) (leBytes128 q3_1),
        List.take_left' (by simp [AtomSep.Pure.leBytes128_length])]
  have hrs_48 : AtomSep.Pure.readSlice
      ((leBytes128 q2_0 ++ leBytes128 q2_1) ++ (leBytes128 q3_0 ++ leBytes128 q3_1)) 48 16 =
      leBytes128 q3_1 := by
    unfold AtomSep.Pure.readSlice
    rw [show (leBytes128 q2_0 ++ leBytes128 q2_1) ++ (leBytes128 q3_0 ++ leBytes128 q3_1) =
          (leBytes128 q2_0 ++ leBytes128 q2_1 ++ leBytes128 q3_0) ++ leBytes128 q3_1 by
          simp [List.append_assoc],
        List.drop_left' (by simp [AtomSep.Pure.leBytes128_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes128_length])]
  simp only [hrs_0, hrs_16, qpair_copy_eq,
    word128OfBytesLE_leBytes128_pair_0, word128OfBytesLE_leBytes128_pair_16,
    BitVec.add_assoc, BitVec.reduceAdd]
  -- Re-split `[sp + 0x40..0x80]` back into `sp + 0x40` (32B) and `sp + 0x60` (32B) for `hforget_locals`
  have hresplit_40_60 :
      ptsTo (sp + 0x40#64) .full
        ((leBytes128 q2_0 ++ leBytes128 q2_1) ++ (leBytes128 q3_0 ++ leBytes128 q3_1)) ⊢
      (ptsTo (sp + 0x40#64) .full (leBytes128 q2_0 ++ leBytes128 q2_1) ∗
        ptsTo (sp + 0x60#64) .full (leBytes128 q3_0 ++ leBytes128 q3_1)) := by
    conv_lhs =>
      rw [ptsTo_append (addr := sp + 0x40#64) (by simp [AtomSep.Pure.leBytes128_length])]
    rw [show (leBytes128 q2_0 ++ leBytes128 q2_1).length = 32 by simp [AtomSep.Pure.leBytes128_length],
        show (sp + 0x40#64) + BitVec.ofNat 64 32 = sp + 0x60#64 by bv_omega]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hresplit_40_60]; exact Entails.rfl) ?_
  -- Pack `PqxdhAcceptResultOwn` at `sretPtr`
  have hprk_eq : prk = hkdfExtract F none sec160 := rfl
  have hokm_eq : okm = hkdfExpand F (hkdfExtract F none sec160) pqxdhInfoBytes 96 := rfl
  have hpack_sret := pack_sret_ok m.Block sretPtr F sec160 okm hokm_eq hsret104
  refine Reaches.mono_pre (by sep_rw [hpack_sret]; exact Entails.rfl) ?_
  -- Exit Window `0x0474` -> Window `0x05dc`
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x05dc#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  -- Forget all locals back into `ptsToUninit sp 4864`
  set q1_0 := word128OfBytesLE (okm.take 32) 0
  set q1_1 := word128OfBytesLE (okm.take 32) 16
  have hforget_locals :
      (ptsToUninit sp 32 ∗
        ptsTo (sp + 0x20#64) .full (leBytes128 q1_0 ++ leBytes128 q1_1) ∗
        ptsTo (sp + 0x40#64) .full (leBytes128 q2_0 ++ leBytes128 q2_1) ∗
        ptsTo (sp + 0x60#64) .full (leBytes128 q3_0 ++ leBytes128 q3_1) ∗
        ptsToUninit (sp + 0x80#64) 16 ∗ ptsToUninit (sp + 0x90#64) 16 ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗ ptsToUninit (sp + 0xb0#64) 16 ∗
        ptsToUninit (sp + 0xc0#64) 16 ∗ ptsToUninit (sp + 0xd0#64) 2992 ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 q1_0) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 q1_1) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 q3_0) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 q3_1) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 q2_0) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 q2_1) ∗
        ptsToUninit (sp + 0xce0#64) 48 ∗ ptsToUninit (sp + 0xd10#64) 1424 ∗
        ptsTo (sp + 0x12a0#64) .full (leBytes128 q1_0) ∗
        ptsTo (sp + 0x12b0#64) .full (leBytes128 q1_1) ∗
        ptsTo (sp + 0x12c0#64) .full (leBytes128 q2_0) ∗
        ptsTo (sp + 0x12d0#64) .full (leBytes128 q2_1) ∗
        ptsTo (sp + 0x12e0#64) .full (leBytes128 q3_0) ∗
        ptsTo (sp + 0x12f0#64) .full (leBytes128 q3_1)) ⊢
      |==> ptsToUninit sp 4864 := by
    have h16 : ∀ w, (leBytes128 w).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
    have h32 : ∀ w1 w2, (leBytes128 w1 ++ leBytes128 w2).length = 32 := fun _ _ => by simp [h16]
    sep_rw [ptsTo_uninit_of_full (sp + 0x20#64) (leBytes128 q1_0 ++ leBytes128 q1_1),
            ptsTo_uninit_of_full (sp + 0x40#64) (leBytes128 q2_0 ++ leBytes128 q2_1),
            ptsTo_uninit_of_full (sp + 0x60#64) (leBytes128 q3_0 ++ leBytes128 q3_1),
            ptsTo_uninit_of_full (sp + 0xc80#64) (leBytes128 q1_0),
            ptsTo_uninit_of_full (sp + 0xc90#64) (leBytes128 q1_1),
            ptsTo_uninit_of_full (sp + 0xca0#64) (leBytes128 q3_0),
            ptsTo_uninit_of_full (sp + 0xcb0#64) (leBytes128 q3_1),
            ptsTo_uninit_of_full (sp + 0xcc0#64) (leBytes128 q2_0),
            ptsTo_uninit_of_full (sp + 0xcd0#64) (leBytes128 q2_1),
            ptsTo_uninit_of_full (sp + 0x12a0#64) (leBytes128 q1_0),
            ptsTo_uninit_of_full (sp + 0x12b0#64) (leBytes128 q1_1),
            ptsTo_uninit_of_full (sp + 0x12c0#64) (leBytes128 q2_0),
            ptsTo_uninit_of_full (sp + 0x12d0#64) (leBytes128 q2_1),
            ptsTo_uninit_of_full (sp + 0x12e0#64) (leBytes128 q3_0),
            ptsTo_uninit_of_full (sp + 0x12f0#64) (leBytes128 q3_1)]
    simp only [h16, h32]
    have hsplit : ∀ (a b n : Nat), a + b = n → n ≤ 2 ^ 64 →
        ptsToUninit sp n = (ptsToUninit sp a ∗ ptsToUninit (sp + BitVec.ofNat 64 a) b) := by
      intro a b n hab hlt; subst hab; exact ptsToUninit_add hlt
    refine Entails.trans ?_ (bupd_intro _)
    conv_rhs =>
      rw [hsplit 4848 16 4864 rfl (by decide), hsplit 4832 16 4848 rfl (by decide),
          hsplit 4816 16 4832 rfl (by decide), hsplit 4800 16 4816 rfl (by decide),
          hsplit 4784 16 4800 rfl (by decide), hsplit 4768 16 4784 rfl (by decide),
          hsplit 3344 1424 4768 rfl (by decide), hsplit 3296 48 3344 rfl (by decide),
          hsplit 3280 16 3296 rfl (by decide), hsplit 3264 16 3280 rfl (by decide),
          hsplit 3248 16 3264 rfl (by decide), hsplit 3232 16 3248 rfl (by decide),
          hsplit 3216 16 3232 rfl (by decide), hsplit 3200 16 3216 rfl (by decide),
          hsplit 208 2992 3200 rfl (by decide), hsplit 192 16 208 rfl (by decide),
          hsplit 176 16 192 rfl (by decide), hsplit 160 16 176 rfl (by decide),
          hsplit 144 16 160 rfl (by decide), hsplit 128 16 144 rfl (by decide),
          hsplit 96 32 128 rfl (by decide), hsplit 64 32 96 rfl (by decide),
          hsplit 32 32 64 rfl (by decide)]
    sep_cancel
  refine reaches_bupd_sub hforget_locals (by sep_frame; exact Entails.rfl) ?_
  -- Enter Window `0x05dc`: `dealloc(secBuf, 192, 1)`, epilogue, `ret`
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win05dcAtom 0x05dc 0 hcode hpl.no_veneers
    b05Win05dc_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win05dcAtom.id 0x4
  have hdealloc := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win05dcAtom 0x05dc
    (dealloc_no_refund_ok m secBuf 192 pa' sa' hpl hrt hm)
  sym_steps
  sym_call hdealloc
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  sym_steps
  have hs3 := simdCsEq_v8_15 hs2
  -- Reclaim saved-regs 80B + locals 4864B -> `StackBelow rb0.sp (4944 + rem)`
  have hforget_save :
      (ptsToUninit sp 4864 ∗
        ptsToU64 (sp + 0x1300#64) .full rb0.x29 ∗ ptsToU64 (sp + 0x1308#64) .full rb0.x30 ∗
        ptsToU64 (sp + 0x1310#64) .full rb0.x28 ∗ ptsToUninit (sp + 0x1318#64) 8 ∗
        ptsToU64 (sp + 0x1320#64) .full rb0.x24 ∗ ptsToU64 (sp + 0x1328#64) .full rb0.x23 ∗
        ptsToU64 (sp + 0x1330#64) .full rb0.x22 ∗ ptsToU64 (sp + 0x1338#64) .full rb0.x21 ∗
        ptsToU64 (sp + 0x1340#64) .full rb0.x20 ∗ ptsToU64 (sp + 0x1348#64) .full rb0.x19) ⊢
      |==> ptsToUninit sp 4944 := by
    dsimp only [ptsToU64]
    sep_rw [ptsTo_uninit_of_full (sp + 0x1300#64) (leBytes64 rb0.x29),
            ptsTo_uninit_of_full (sp + 0x1308#64) (leBytes64 rb0.x30),
            ptsTo_uninit_of_full (sp + 0x1310#64) (leBytes64 rb0.x28),
            ptsTo_uninit_of_full (sp + 0x1320#64) (leBytes64 rb0.x24),
            ptsTo_uninit_of_full (sp + 0x1328#64) (leBytes64 rb0.x23),
            ptsTo_uninit_of_full (sp + 0x1330#64) (leBytes64 rb0.x22),
            ptsTo_uninit_of_full (sp + 0x1338#64) (leBytes64 rb0.x21),
            ptsTo_uninit_of_full (sp + 0x1340#64) (leBytes64 rb0.x20),
            ptsTo_uninit_of_full (sp + 0x1348#64) (leBytes64 rb0.x19)]
    simp only [AtomSep.Pure.leBytes64_length]
    have hsplit : ∀ (a b n : Nat), a + b = n → n ≤ 2 ^ 64 →
        ptsToUninit sp n = (ptsToUninit sp a ∗ ptsToUninit (sp + BitVec.ofNat 64 a) b) := by
      intro a b n hab hlt; subst hab; exact ptsToUninit_add hlt
    refine Entails.trans ?_ (bupd_intro _)
    conv_rhs =>
      rw [hsplit 4936 8 4944 rfl (by decide), hsplit 4928 8 4936 rfl (by decide),
          hsplit 4920 8 4928 rfl (by decide), hsplit 4912 8 4920 rfl (by decide),
          hsplit 4904 8 4912 rfl (by decide), hsplit 4896 8 4904 rfl (by decide),
          hsplit 4888 8 4896 rfl (by decide), hsplit 4880 8 4888 rfl (by decide),
          hsplit 4872 8 4880 rfl (by decide), hsplit 4864 8 4872 rfl (by decide)]
    sep_cancel
  refine reaches_bupd_sub hforget_save (by sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  rw [show sp + 4944#64 = rb0.sp by dsimp only [sp]; bv_omega]
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs3
  sym_ret

/-! ## 3. Stage 2: `+0x039c` -> `memcpy` (kpk, ct[1..1569]) -> `kyber1024::decapsulate` -> `hkdf::extract` -/

set_option maxHeartbeats 800000 in
private theorem b05_accept_stage2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (rb0 r2 : MachineRegs) (sretPtr paramsPtr _ctBoxPtr ctPtr secBuf : BitVec 64)
    (dqP dqCt : Dfrac) (kpkPub kpkSec sec128 : List (BitVec 8))
    (c0 cLast : BitVec 8) (cMid : List (BitVec 8))
    (pa2 sa2 rem : Nat) (Frame : SepProp)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hsha256 : ∀ pa' sa' stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) ctx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec
          F 4096 (m.Heap pa' sa') stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (haddr_extract : pl.atomAddr bug05HkdfExtractId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hsp0_lo : 4944 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_hi : rb0.sp.toNat ≤ 2 ^ 64)
    (hrem : pqxdhAcceptSubStack m ≤ rem)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) (hsecNe : secBuf ≠ 0#64)
    (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hsec128 : sec128.length = 128) (hcmid : cMid.length = 1567)
    (hctBnd : ctPtr.toNat + 1570 ≤ 2 ^ 64)
    (hterm : Kyber1024DecapsTerminates kpkSec)
    (hdecLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hpa2 : mallocPhysCost 32 ≤ pa2) (hsa2 : mallocSlotsCost 32 ≤ sa2)
    (hr2_sp : r2.sp = rb0.sp - 4944#64)
    (hr2_x29 : r2.x29 = rb0.sp - 80#64)
    (hr2_x19 : r2.x19 = sretPtr)
    (hr2_x20 : r2.x20 = paramsPtr)
    (hr2_x21 : r2.x21 = ctPtr)
    (hr2_x25 : r2.x25 = rb0.x25)
    (hr2_x26 : r2.x26 = rb0.x26)
    (hr2_x27 : r2.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 r2) :
    let sp := rb0.sp - 4944#64
    let ss := kyberDecaps kpkSec (c0 :: cMid)
    let pa' := pa2 - mallocPhysCost 32
    let sa' := sa2 - mallocSlotsCost 32
    Reaches onExit (pl.atomAddr bug05PqxdhAcceptAtom.id + 0x039c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow sp rem ∗
        ptsToUninit sp 8 ∗
        ptsToU64 (sp + 8#64) .full 192#64 ∗
        ptsToU64 (sp + 16#64) .full secBuf ∗
        ptsToU64 (sp + 24#64) .full 128#64 ∗
        ptsToUninit (sp + 0x20#64) 3168 ∗
        ptsToUninit (sp + 0xc80#64) 1568 ∗
        ptsToUninit (sp + 0x12a0#64) 96 ∗
        ptsToU64 (sp + 0x1300#64) .full rb0.x29 ∗
        ptsToU64 (sp + 0x1308#64) .full rb0.x30 ∗
        ptsToU64 (sp + 0x1310#64) .full rb0.x28 ∗
        ptsToUninit (sp + 0x1318#64) 8 ∗
        ptsToU64 (sp + 0x1320#64) .full rb0.x24 ∗
        ptsToU64 (sp + 0x1328#64) .full rb0.x23 ∗
        ptsToU64 (sp + 0x1330#64) .full rb0.x22 ∗
        ptsToU64 (sp + 0x1338#64) .full rb0.x21 ∗
        ptsToU64 (sp + 0x1340#64) .full rb0.x20 ∗
        ptsToU64 (sp + 0x1348#64) .full rb0.x19 ∗
        ptsToUninit sretPtr 104 ∗
        ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
        ptsTo (ctPtr + 2#64) dqCt cMid ∗ ptsTo (ctPtr + 1569#64) dqCt [cLast] ∗
        m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (4944 + rem) ∗
        PqxdhAcceptResultOwn m.Block sretPtr .full (.ok (pqxdhDeriveKeys F (sec128 ++ ss))) ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
        ptsTo (ctPtr + 2#64) dqCt cMid ∗ ptsTo (ctPtr + 1569#64) dqCt [cLast] ∗
        m.Heap pa' sa' ∗ Frame) := by
  intro sp ss pa' sa'
  have hr2_sp' : r2.sp = sp := hr2_sp
  have hsp_lt := rb0.sp.isLt
  have hsp_al : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hr2_sp_al : r2.sp.toNat % 16 = 0 := by rw [hr2_sp']; exact hsp_al
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  -- Unpack `KemKeyPairOwn` at `paramsPtr + 0xc0` to read `kpkSec` at `paramsPtr + 0xd0`
  dsimp only [KemKeyPairOwn]
  sym_open_inv as ⟨hkemBnd, hek1568, hdk3168⟩
  rw [show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega]
  have hunp_kpk :
      RustBoxSliceOwn m.Block (paramsPtr + 0xd0#64) dqP kpkSec ⊢
        ∃ₛ kpkPtr : BitVec 64,
          ⌜(paramsPtr + 0xd0#64).toNat + 16 ≤ 2 ^ 64 ∧ 3168 < 2 ^ 63 ∧
            kpkPtr ≠ 0#64 ∧ kpkPtr.toNat + 3168 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (paramsPtr + 0xd0#64) dqP kpkPtr ∗
          ptsToU64 ((paramsPtr + 0xd0#64) + 8#64) dqP 3168#64 ∗
          ptsTo kpkPtr dqP kpkSec ∗ (if dqP = .full then m.Block kpkPtr 3168 else emp) := by
    dsimp only [RustBoxSliceOwn]
    rw [hdk3168]
    simp only [show ¬(3168 = 0) by decide, ↓reduceIte]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hunp_kpk]; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkPtr, hkpkHdrBnd, hkpkLt63, hkpkNe, hkpkBufBnd⟩
  obtain ⟨k0, kTail, hk_eq, hkTail3167⟩ := split_kpk3168 hdk3168
  have hk_split : ptsTo kpkPtr dqP kpkSec =
      (ptsToU8 kpkPtr dqP k0 ∗ ptsTo (kpkPtr + 1#64) dqP kTail) := by
    rw [hk_eq, show k0 :: kTail = [k0] ++ kTail from rfl,
        ptsTo_append (addr := kpkPtr) (by simp [hkTail3167])]
    rfl
  rw [hk_split]
  -- Prepare stack buffers `[sp + 0x20..0xc80]` (1 + 3167) and `[sp + 0xc80..0x12a0]` (1 + 1567)
  refine reaches_split_uninit (sp + 0x20#64) 1 3167 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 1 1567 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x12a0#64) 32 64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  -- Enter Window `0x039c`
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win039cAtom 0x039c 0 hcode hpl.no_veneers
    b05Win039c_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win039cAtom.id 0x24
  have _ := hven b05Win039cAtom.id 0x40
  have _ := hven b05Win039cAtom.id 0x50
  have _ := hven b05Win039cAtom.id 0x54
  have _ := hven b05Win039cAtom.id 0x60
  have _ := hven b05Win039cAtom.id 0xa4
  have _ := hven b05Win039cAtom.id 0xd4
  let plSub := shiftAtomPl pl bug05PqxdhAcceptAtom.id b05Win039cAtom.id 0x039c
  have hmc_kpk := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c (hmemcpy dqP kTail)
  have hmc_ct := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c (hmemcpy dqCt cMid)
  have hdec := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
    (hextSupp.kyber_decaps_term_ok (sp + 0x20#64) (sp + 0xc80#64) (sp + 0x12a0#64)
      .full .full kpkSec (c0 :: cMid))
  have hshim := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  have halloc := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
    (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
  have hdealloc := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
      (dealloc_no_refund_ok m ptr req pa sa hpl hrt hm)
  -- Step `+0x039c..+0x03c0` (`memcpy(sp+0x21, kpkPtr+1, 3167)`)
  rw [regs_eq_of_fields r2
    { r2 with sp := sp, x19 := sretPtr, x20 := paramsPtr, x21 := ctPtr,
              x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x29 := rb0.sp - 80#64 }
    (h19 := hr2_x19) (h20 := hr2_x20) (h21 := hr2_x21)
    (h25 := hr2_x25) (h26 := hr2_x26) (h27 := hr2_x27) (h29 := hr2_x29) (hsp := hr2_sp)]
  sym_steps
  rw [orr_one_of_align16 (sp + 0x20#64) (by bv_omega),
      show (sp + 0x20#64) + 1#64 = sp + 33#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 3167#64) = 3167#64 from rfl]
  sym_call hmc_kpk
  have hs1 := simdCsEq_trans_csp hsimd ‹_›
  -- Step `+0x03c4..+0x03dc` (`memcpy(sp+0xc81, ctPtr+2, 1567)`)
  sym_steps
  rw [orr_one_of_align16 (sp + 0xc80#64) (by bv_omega),
      show (sp + 0xc80#64) + 1#64 = sp + 0xc81#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1567#64) = 1567#64 from rfl]
  sym_call hmc_ct
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  -- Reassemble `kpkSec` at `sp + 0x20` and `c0 :: cMid` at `sp + 0xc80`, then call `kyber1024::decapsulate`
  have hk_join : (ptsTo (sp + 0x20#64) .full [k0] ∗ ptsTo (sp + 33#64) .full kTail) ⊢
      ptsTo (sp + 0x20#64) .full kpkSec := by
    rw [hk_eq, show k0 :: kTail = [k0] ++ kTail from rfl,
        ptsTo_append (addr := sp + 0x20#64) (by simp [hkTail3167]),
        show (sp + 0x20#64) + BitVec.ofNat 64 [k0].length = sp + 33#64 by simp]
    exact Entails.rfl
  have hc_join : (ptsTo (sp + 0xc80#64) .full [c0] ∗ ptsTo (sp + 0xc81#64) .full cMid) ⊢
      ptsTo (sp + 0xc80#64) .full (c0 :: cMid) := by
    rw [show c0 :: cMid = [c0] ++ cMid from rfl,
        ptsTo_append (addr := sp + 0xc80#64) (by simp [hcmid]),
        show (sp + 0xc80#64) + BitVec.ofNat 64 [c0].length = sp + 0xc81#64 by simp]
    exact Entails.rfl
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 k0) = k0 by bv_omega,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 c0) = c0 by bv_omega]
  refine Reaches.mono_pre (by sep_rw [hk_join, hc_join]; exact Entails.rfl) ?_
  sym_steps
  rw [show (rb0.sp - 80#64) - 0x60#64 = sp + 0x12a0#64 by dsimp only [sp]; bv_omega]
  have hsub_dec : 65536 ≤ rem := by
    dsimp only [pqxdhAcceptSubStack] at hrem; omega
  sym_call hdec
  have hs3 := simdCsEq_trans_csp hs2 ‹_›
  -- `no_alloc_shim` + `alloc(32, 1)` -> `ssBuf`
  sym_call hshim
  have hs4 := simdCsEq_trans_csp hs3 ‹_›
  sym_steps
  have hsub_alloc : m.mallocStackNeed ≤ rem := by
    dsimp only [pqxdhAcceptSubStack] at hrem; omega
  sym_call halloc
  have hs5 := simdCsEq_trans_csp hs4 ‹_›
  sym_bind_regs rSs
  sym_open_inv as ⟨hssNe, _, _, hssBnd⟩
  -- Split `ss` (32B at `sp + 0x12a0`), `ssBuf` (32B uninit), and `secBuf + 128` (32B + 32B uninit)
  have hss32 : ss.length = 32 := hdecLen kpkSec (c0 :: cMid) hdk3168 (by simp [hcmid])
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl] at hssBnd ⊢
  rw [show ptsTo (sp + 0x12a0#64) .full ss =
        (ptsTo (sp + 0x12a0#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
          ptsTo (sp + 0x12b0#64) .full (leBytes128 (word128OfBytesLE ss 16))) by
        conv_lhs => rw [← leBytes128_pair_of_len32 hss32]
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
            show (leBytes128 (word128OfBytesLE ss 0)).length = 16 by
              simp [AtomSep.Pure.leBytes128_length],
            show (sp + 0x12a0#64) + 16#64 = sp + 0x12b0#64 by bv_omega]]
  refine reaches_split_uninit (secBuf + 128#64) 32 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  -- Step `+0x0400..+0x0440`: copy `ss` -> `ssBuf` -> `secBuf + 128`, `dealloc(ssBuf, 32, 1)`
  sym_branch hssNull
  · exact False.elim (hssNe (by simpa using hssNull))
  sym_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Forget `ssBuf` back to `ptsToUninit 32` for `dealloc`
  refine reaches_forget_ptsTo rSs.x0 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  have hsub_free : m.freeStackNeed ≤ rem := by
    dsimp only [pqxdhAcceptSubStack] at hrem; omega
  sym_call (hdealloc rSs.x0 32 pa' sa')
  have hs6 := simdCsEq_trans_csp hs5 ‹_›
  -- Reclaim `sp + 0x20` (3168B = 176 + 2992), `sp + 0xc80` (1568B), `sp + 0x12a0` (6x16B), `sp + 0..32`, and merge `sec128 ++ ss`
  refine reaches_forget_ptsTo (sp + 0x20#64) 3168 (by sep_frame; exact Entails.rfl) hdk3168 ?_
  refine reaches_split_uninit (sp + 0x20#64) 176 2992 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0xc80#64) 1568 (by sep_frame; exact Entails.rfl)
    (by simp [hcmid]) ?_
  refine reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x12b0#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_split_uninit (sp + 0x12c0#64) 16 48 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x12d0#64) 16 32 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x12e0#64) 16 16 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  -- Merge `sec128` + `ss` at `secBuf`
  have hmerge_sec :
      (ptsTo secBuf .full sec128 ∗
        ptsTo (secBuf + 128#64) .full
          (leBytes128 (word128OfBytesLE ss 0) ++ leBytes128 (word128OfBytesLE ss 16))) ⊢
      ptsTo secBuf .full (sec128 ++ ss) := by
    rw [leBytes128_pair_of_len32 hss32,
        ptsTo_append (addr := secBuf) (by rw [hsec128, hss32]; decide), hsec128]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hmerge_sec]; exact Entails.rfl) ?_
  -- Step `+0x0444..+0x0470`: zero 96B at `sp + 0x12a0..0x1300`, call `hkdf::extract`
  sym_steps
  have hext_raw := hkdf_extract_atom_ok F (m.Heap pa' sa') (sp + 0x20#64) 0#64 secBuf
    .full .full none (sec128 ++ ss) hcrypto hpl.no_veneers (hsha256 pa' sa') hmemcpy hmemset
  have hext : AbiCallOk onExit (plSub.atomAddr bug05HkdfExtractId)
      (CodeAtomLoaded b05Win039cAtom plSub ∗ ctx)
      (hkdfExtractSpec F (m.Heap pa' sa') (sp + 0x20#64) 0#64 secBuf
        .full .full none (sec128 ++ ss)) :=
    liftSubAtomOk bug05PqxdhAcceptAtom.id b05Win039cAtom 0x039c
      (calleeId := bug05HkdfExtractId) (haddr_extract ▸ hext_raw) (by decide)
  dsimp only [hkdfExtractSpec, HkdfSaltRegs, HkdfSaltMem] at hext
  have hsub_ext : 5120 ≤ rem := by
    dsimp only [pqxdhAcceptSubStack] at hrem; omega
  have hsec160_len : (sec128 ++ ss).length = 160 := by rw [List.length_append, hsec128, hss32]
  have hlen160 : (160#64 : BitVec 64) = BitVec.ofNat 64 (sec128.length + ss.length) := by
    rw [hsec128, hss32]
  have hsec160_bnd : secBuf.toNat + (sec128.length + ss.length) ≤ 2 ^ 64 := by
    rw [hsec128, hss32]; omega
  sym_call hext
  have hs7 := simdCsEq_trans_csp hs6 ‹_›
  -- Exit Window `0x039c` -> Window `0x0474` (Stage 3)
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x0474#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  -- Forget `secBuf` (`sec128 ++ ss` + 32B uninit -> 192B uninit) and `sp + 0..32` (`secVec` header -> 32B uninit)
  refine reaches_forget_ptsTo secBuf 160 (by sep_frame; exact Entails.rfl) hsec160_len ?_
  refine reaches_merge_uninit secBuf 160 32 (by decide)
    (by rw [show secBuf + BitVec.ofNat 64 160 = (secBuf + 128#64) + BitVec.ofNat 64 32 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 8#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 16#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 24#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_merge_uninit sp 8 8 (by decide)
    (by rw [show sp + BitVec.ofNat 64 8 = sp + 8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 16 8 (by decide)
    (by rw [show sp + BitVec.ofNat 64 16 = sp + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 24 8 (by decide)
    (by rw [show sp + BitVec.ofNat 64 24 = sp + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Repack `KemKeyPairOwn` at `paramsPtr + 0xc0` into `Frame`
  have hrepack_kem :
      (RustBoxSliceOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub ∗
        ptsToU64 (paramsPtr + 0xd0#64) dqP kpkPtr ∗
        ptsToU64 ((paramsPtr + 0xd0#64) + 8#64) dqP 3168#64 ∗
        ptsToU8 kpkPtr dqP k0 ∗ ptsTo (kpkPtr + 1#64) dqP kTail ∗
        (if dqP = .full then m.Block kpkPtr 3168 else emp)) ⊢
      KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec := by
    dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
    rw [show (paramsPtr + 0xc0#64) + 16#64 = paramsPtr + 0xd0#64 by bv_omega, hdk3168]
    simp only [show ¬(3168 = 0) by decide, ↓reduceIte]
    refine pure_sepConj_intro_left ⟨hkemBnd, hek1568, True.intro⟩ ?_
    refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ kpkPtr))
    rw [hk_split]
    refine pure_sepConj_intro_left ⟨hkpkHdrBnd, hkpkLt63, hkpkNe, hkpkBufBnd⟩ ?_
    sep_perm
  refine Reaches.mono_pre (by sep_rw [hrepack_kem]; exact Entails.rfl) ?_
  have hrem3 : Nat.max m.freeStackNeed 5120 ≤ rem := by
    simp only [pqxdhAcceptSubStack, Nat.max_le] at hrem ⊢; omega
  sym_bind_regs r3
  simp only [show (24 : Nat) + 8 = 32 from rfl, show (160 : Nat) + 32 = 192 from rfl,
    BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_cancel)
    (Reaches.mono_post (fun _ => pure_sepConj_elim_left fun hpc =>
      pure_sepConj_intro_left hpc (AtomSep.sepExists_mono fun _ => by
        dsimp only [KemKeyPairOwn]
        rw [show (paramsPtr + 192#64) + 16#64 = paramsPtr + 208#64 by bv_omega]
        sep_cancel))
      (b05_accept_stage3_ok F m rb0 r3 sretPtr secBuf (sec128 ++ ss) pa' sa' rem
        (KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
          ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
          ptsTo (ctPtr + 2#64) dqCt cMid ∗ ptsTo (ctPtr + 1569#64) dqCt [cLast] ∗ Frame)
        hpl hcode hcrypto hder hrt hm (hsha256 pa' sa') hmemcpy hmemset
        haddr_expand haddr_info hsp0_lo hsp0_al hsp0_hi hrem3 hsret104 hsecNe hsec160_len
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hs7))

/-! ## 4. Top-Level Mutated `<Pqxdh as Handshake>::accept` (`bug05_pqxdh_accept_atom_ok`) -/

set_option maxHeartbeats 800000 in
/-- Terminating `AbiCallOk` contract for `Natural/Bug05`'s mutated `<Pqxdh as Handshake>::accept`
(`bug05PqxdhAcceptAtom`) under `bug05BobPre`. -/
theorem bug05_pqxdh_accept_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrtMod : RuntimeSatisfiesModule pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcode : ctx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hder : ctx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (haddr_extract : pl.atomAddr bug05HkdfExtractId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) :
    AbiCallOk onExit (pl.atomAddr bug05PqxdhAcceptAtom.id) ctx
      (bug05PqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := bug05PqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [bug05PqxdhAcceptSpec]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hterm, hpre, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨h8, h0, hal, h104, hterm, hpre, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [bug05PqxdhAcceptSpec]
      refine sepExists_elim fun pa => sepExists_elim fun sa =>
        pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [bug05PqxdhAcceptSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hsretAl, hsret104, htermImp, hbobPre, hpa, hsa⟩ => ?_
  rcases hbobPre with ⟨hct1570, rfl, hpreOk⟩
  have hterm : Kyber1024DecapsTerminates kpkSec := by
    apply htermImp
    unfold bug05BobPreDecapsOk
    rw [hpreOk, hct1570]; rfl
  obtain ⟨b0, c0, cMid, cLast, hct_eq, hcmid, hct_take⟩ := split_ct1570 hct1570
  have hpreOk' := hpreOk
  rw [hct_take] at hpreOk'
  have hb0_eq : b0 = 8#8 := by
    have h1 := hpreOk'
    simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, List.head?_cons] at h1
    exact eq_of_beq (show (b0 == 8#8) = true from h1.1.2)
  subst hb0_eq
  have hcan_true : publicKeyIsCanonicalPure theirEk = true := by
    have h1 := hpreOk'
    simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true] at h1
    exact h1.1.1.1.1.1.1
  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  set dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
  have hdh3_len : dh3.length = 32 := (x25519Ref _ _).toList_length
  have hdh1_f : (dh1 == List.replicate 32 0#8) = false := by
    have h1 := hpreOk'
    simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at h1
    exact beq_false_of_ne h1.1.1.1.1.1.2
  have hdh2_f : (dh2 == List.replicate 32 0#8) = false := by
    have h1 := hpreOk'
    simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at h1
    exact beq_false_of_ne h1.1.1.1.1.2
  have hdh3_f : (dh3 == List.replicate 32 0#8) = false := by
    have h1 := hpreOk'
    simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at h1
    exact beq_false_of_ne h1.1.1.1.2
  -- Stack allocation (`4944 = 4864 + 80`)
  sym_stack_alloc 4944
  let sp := rb0.sp - 4944#64
  have hsp0_lo : 4944 ≤ rb0.sp.toNat := by omega
  have hsp0_al : rb0.sp.toNat % 16 = 0 := hsp0
  have hsp0_hi : rb0.sp.toNat ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hsp_al : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_bnd : sp.toNat + 4944 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  -- Split stack locals + saved regs + stack probe slot at `sp + 0x300`
  refine reaches_split_uninit sp 4864 80 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 4864#64) 16 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 4880#64) 8 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 4888#64) 8 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 4896#64) 16 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 4912#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit sp 8 4856 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 8#64) 24 4832 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x20#64) 3168 1664 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x20#64) 736 2432 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x20#64) 24 712 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0x300#64) 8 2424 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 0xc80#64) 1568 96 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- Unpack `RecipientParamsOwn` and `RustBoxSliceOwn` (`ctBoxPtr`)
  sym_open_inv [RecipientParamsOwn] as ⟨pad6, hp304, hpad6⟩
  have hunp_opt : OptKeyPairAt (paramsPtr + 0xe8#64) dqP none ⊢
      (∃ₛ tail64 : List (BitVec 8),
        ⌜(paramsPtr + 0xe8#64).toNat + 65 ≤ 2 ^ 64 ∧ tail64.length = 64⌝ ∗
        ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗
        ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64) := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hunp_opt]; exact Entails.rfl) ?_
  sym_open_inv [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
    as ⟨tail64, hopkBnd, htail64, hidPairBnd, hspkPairBnd⟩
  have hunp_ct :
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ⊢
        ∃ₛ ctPtr : BitVec 64,
          ⌜ctBoxPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1570 < 2 ^ 63 ∧
            ctPtr ≠ 0#64 ∧ ctPtr.toNat + 1570 ≤ 2 ^ 64⌝ ∗
          ptsToU64 ctBoxPtr dqCt ctPtr ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 1570#64 ∗
          ptsTo ctPtr dqCt ctBs ∗ (if dqCt = .full then m.Block ctPtr 1570 else emp) := by
    dsimp only [RustBoxSliceOwn]
    rw [hct1570]
    simp only [show ¬(1570 = 0) by decide, ↓reduceIte]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hunp_ct]; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctPtr, hctHdrBnd, hctLt63, hctNe, hctBufBnd⟩
  have hct_split : ptsTo ctPtr dqCt ctBs =
      (ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
        ptsTo (ctPtr + 2#64) dqCt cMid ∗ ptsTo (ctPtr + 1569#64) dqCt [cLast]) := by
    rw [hct_eq,
        show 8#8 :: c0 :: (cMid ++ [cLast]) = [8#8] ++ ([c0] ++ (cMid ++ [cLast])) from rfl,
        ptsTo_append (addr := ctPtr) (by simp [hcmid])]
    simp only [List.length_singleton]
    rw [ptsTo_append (addr := ctPtr + 1#64) (by simp [hcmid])]
    simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsTo_append (addr := ctPtr + 2#64) (by simp [hcmid])]
    simp only [hcmid, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hct_split]
  -- Helpers for callees
  have hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs =>
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok (onExit := onExit) dq bs hpl.runtime.sym_memcpy)
  have hagr_ok := fun sretP skP pkP dqSk dqPk sk pk pa' sa' =>
    private_key_calculate_agreement_sym_ok (Rep := Rep) m sretP skP pkP dqSk dqPk sk pk pa' sa'
      hpl hrtMod hextCrypto hcore hro hrt hm hextSupp.subtle_black_box_dalek_ok
  have hneed_def : pqxdhAcceptPhysNeed = mallocPhysCost 192 + 5 * mallocPhysCost 32 ∧
      pqxdhAcceptSlotsNeed = mallocSlotsCost 192 + 5 * mallocSlotsCost 32 := ⟨rfl, rfl⟩
  have hsub_def : pqxdhAcceptSubStack m =
      max 65536 (max (4256 + m.mallocStackNeed) (max (160 + m.reallocStackNeed) m.freeStackNeed)) := rfl
  -- Window 1: `+0x0000..+0x00c4` (prologue, `is_canonical`, `alloc(192)`, `0xff^32`, `dh1`)
  rw [← BitVec.add_zero (pl.atomAddr bug05PqxdhAcceptAtom.id)]
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win0000Atom 0x0000 0 hcode hpl.no_veneers
    b05Win0000_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win0000Atom.id 0x30
  have _ := hven b05Win0000Atom.id 0x38
  have _ := hven b05Win0000Atom.id 0x44
  have _ := hven b05Win0000Atom.id 0x74
  have _ := hven b05Win0000Atom.id 0xa4
  have _ := hven b05Win0000Atom.id 0xbc
  have hcan1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (hcanon (paramsPtr + 0xa0#64) dqP theirEk)
  have hshim1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  have halloc1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  set pa1 := physAvail - mallocPhysCost 192
  set sa1 := slotsAvail - mallocSlotsCost 192
  have hagr1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
    (hagr_ok (sp + 0x20#64) (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) dqP dqP
      ourSpkKp.privateKey theirIk.publicKey pa1 sa1)
  have hmc1 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000 (hmemcpy .full dh1)
  have hde1 := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0000Atom 0x0000
      (dealloc_no_refund_ok m ptr req pa sa hpl hrt hm)
  have hsp_80 : sp + 4864#64 = rb0.sp - 80#64 := by dsimp only [sp]; bv_omega
  have hsp_80_16 : sp + 4880#64 = (rb0.sp - 80#64) + 16#64 := by dsimp only [sp]; bv_omega
  have hsp_80_24 : sp + 4888#64 = (rb0.sp - 80#64) + 24#64 := by dsimp only [sp]; bv_omega
  have hsp_80_32 : sp + 4896#64 = (rb0.sp - 80#64) + 32#64 := by dsimp only [sp]; bv_omega
  have hsp_80_48 : sp + 4912#64 = (rb0.sp - 80#64) + 48#64 := by dsimp only [sp]; bv_omega
  have hsp_80_64 : sp + 4928#64 = (rb0.sp - 80#64) + 64#64 := by dsimp only [sp]; bv_omega
  have hsp_probe : sp + 0x300#64 = (rb0.sp - 80#64) - 4096#64 := by dsimp only [sp]; bv_omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp_80, hsp_80_16, hsp_80_24, hsp_80_32, hsp_80_48, hsp_80_64, hsp_probe]
  rw [regs_eq_of_fields rb0 { rb0 with x0 := paramsPtr, x8 := sretPtr } (h0 := hx0) (h8 := hx8)]
  sym_steps
  rw [show ((rb0.sp - 80#64) - 4096#64) - 768#64 = sp by dsimp only [sp]; bv_omega]
  sym_call hcan1
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
  sym_open_inv as ⟨hcan_x0⟩
  sym_branch hcan_br
  · exfalso
    have hbit0 : rb_ret.x0.getLsbD 0 = true := by
      have := congrArg (fun v : BitVec 32 => v.getLsbD 0) hcan_x0
      simpa using this
    rw [hbit0] at hcan_br
    exact Bool.noConfusion hcan_br
  sym_call hshim1
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  sym_steps
  sym_call halloc1
  have hs3 := simdCsEq_trans_csp hs2 ‹_›
  sym_bind_regs rSec
  sym_open_inv as ⟨hsecNe, _, _, hsecBnd⟩
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 192#64)).toNat = 192 from rfl] at hsecBnd ⊢
  -- Split `secBuf` (192B = 32 + 32 + 32 + 32 + 64)
  refine reaches_split_uninit rSec.x0 32 160 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (rSec.x0 + 32#64) 32 128 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (rSec.x0 + 64#64) 32 96 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (rSec.x0 + 96#64) 32 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hsecNull
  · exact False.elim (hsecNe (by simpa using hsecNull))
  sym_steps
  sym_call hagr1
  have hs4 := simdCsEq_trans_csp hs3 ‹_›
  dsimp only [CurveAgreementResultOwn]
  rw [hdh1_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨_⟩
  dsimp only [RustBoxSliceOwn]
  sym_open_inv as ⟨dh1Ptr, _, _, hdh1Ne, hdh1Bnd⟩
  rw [hdh1_len] at hdh1Bnd ⊢
  simp only [show ¬(32 = 0) by decide, ↓reduceIte]
  sym_steps
  sym_call hmc1
  have hs5 := simdCsEq_trans_csp hs4 ‹_›
  sym_steps
  refine reaches_forget_ptsTo dh1Ptr 32 (by sep_frame; exact Entails.rfl) hdh1_len ?_
  set pa2 := pa1 - mallocPhysCost 32
  set sa2 := sa1 - mallocSlotsCost 32
  sym_call (hde1 dh1Ptr 32 pa2 sa2)
  have hs6 := simdCsEq_trans_csp hs5 ‹_›
  sym_steps
  -- Forget dh1 sret (24B) back to `ptsToUninit (sp + 0x20) 24`
  refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x28#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x30#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 8 8 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 8 = sp + 0x28#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 16 8 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 16 = sp + 0x30#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  -- Exit Window 1 -> Window 2 (`+0x011c`, `dh2` + `dh3` call)
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x011c#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win011cAtom 0x011c 0 hcode hpl.no_veneers
    b05Win011c_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win011cAtom.id 0xc
  have _ := hven b05Win011cAtom.id 0x40
  have _ := hven b05Win011cAtom.id 0x58
  have _ := hven b05Win011cAtom.id 0x70
  have hagr2 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c
    (hagr_ok (sp + 0x20#64) (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64) dqP dqP
      ourIdSk theirEk pa2 sa2)
  have hmc2 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c (hmemcpy .full dh2)
  have hde2 := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c
      (dealloc_no_refund_ok m ptr req pa sa hpl hrt hm)
  set pa3 := pa2 - mallocPhysCost 32
  set sa3 := sa2 - mallocSlotsCost 32
  have hagr3 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win011cAtom 0x011c
    (hagr_ok (sp + 0x20#64) (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64) dqP dqP
      ourSpkKp.privateKey theirEk pa3 sa3)
  sym_steps
  sym_call hagr2
  have hs7 := simdCsEq_trans_csp hs6 ‹_›
  dsimp only [CurveAgreementResultOwn]
  rw [hdh2_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨_⟩
  dsimp only [RustBoxSliceOwn]
  sym_open_inv as ⟨dh2Ptr, _, _, hdh2Ne, hdh2Bnd⟩
  rw [hdh2_len] at hdh2Bnd ⊢
  simp only [show ¬(32 = 0) by decide, ↓reduceIte]
  sym_steps
  sym_call hmc2
  have hs8 := simdCsEq_trans_csp hs7 ‹_›
  sym_steps
  refine reaches_forget_ptsTo dh2Ptr 32 (by sep_frame; exact Entails.rfl) hdh2_len ?_
  sym_call (hde2 dh2Ptr 32 pa3 sa3)
  have hs9 := simdCsEq_trans_csp hs8 ‹_›
  -- Forget dh2 sret (24B) back to `ptsToUninit (sp + 0x20) 24`
  refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x28#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x30#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 8 8 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 8 = sp + 0x28#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 16 8 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 16 = sp + 0x30#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  sym_steps
  sym_call hagr3
  have hs10 := simdCsEq_trans_csp hs9 ‹_›
  dsimp only [CurveAgreementResultOwn]
  rw [hdh3_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨_⟩
  dsimp only [RustBoxSliceOwn]
  sym_open_inv as ⟨dh3Ptr, _, _, hdh3Ne, hdh3Bnd⟩
  rw [hdh3_len] at hdh3Bnd ⊢
  simp only [show ¬(32 = 0) by decide, ↓reduceIte]
  sym_steps
  -- Exit Window 2 -> Window 3 (`+0x0260`, `dh3 memcpy` + `dealloc` + `opk = none`)
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x0260#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win0260Atom 0x0260 0 hcode hpl.no_veneers
    b05Win0260_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hven b05Win0260Atom.id 0x20
  have _ := hven b05Win0260Atom.id 0x38
  have hmc3 := liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0260Atom 0x0260 (hmemcpy .full dh3)
  have hde3 := fun ptr req pa sa =>
    liftSubSymOk bug05PqxdhAcceptAtom.id b05Win0260Atom 0x0260
      (dealloc_no_refund_ok m ptr req pa sa hpl hrt hm)
  set pa4 := pa3 - mallocPhysCost 32
  set sa4 := sa3 - mallocSlotsCost 32
  sym_steps
  sym_call hmc3
  have hs11 := simdCsEq_trans_csp hs10 ‹_›
  sym_steps
  refine reaches_forget_ptsTo dh3Ptr 32 (by sep_frame; exact Entails.rfl) hdh3_len ?_
  sym_call (hde3 dh3Ptr 32 pa4 sa4)
  have hs12 := simdCsEq_trans_csp hs11 ‹_›
  sym_steps
  -- Forget dh3 sret (24B) and merge back into `ptsToUninit (sp + 0x20) 3168`
  refine reaches_forget_ptsTo (sp + 0x20#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x28#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x30#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 8 8 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 8 = sp + 0x28#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 16 8 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 16 = sp + 0x30#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x300#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes64_length]) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 24 712 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 24 = sp + 0x38#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x300#64) 8 2424 (by decide)
    (by rw [show (sp + 0x300#64) + BitVec.ofNat 64 8 = sp + 0x308#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x20#64) 736 2432 (by decide)
    (by rw [show (sp + 0x20#64) + BitVec.ofNat 64 736 = sp + 0x300#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  -- Exit Window 3 -> Window 4 (`+0x031c`, check `ctBs.length ≥ 1569`, `ct[0] = 8` -> `b.hs +0x039c`)
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x031c#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_with_sub bug05PqxdhAcceptAtom b05Win031cAtom 0x031c 0 hcode hpl.no_veneers
    b05Win031c_sub (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  sym_steps
  -- Exit Window 4 -> Stage 2 (`+0x039c`)
  refine exit_sub (pl := pl) bug05PqxdhAcceptAtom.id ctx 0x039c#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  -- Merge `secBuf` prefix `0xff^32 ++ dh1 ++ dh2 ++ dh3` (128B)
  set sec128 := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
  have hsec128_len : sec128.length = 128 := by simp [sec128, hdh1_len, hdh2_len, hdh3_len]
  have hmerge128 :
      (ptsTo rSec.x0 .full (leBytes128 (~~~(0#128 : BitVec 128)) ++ leBytes128 (~~~(0#128 : BitVec 128))) ∗
        ptsTo (rSec.x0 + 32#64) .full dh1 ∗ ptsTo (rSec.x0 + 64#64) .full dh2 ∗
        ptsTo (rSec.x0 + 96#64) .full dh3) ⊢
      ptsTo rSec.x0 .full sec128 := by
    rw [replicate32_ff_eq]
    dsimp only [sec128]
    conv_rhs =>
      rw [ptsTo_append (by simp [hdh1_len, hdh2_len, hdh3_len]),
          ptsTo_append (by simp [hdh1_len, hdh2_len]),
          ptsTo_append (by simp [hdh1_len])]
    simp only [List.length_append, List.length_replicate, hdh1_len, hdh2_len]
    sep_perm
  refine Reaches.mono_pre (by sep_rw [hmerge128]; exact Entails.rfl) ?_
  -- Hand off to Stage 2 -> Stage 3 -> ret
  have heval_eq :
      pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec
        (ctBs.take 1569) none =
      .ok (pqxdhDeriveKeys F (sec128 ++ kyberDecaps kpkSec (c0 :: cMid))) := by
    rw [hct_take]
    have h1 := pqxdhAcceptEval_post_none F kyberDecaps ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkSec (c0 :: cMid) (by simp [hcmid]) hpreOk'
    simpa only [sec128, dh1, dh2, dh3, List.append_assoc] using h1
  sym_bind_regs r2
  rw [← ptsToU64_pair_eq (sp + 8#64),
      ← ptsToU64_pair_eq (rb0.sp - 80#64),
      ← ptsToU64_pair_eq ((rb0.sp - 80#64) + 32#64),
      ← ptsToU64_pair_eq ((rb0.sp - 80#64) + 48#64),
      ← ptsToU64_pair_eq ((rb0.sp - 80#64) + 64#64),
      ← hsp_80,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 192#64) = 192#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) + 96#64 = 128#64 from rfl,
      show (736 : Nat) + 2432 = 3168 from rfl,
      Nat.add_sub_cancel_left]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by
      rw [show (paramsPtr + 0xe8#64) + 1#64 = paramsPtr + 233#64 by bv_omega]
      dsimp only [ptsToU64]
      sep_cancel)
    (Reaches.mono_post (fun pc' => ?_)
      (b05_accept_stage2_ok F kyberDecaps m rb0 r2 sretPtr paramsPtr ctBoxPtr ctPtr rSec.x0 dqP dqCt
        kpkPub kpkSec sec128 c0 cLast cMid pa4 sa4 (pqxdhAcceptSubStack m)
        (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
          PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 0x60#64) dqP
            ourSpkKp.privateKey ∗
          PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
          ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗ ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64 ∗
          ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
          ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
          ptsToU64 ctBoxPtr dqCt ctPtr ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 1570#64 ∗
          (if dqCt = .full then m.Block ctPtr 1570 else emp))
        hpl hcode hcrypto hder hrt hm hextSupp
        (fun pa' sa' => hextCrypto.sha256_compress_ok (pa := pa') (sa := sa'))
        hmemcpy hmemset haddr_extract haddr_expand haddr_info
        hsp0_lo hsp0_al hsp0_hi (Nat.le_refl _) hsret104 hsecNe hsecBnd hsec128_len hcmid hctBufBnd hterm
        hextCrypto.decaps_len
        (by dsimp only [pa4, pa3, pa2, pa1]; omega)
        (by dsimp only [sa4, sa3, sa2, sa1]; omega)
        rfl rfl rfl rfl rfl rfl rfl rfl hs12))
  -- Repack `RecipientParamsOwn`, `RustBoxSliceOwn`, and `∃ pa sa` into `bug05PqxdhAcceptSpec.post`
  refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  refine AtomSep.sepExists_mono fun rb' => pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left hcs ?_
  rw [heval_eq]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro _ (pa4 - mallocPhysCost 32))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro _ (sa4 - mallocSlotsCost 32))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by dsimp only [pa4, pa3, pa2, pa1]; omega,
      by dsimp only [sa4, sa3, sa2, sa1]; omega⟩ Entails.rfl)))
  have hrepack_params :
      (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
        PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 0x60#64) dqP
          ourSpkKp.privateKey ∗
        PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
        PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
        ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗ ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64 ∗
        ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
        ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec none selfSess := by
    have hrepack_id :
        (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk) ⊢
        IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk :=
      pure_sepConj_intro_left hidPairBnd Entails.rfl
    have hrepack_spk :
        (PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 0x60#64) dqP
            ourSpkKp.privateKey) ⊢
        KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp := by
      dsimp only [KeyPairAt]
      rw [show (paramsPtr + 0x40#64) + 32#64 = paramsPtr + 0x60#64 by bv_omega]
      exact pure_sepConj_intro_left hspkPairBnd Entails.rfl
    have hrepack_opt :
        (ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗ ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP tail64) ⊢
        OptKeyPairAt (paramsPtr + 0xe8#64) dqP none := by
      dsimp only [OptKeyPairAt]
      refine Entails.trans ?_ (sepExists_intro _ tail64)
      exact pure_sepConj_intro_left ⟨hopkBnd, htail64⟩ Entails.rfl
    dsimp only [RecipientParamsOwn, IdentityKeyAt]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    refine pure_sepConj_intro_left ⟨hp304, hpad6⟩ ?_
    sep_rw [hrepack_id, hrepack_spk, hrepack_opt]
    sep_perm
  have hrepack_ct :
      (ptsToU64 ctBoxPtr dqCt ctPtr ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 1570#64 ∗
        ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
        ptsTo (ctPtr + 2#64) dqCt cMid ∗ ptsTo (ctPtr + 1569#64) dqCt [cLast] ∗
        (if dqCt = .full then m.Block ctPtr 1570 else emp)) ⊢
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs := by
    dsimp only [RustBoxSliceOwn]
    rw [hct1570]
    simp only [show ¬(1570 = 0) by decide, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ ctPtr)
    rw [hct_split]
    exact pure_sepConj_intro_left ⟨hctHdrBnd, hctLt63, hctNe, hctBufBnd⟩ (by sep_perm)
  sep_rw [hrepack_params, hrepack_ct]
  sep_cancel
  exact Entails.rfl

/-! ## 5. CLI Wrapper for `RecvWiring.prekeyReject_bob_recv_disproof` -/

set_option maxRecDepth 4000 in
private theorem b05_cliProtocolExtCrypto_holds
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {inp : CryptoVerification.SignalSession.Inputs}
    {Q0 : CryptoVerification.SignalSession.Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, Q0 o ∧
      CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
      tp phnum lseFlag featWord
    ProtocolExtCrypto onExit pl mainCtx m.Heap realCrypto.F Ed51Rep
      CryptoGames.MLKEM.kyber1024Decaps := by
  intro onExit m mainCtx
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hload
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hctxM : mainCtx ⊢ VerifiedLibraries.Mallocng.MallocngCodeRodataCtx pl _
      (AtomSep.Process.execveAuxvPtr sp0 (cliInputs0 inp))
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries (cliInputs0 inp)
        phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 inp))
      (cliInputs0 inp).init.auxv.randomBytes 0#8 := mainCtx_to_mCtx (m := m)
  have hhwcap := cli_getauxval_hwcap_callee_auxv_of_nonProtocol (onExit := onExit) hpl.full inp sp0
    hstatic (Entails.trans hctxM (by unfold VerifiedLibraries.Mallocng.MallocngCodeRodataCtx; sep_frame))
  have hcfull := nonProtocol_to_cryptoFull hstatic
  have hsym_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_sym pl)
  have hc25519_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl := nonProtocol_to_runtime hstatic
  have hmc : ∀ dqM srcBs, AbiCallOk onExit (pl.symAddr "memcpy") mainCtx (memcpyUninitSpec dqM srcBs) :=
    fun dqM srcBs =>
      AbiCallOk.mono_ctx (Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dqM srcBs hpl.full.cliAll.hrm.sym_memcpy)
  have hsha256_raw : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha256CompressSym) mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec
          realCrypto.F 4096 (cliShaHwStorageInv pl) stPtr blkPtr dqBlk st n bs) := by
    intro stPtr blkPtr dqBlk st n bs
    refine abiCallOk_frame_conseq (Sha512HwStorageInv pl)
      (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
      (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec,
        compress256Spec, sha256StateAt, sha256StateBytes,
        LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.shaStateBytes, cliShaHwStorageInv]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ =>
        Entails.trans (pure_sepConj_intro_left
          (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n from
            ⟨hx0, hx1, hx2, hlen⟩) Entails.rfl) (by sep_perm)
    · dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec,
        compress256Spec, sha256StateAt, sha256StateBytes,
        LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.shaStateBytes, cliShaHwStorageInv, realCrypto]
      rw [sha256CompressState_eq_spqrSha256Compress]; sep_perm
  have hsha512_raw : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha512CompressSym) mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512CompressBlocksCallSpec
          4096 (cliShaHwStorageInv pl) stPtr blkPtr dqBlk st n bs) := by
    intro stPtr blkPtr dqBlk st n bs
    by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs =
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      refine abiCallOk_frame_conseq (Sha256HwStorageInv pl)
        (cf.sym.compress512_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
        (by decide : 304 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
      · dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512CompressBlocksCallSpec,
          compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, cliShaHwStorageInv]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ =>
          Entails.trans (pure_sepConj_intro_left
            (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n from
              ⟨hx0, hx1, hx2, hl⟩) Entails.rfl) (by sep_perm)
      · dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512CompressBlocksCallSpec,
          compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, cliShaHwStorageInv]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512CompressBlocksCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ 1 ≤ n ∧ n < 2 ^ 57 ∧
          bs.length = 128 * n ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧
          blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp 4096 ∗ cliShaHwStorageInv pl ∗
            ptsTo stPtr .full (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes st) ∗
            ptsTo blkPtr dqBlk bs))
        (by sep_perm) (Reaches.pure_left fun ⟨_, _, _, _, _, hl, _, _, _⟩ => False.elim (hlen hl))
  exact
    { decaps_len := cf.mlkem.kyber1024_decaps_len_32
      sha256_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
        abiCallOk_frame_conseq ((cliMkMallocngGib2Raw hpl sp0 inp Q0 phdrAddr phnum γ).Heap pa sa)
          (hsha256_raw stPtr blkPtr dqBlk st n bs) (Nat.le_refl 4096)
          (fun _ => by
            dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec,
              m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
          (fun _ _ => by
            dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha256CompressBlocksCallSpec,
              m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
      sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
        abiCallOk_frame_conseq ((cliMkMallocngGib2Raw hpl sp0 inp Q0 phdrAddr phnum γ).Heap pa sa)
          (hsha512_raw stPtr blkPtr dqBlk st n bs) (Nat.le_refl 4096)
          (fun _ => by
            dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512CompressBlocksCallSpec,
              m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
          (fun _ _ => by
            dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512CompressBlocksCallSpec,
              m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
      x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_dh_ok (by decide : 1808 ≤ 4096) skPtr pkPtr sretPtr dqSk dqPk sk pk hc25519_ctx)
      x25519_pub_from_static_ok := fun sretPtr skPtr dqSk skBs => by
        have hpk := AbiCallOk.mono_ctx hc25519_ctx
          ((cf.curve25519.montgomery (onExit := onExit)
            (ctx := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Curve25519LoadedCtx pl) Entails.rfl).sym_x25519_pk_from_static_ok sretPtr skPtr dqSk skBs)
        refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk skBs)
          (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_) hpk
        dsimp only [x25519PublicKeyFromSecretSpec,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.x25519PublicFromStaticCallSpec]
        rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl
      x25519_shared_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_shared_drop_ok 512 ptr bs hc25519_ctx)
      x25519_static_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)
      mont_to_ed_ok := fun uPtr sretPtr dq u sign =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dq u sign hc25519_ctx)
      ed_torsion_free_ok := fun ptPtr dq pt Pt hplTf htfCtx =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_torsion_free_ok (by decide : 4848 ≤ 8192) ptPtr dq pt Pt hplTf hc25519_ctx htfCtx hmc)
      ed_compress_ok := fun ptPtr sretPtr dq pt Pt =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt Pt hc25519_ctx)
      ed_neg_ok := fun ptPtr sretPtr pt Pt =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_neg_ok 2048 ptPtr sretPtr pt Pt hc25519_ctx)
      ed_dsmb_ok := fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt Pt b =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt Pt b hc25519_ctx hmc)
      scalar_mod_ok := fun inPtr sretPtr a =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519_ctx)
      scalar_wide_ok := fun inPtr sretPtr dq a =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519_ctx) }

private theorem b05_cliProtocolExtSupplement_holds
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {inp : CryptoVerification.SignalSession.Inputs}
    {Q0 : CryptoVerification.SignalSession.Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, Q0 o ∧
      CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
      tp phnum lseFlag featWord
    ProtocolExtSupplement onExit pl mainCtx CryptoGames.MLKEM.kyber1024Decaps := by
  intro onExit m mainCtx
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hload
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hcfull := nonProtocol_to_cryptoFull hstatic
  exact
    { subtle_black_box_dalek_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.subtle_black_box_u8_ok (Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)))
      subtle_black_box_hpke_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hstatic))
      kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_decaps_term_ok (Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl))
            65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }

/-- CLI-level `initialize_bob_session` discharge for `Natural/Bug05`, plugging
`bug05_pqxdh_accept_atom_ok` into `bug05_initialize_bob_session_of_ctx_ok`. -/
theorem cli_bug05_initialize_bob_session_ok
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {inp : CryptoVerification.SignalSession.Inputs}
    {Q0 : CryptoVerification.SignalSession.Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalBinary.Proofs.LinkBase.LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hnp_load : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hder : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hinit : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hacc_mut : LoadedCtx ⊢ CodeAtomLoaded bug05PqxdhAcceptAtom pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug05PqxdhAcceptAtom.id)
    (haddr_extract : pl.atomAddr bug05HkdfExtractId = pl.atomAddr hkdfExtractAtom.id)
    (haddr_expand : pl.atomAddr bug05HkdfExpandId = pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_info : pl.atomAddr bug05PqxdhInfoId =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair)
    (tIk : IdentityKey) (tEk : PublicKey)
    (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair)
    (pa sa : Nat) :
    let hplStart := cliStartupPlacement_of_full hfull
    let onExit := fun out => ∃ o, Q0 o ∧
      CryptoVerification.SignalSession.OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hplStart sp0 inp Q0 phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr entryAddr
      tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) mainCtx
      (initializeBobSessionSpec m.Heap m.Block bug05BobPreDecapsOk bug05BobEval
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS
        rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
        bug05BobPre) := by
  intro hplStart onExit m mainCtx
  have hstatic : mainCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    mainCtx_to_loaded hnp_load
  have hcrypto := b05_cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (inp := inp) (Q0 := Q0)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hplStart hnp_load
  have hsupp := b05_cliProtocolExtSupplement_holds (sp0 := sp0) (tp := tp) (inp := inp) (Q0 := Q0)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hplStart hwire hnp_load
  have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
  have hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) mainCtx
        (publicKeyIsCanonicalSpec pkPtr dq pk) :=
    fun pkPtr dq pk =>
      LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
        (Rep := Ed51Rep) pkPtr dq pk hfull.protocolFull.core hplCanon
        (mainCtx_to_loaded hcanonCtx) hcrypto.mont_to_ed_ok
        (fun ptPtr dqPt pt Pt => hcrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf
          (mainCtx_to_loaded htfCtx))
  have hspqr_proto : ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A :=
    ⟨cli_decode_varint_slow_of_nonProtocol (ExtraCtx := emp) hplStart hrt hwire hnp_load hprot.core,
      fun pP aP sP dqP' dqK u aK pa' sa' =>
        cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt
          inp Q0 sp0 γ hstatic mainCtx_to_maxLogOff mainCtx_to_mCtx 1572864 384
          (by decide) (by decide) pP aP sP dqP' dqK u aK pa' sa'⟩
  have ⟨hm1, hm2, hm3⟩ :
      m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 ∧ m.freeStackNeed = 1680 :=
    ⟨rfl, rfl, rfl⟩
  exact bug05_initialize_bob_session_of_ctx_ok realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
    cliSpqrInitB2A m sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
    kPub kSec ctBs oOpk selfS rKp pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
    hfull.protocolFull.core hrt hcore (mainCtx_to_loaded hprot.session)
    (mainCtx_to_loaded hinit) (mainCtx_to_loaded hprot.allocDrop)
    (nonProtocol_to_runtime hstatic) mainCtx_to_mCtx hspqr_proto
    (fun sretAccPtr =>
      hsym_acc ▸ bug05_pqxdh_accept_atom_ok (Rep := Ed51Rep)
        realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
        sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS
        pa sa pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        hfull.protocolFull.core hrt hcrypto hsupp (mainCtx_to_loaded hacc_mut)
        hcore (mainCtx_to_loaded hprot.crypto) (mainCtx_to_loaded hder)
        (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hstatic))
        (nonProtocol_to_runtime hstatic) mainCtx_to_mCtx
        (cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstatic)
        hcanon haddr_extract haddr_expand haddr_info)
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
          sessionStateWithSenderChainStackNeed]; rw [hm1, hm2, hm3]; decide)

end BugInjection.Proofs.Computational.PrekeyReject.Bug05Pqxdh
