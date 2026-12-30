/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `P122` `<Pqxdh as Handshake>::accept` Complete ProofLib V5 Verification (`LibsignalBinary.Proofs.Protocol.Pqxdh3`)

Verifies `<Pqxdh as Handshake>::accept` (`P122`) against `GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp`
using ProofLib V5 Tier-0 `MidProg`: the shared pre-decapsulation stage (`B0..B41`), the
post-decapsulation ML-KEM/HKDF-extract/HKDF-expand stage (`B41..B45 → B58 → B59`), the complete
terminating `AbiCallOk` theorems (`pqxdh_accept_atom_ok`, `pqxdh_accept_sym_ok`), and the
diverging `SampleNttStuckPost` theorems (`pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx`,
`pqxdh_accept_atom_stuck`, `pqxdh_accept_sym_stuck`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches ExecAt regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  ptsTo_va_bound pure_sepConj_elim_left pure_sepConj_intro_left sepExists sepExists_intro
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono sepConj_mono_right sepConj_mono_left
  pers_dup emp bupd_intro bupd_trans bupd_frame_l bupd_frame_r bupd_mono ptsTo_uninit_of_full
  sepForall sepForall_intro sepForall_elim sepImp sepImp_intro sepImp_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
)
open ProofLib.V4 (
  Val CallConv CallConvId CallConvTable AllocaId BlockId SymId V4Fn V4CallSpec
  Op Term envGetList wpBlockTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomCalleeDesc Arm64DataRefDesc
  arm64V4Arch aapcs64CallConv aapcs64Sret callConvToCallSig?
  FrameChunksAbLayout
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  MidProg MidFn MidBlockCtx wpProgCall progArch midAllocaRes
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  mkV4SretSpec mkV4SretFirstSpec matchGprList
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_sret_first
  wpBlockTerm_mono_sep wpBlockTerm_frame_r
)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpy_uninit_sym_ok memsetUninitSpec
)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open CryptoGames.RFC7748 (x25519 x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey SignalProtocolError
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  cst16_off4d0Atom cst32Atom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (x25519_length x25519Ref_toList)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519_clampScalarBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolMergedRoCtx ProtocolRatchetPqxdhCtx
  kyber1024DecapsulateSym x25519DiffieHellmanSym x25519SharedSecretDropSym
  x25519StaticSecretDropSym subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolPqxdhAcceptCtx protocolRatchetPqxdhCtx_to_pqxdhAccept
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own KemKeyPairOwn ChainKeyAt
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  SignalProtocolErrorOwn SignalProtocolErrorValOwn SpeRuntimeVal SpeMatchesModel
  speTagBaseWord isSpeCopyTag isSpeStringTag messageTypeByte
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto x25519DhCallSpec x25519Drop32CallSpec
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
  kyberDecapsTermCallSpec hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn vecAppendElementsAtom vecAppendElementsSpec vec_append_elements_atom_ok
  vecAppendCapAfter vecAppendPhysAfter vecAppendSlotsAfter VecAppendBudgetOk
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSym privateKeyCalculateAgreementSpec CurveAgreementResultOwn
  ctEqAtom ctEq32Spec ct_eq_32_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractAtom hkdfExtractSpec hkdfExtractRawBytes
  hkdfExtractRawBytes_length hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym OptKeyPairAt HandshakeKeysAt RecipientParamsOwn pqxdhInfoBytes
  pqxdhDeriveKeys hkdfExpand_96_length pqxdhBobPreDecapsOk pqxdhAcceptEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  pqxdhAcceptAtom pqxdhAcceptSpec PqxdhAcceptResultOwn intro_ro_pqxdhInfo_of_ro
  leBytes128_pair_of_len32 split_bytes96 dealloc_no_refund_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp (
  pqxdhAccept_cc pqxdhAccept_ccTable pqxdhAccept_hints pqxdhAccept_l2
  pqxdhAccept_lowerSoundWith
)

export LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)

attribute [local irreducible] fpInv recoverXEven edSmul

/-! ## 1. Pure Packing, Slice, Alignment & Reaches Helpers -/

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

private theorem ptsTo_cons_eq {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {tl : List (BitVec 8)}
    (h : tl.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (b :: tl) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq tl) := by
  simpa [ptsToU8] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := tl) (by simp; omega)

private theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32) (by rw [hrk32, List.length_append, hck32, hpqr32]; decide +kernel), hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hck32, hpqr32]; decide +kernel), hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hck32, ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0)) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem pqxdhAcceptEval_post_extract (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctRest secPre : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hsecPre : match ourOpkKp with
      | none =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ∧ secPre.length = 128
      | some opk =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
          (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
          (x25519Ref opk.privateKey.bytes theirEk.bytes).toList ∧ secPre.length = 160)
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
  unfold pqxdhAcceptEval; dsimp only; rw [hcOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1F, hd2F, hd3F,
    bne_self_eq_false, List.length_cons, hct1568]
  cases ourOpkKp with
  | none => rw [hsecPre.1]; simp only [List.append_nil, List.append_assoc]
  | some opk =>
    have hd4F : ((x25519Ref opk.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false := by simpa [bne] using hd4Ok
    dsimp only; rw [hd4F]; simp only [Bool.false_eq_true, ↓reduceIte, hsecPre.1, List.append_assoc]

private theorem pqxdhAcceptEval_ne_err_of_preDecapsOk (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hpre : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (err : SignalProtocolError) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp ≠ .error err := by
  simp only [pqxdhBobPreDecapsOk, Bool.and_eq_true, bne_iff_ne] at hpre
  obtain ⟨⟨⟨⟨⟨⟨hc, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hhd⟩, hlen⟩ := hpre
  rcases ctBs with _ | ⟨b0, ctRest⟩
  · simp at hhd
  have hb0 : b0 = 8#8 := by simpa using hhd
  subst hb0
  have h1569 : (8#8 :: ctRest).length = 1569 := by simpa using hlen
  unfold pqxdhAcceptEval; dsimp only
  rw [hc, beq_false_of_ne hd1, beq_false_of_ne hd2, beq_false_of_ne hd3]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, h1569]
  cases ourOpkKp with
  | none => simp
  | some opk =>
    have hd4F : ((x25519Ref opk.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = false := by simpa [bne] using hd4
    dsimp only; rw [hd4F]; simp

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
  have hck32 : ((okm.drop 32).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by rw [List.length_take, List.length_drop, hokm96]; omega
  unfold pqxdhDeriveKeys; dsimp only; rw [show hkdf F none sec pqxdhInfoBytes 96 = okm from hokm.symm]
  conv =>
    rhs
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    rw [pure_eq_emp hsret104, emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
        pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
        keyToBytes32_bytesToKey32 hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hpqr32, ← leBytes128_pair_of_len32 hck32,
        ptsTo_append (addr := sretPtr + 4#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x20#64) (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (addr := (sretPtr + 4#64) + 0x40#64) (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Entails.rfl

private theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  bv_solve

private theorem adrp_add_mask (p : BitVec 64) :
    (p &&& 0xfffffffffffff000#64) + (p &&& 4095#64) = p := by
  bv_solve

private theorem ff32_eq_qpair :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 = List.replicate 32 0xff#8 := by
  decide +kernel

private theorem malloc28_le_pqxdhAcceptNeed :
    mallocPhysCost 28 ≤ pqxdhAcceptPhysNeed ∧ mallocSlotsCost 28 ≤ pqxdhAcceptSlotsNeed := by
  decide +kernel

private theorem forget_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem uninit_merge (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) := by
  rw [← AtomSep.ptsToUninit_add h]; exact Entails.rfl

private theorem uninit_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) ⊢ (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) := by
  rw [AtomSep.ptsToUninit_add h]; exact Entails.rfl

private theorem split_dh_err_pad15 (base : BitVec 64) (pad15 : List (BitVec 8))
    (hpad15 : pad15.length = 15) :
    ptsTo ((base + 32#64) + 8#64) .full (3#8 :: pad15) ⊢
      ptsToU64 (base + 40#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE (pad15.drop 7) 0) := by
  have h7 : (3#8 :: pad15.take 7).length = 8 := by simp [hpad15]
  have h8 : (pad15.drop 7).length = 8 := by simp [hpad15]
  have heq : 3#8 :: pad15 = (3#8 :: pad15.take 7) ++ pad15.drop 7 := by
    simp only [List.cons_append, List.take_append_drop]
  rw [show (base + 32#64) + 8#64 = base + 40#64 by bv_omega, heq,
      ptsTo_append (addr := base + 40#64) (by simp [h7, h8]), h7,
      show (base + 40#64) + 8#64 = base + 48#64 by bv_omega]
  have hl1 : leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0) = 3#8 :: pad15.take 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := 3#8 :: pad15.take 7) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  have hl2 : leBytes64 (word64OfBytesLE (pad15.drop 7) 0) = pad15.drop 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := pad15.drop 7) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  dsimp only [ptsToU64]; rw [hl1, hl2]; exact Entails.rfl

private theorem trunc32_and_ff_of_head3 (rest : List (BitVec 8)) (h : rest.length = 7) :
    (BitVec.truncate 32 (word64OfBytesLE (3#8 :: rest) 0) &&& 255#32) = 3#32 := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;> try omega
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  bv_solve

private theorem pack_pqxdh_copy_err (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (w0 w1 : BitVec 64) (pad4 mid32 tail48 : List (BitVec 8))
    (err : SignalProtocolError) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) (hmid32 : mid32.length = 32) (htail48 : tail48.length = 48)
    (hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hcopy : isSpeCopyTag tag = true)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne23 : tag ≠ 23) :
    (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsToU64 (sretPtr + 16#64) .full w1 ∗
      ptsTo (sretPtr + 24#64) .full mid32 ∗ ptsTo (sretPtr + 56#64) .full tail48) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.error err) := by
  have hpl40 : (leBytes64 w1 ++ mid32).length = 40 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, hmid32]
  have hspe : (ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsToU64 (sretPtr + 16#64) .full w1 ∗
      ptsTo (sretPtr + 24#64) .full mid32) ⊢ SignalProtocolErrorOwn block (sretPtr + 8#64) .full err := by
    dsimp only [SignalProtocolErrorOwn]
    refine Entails.trans ?_ (sepExists_intro _ (SpeRuntimeVal.copy tag (leBytes64 w1 ++ mid32)))
    refine pure_sepConj_intro_left (hmatch _ fun _ h => hne23 (by injection h)) ?_
    dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_intro_left ⟨by bv_omega, hcopy, hpl40⟩ ?_
    rw [hw0, show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 16#64) (by rw [AtomSep.Pure.leBytes64_length, hmid32]; decide +kernel),
        AtomSep.Pure.leBytes64_length, show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega]
    dsimp only [ptsToU64]; sep_perm
  dsimp only [PqxdhAcceptResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail48)
  refine pure_sepConj_intro_left ⟨hsret104, hpad4, htail48⟩ ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      (ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsToU64 (sretPtr + 16#64) .full w1 ∗
        ptsTo (sretPtr + 24#64) .full mid32) ∗
      ptsTo (sretPtr + 56#64) .full tail48) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hspe))

private theorem pack_pqxdh_not_canon_err (block : BitVec 64 → Nat → SepProp)
    (sretPtr strBuf : BitVec 64) (pad4 strBs tail15 tail48 : List (BitVec 8))
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hstrNe : strBuf ≠ 0#64) (hstrBnd : strBuf.toNat + 28 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) (hstr28 : strBs.length = 28)
    (htail15 : tail15.length = 15) (htail48 : tail48.length = 48) :
    (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
      ptsToU64 (sretPtr + 16#64) .full 28#64 ∗
      ptsToU64 (sretPtr + 24#64) .full strBuf ∗
      ptsToU64 (sretPtr + 32#64) .full 28#64 ∗
      ptsToU8 (sretPtr + 40#64) .full 3#8 ∗
      ptsTo (sretPtr + 41#64) .full tail15 ∗
      ptsTo (sretPtr + 56#64) .full tail48 ∗
      ptsTo strBuf .full strBs ∗ block strBuf 28) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.error (.invalidMessage .preKey .decryptionFailed)) := by
  dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail48)
  refine pure_sepConj_intro_left ⟨hsret104, hpad4, htail48⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (sepExists_intro _ (SpeRuntimeVal.withString 24 strBs (3#8 :: tail15))))))
  have hmatch : SpeMatchesModel (.withString 24 strBs (3#8 :: tail15))
      (.invalidMessage .preKey .decryptionFailed) :=
    ⟨strBs, tail15, htail15, rfl⟩
  have htail16 : (3#8 :: tail15).length = 16 := by simp [htail15]
  have hvec : (ptsToU64 (sretPtr + 16#64) .full 28#64 ∗
      ptsToU64 (sretPtr + 24#64) .full strBuf ∗
      ptsToU64 (sretPtr + 32#64) .full 28#64 ∗
      ptsTo strBuf .full strBs ∗ block strBuf 28) ⊢
      RustVecU8Own block ((sretPtr + 8#64) + 8#64) .full strBs := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 28)
    refine Entails.trans ?_ (sepExists_intro _ strBuf)
    rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
        show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega,
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega, hstr28]
    simp only [Nat.sub_self, show ¬(28 = 0) by decide +kernel, ↓reduceIte, AtomSep.ptsToUninit_zero]
    exact pure_sepConj_intro_left
      ⟨by bv_omega, Nat.le_refl _, by decide +kernel, hstrNe, hstrBnd⟩ (by sep_perm)
  have hcons : (ptsToU8 (sretPtr + 40#64) .full 3#8 ∗ ptsTo (sretPtr + 41#64) .full tail15) ⊢
      ptsTo ((sretPtr + 8#64) + 32#64) .full (3#8 :: tail15) := by
    rw [show (sretPtr + 8#64) + 32#64 = sretPtr + 40#64 by bv_omega,
        ptsTo_cons_eq (by simp [htail15]), show (sretPtr + 40#64) + 1#64 = sretPtr + 41#64 by bv_omega]
    exact Entails.rfl
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left hmatch (by
      dsimp only [SignalProtocolErrorValOwn]
      exact pure_sepConj_intro_left ⟨by bv_omega, by decide +kernel, htail16⟩ Entails.rfl)))))
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
        (ptsToU64 (sretPtr + 16#64) .full 28#64 ∗ ptsToU64 (sretPtr + 24#64) .full strBuf ∗
          ptsToU64 (sretPtr + 32#64) .full 28#64 ∗ ptsTo strBuf .full strBs ∗ block strBuf 28) ∗
        (ptsToU8 (sretPtr + 40#64) .full 3#8 ∗ ptsTo (sretPtr + 41#64) .full tail15)) ∗
      ptsTo (sretPtr + 56#64) .full tail48) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (sepConj_mono_right _ (AtomSep.sepConj_mono hvec hcons))))

private theorem ab0_mod16_of_frameChunks {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  obtain ⟨sp0, hsp0, hab⟩ := h
  have h0 : ab 0 = sp0 + (-4944#64) := by
    rw [congrFun hab 0]
    unfold ProofLib.Arm64.V4.frameChunksAb
    exact congrArg (sp0 + ·) (by decide +kernel)
  rw [h0]
  bv_solve

private theorem decaps_stuck_to_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {finalPost : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (kpkSec ctRest : List (BitVec 8))
    (skPtr ctPtr outPtr : BitVec 64)
    (hdecaps_stuck : ∀ (rbDec : MachineRegs) (ctRest' : List (BitVec 8)) (Frame : SepProp),
      rbDec.sp.toNat % 16 = 0 →
      kpkSec.length = 3168 → ctRest'.length = 1568 →
      ¬ Kyber1024DecapsTerminates kpkSec →
      Reaches onExit (pl.symAddr kyber1024DecapsulateSym)
        (ctx ∗ regsOwn rbDec ∗ StackBelow rbDec.sp (pqxdhAcceptSubStack m) ∗
          ptsTo rbDec.x0 .full kpkSec ∗ ptsTo rbDec.x1 .full ctRest' ∗
          ptsToUninit rbDec.x8 32 ∗ Frame)
        finalPost) :
    AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
      { stackNeed := pqxdhAcceptSubStack m
        pre := fun rb =>
          ⌜rb.x0 = skPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = outPtr ∧
            kpkSec.length = 3168 ∧ ctRest.length = 1568 ∧
            ¬ Kyber1024DecapsTerminates kpkSec⌝ ∗
          ptsTo skPtr .full kpkSec ∗ ptsTo ctPtr .full ctRest ∗
          ptsToUninit outPtr 32 ∗ (∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc')
        post := fun _ _ => ⌜False⌝ } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  rw [Reaches.iff_execAt]
  dsimp only
  set Q := ∀ₛ pc', (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜False⌝) -∗ ExecAt onExit pc'
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜rb.x0 = skPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = outPtr ∧
        kpkSec.length = 3168 ∧ ctRest.length = 1568 ∧
        ¬ Kyber1024DecapsTerminates kpkSec⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo skPtr .full kpkSec ∗ ptsTo ctPtr .full ctRest ∗
        ptsToUninit outPtr 32 ∗ Q ∗ (∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc'))) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hkLen, hctLen, hdiv⟩ => ?_
  have hst := (Reaches.iff_execAt).mp (hdecaps_stuck rb ctRest Q hsp hkLen hctLen hdiv)
  rw [hx0, hx1, hx8] at hst
  refine Entails.trans ?_ hst
  have hsh : StackBelow rb.sp cap ⊢ StackBelow rb.sp (pqxdhAcceptSubStack m) :=
    AtomSep.stackBelow_shrink hcap
  sep_rw [hsh]; sep_perm

private theorem reaches_of_abiCallOk_false_k {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {finalPost : BitVec 64 → SepProp}
    {rb0 : MachineRegs} {cap stackNeed : Nat} {P : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : stackNeed ≤ cap)
    (hOk : AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜rb.x8 = rb0.x8 ∧ rb.x0 = rb0.x0⌝ ∗ P ∗ (∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc')
        post := fun _ _ => ⌜False⌝ }) :
    Reaches onExit entry (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P) finalPost := by
  have hrun := (Reaches.iff_execAt).mp (hOk rb0 cap hsp0 hcap)
  dsimp only at hrun
  rw [Reaches.iff_execAt]
  have hEmpQ : emp ⊢ ∀ₛ pc',
      (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ ⌜False⌝) -∗ ExecAt onExit pc' := by
    apply sepForall_intro; intro pc'; apply sepImp_intro
    rw [emp_sepConj]
    refine pure_sepConj_elim_left fun _ => AtomSep.sepExists_elim fun _ => ?_
    refine Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)
  refine Entails.trans ?_ hrun
  refine Entails.trans (by rw [← sepConj_emp ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P) ∗ _)]; exact sepConj_mono_right _ hEmpQ) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl)))))
  sep_perm

/-! ## 2. ProofLib V5 External Callee Specs, `Arm64EnvCtx`, & `Arm64ProgLinked` -/

private def isCanonV4Spec (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs => match xs with
      | [x0] => ⌜x0 = pkPtr ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ PublicKeyAt pkPtr dq pk
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0.truncate 32 = (if publicKeyIsCanonicalPure pk then 1#32 else 0#32)⌝ ∗ PublicKeyAt pkPtr dq pk
      | _ => ⌜False⌝)

private def noAllocShimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private def rdlAllocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs => match xs with
      | [req, align] =>
        ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
          mallocPhysCost req.toNat ≤ pa ∧ mallocSlotsCost req.toNat ≤ sa⌝ ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [req, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗
        heap (pa - mallocPhysCost req.toNat) (sa - mallocSlotsCost req.toNat)
      | _, _ => ⌜False⌝)

private def calcAgrV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec 4 2
    (fun x8 xs => match xs with
      | [x0, x1] =>
        ⌜x8 = sretPtr ∧ x0 = skPtr ∧ x1 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗
        ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗
      CurveAgreementResultOwn m.Heap m.Block pa sa sretPtr sk pk)

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
        ⌜len.toNat = n ∧ srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 3 0
    (fun xs => match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => heap pa sa)

private def vecAppendV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8))
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = selfPtr ∧ x1 = otherPtr ∧ x2 = BitVec.ofNat 64 other.length ∧
          other.length < 2 ^ 63 ∧ otherPtr.toNat + other.length ≤ 2 ^ 64 ∧
          bs.length + other.length ≤ cap⌝ ∗
        RustVecU8CapOwn block selfPtr .full cap bs ∗ ptsTo otherPtr dq other ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      RustVecU8CapOwn block selfPtr .full (vecAppendCapAfter cap bs.length other.length) (bs ++ other) ∗
      ptsTo otherPtr dq other ∗
      heap (vecAppendPhysAfter cap bs.length other.length pa)
        (vecAppendSlotsAfter cap bs.length other.length sa))

private def decapsTermV4Spec
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 4 2
    (fun x8 xs => match xs with
      | [x0, x1] =>
        ⌜x0 = dkPtr ∧ x1 = ctPtr ∧ x8 = sretPtr ∧
          dk.length = 3168 ∧ ct.length = 1568 ∧
          dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ => ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo sretPtr .full (kyberDecaps dk ct))

private def decapsStuckV4Spec (onExit : ProcessOutcome → Prop) (finalPost : BitVec 64 → SepProp)
    (kpkSec ctRest : List (BitVec 8)) (skPtr ctPtr outPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4SretSpec 4 2
    (fun x8 xs => match xs with
      | [x0, x1] =>
        ⌜x0 = skPtr ∧ x1 = ctPtr ∧ x8 = outPtr ∧
          kpkSec.length = 3168 ∧ ctRest.length = 1568⌝ ∗
        ptsTo skPtr .full kpkSec ∗ ptsTo ctPtr .full ctRest ∗
        ptsToUninit outPtr 32 ∗ (∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc')
      | _ => ⌜False⌝)
    (fun _ _ => ⌜False⌝)

private def hkdfExtractV4Spec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 9 5 1
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
        ⌜x0 = outPtr ∧ HkdfSaltRegs x1 x2 saltPtr salt? ∧
          x3 = ikmPtr ∧ x4 = BitVec.ofNat 64 ikm.length ∧
          outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
          ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
        ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let prk := hkdfExtractRawBytes F salt? ikm
      ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
      HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ heap pa sa)

private def hkdfExpandV4Spec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8))
    (okmLen pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 10 4 1
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
        ⌜x0 = hkdfPtr ∧ x1 = infoCellPtr ∧ x2 = okmPtr ∧ x3 = BitVec.ofNat 64 okmLen ∧
          1 ≤ okmLen ∧ okmLen ≤ 8160 ∧
          hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧
          infoCellPtr.toNat + 16 ≤ 2 ^ 64 ∧
          infoPtr.toNat + info.length ≤ 2 ^ 64 ∧ info.length < 2 ^ 59 ∧
          okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
        HmacSha256At F hkdfPtr dqHkdf prk [] ∗
        ptsToU64 infoCellPtr dqCell infoPtr ∗
        ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
        ptsTo infoPtr dqInfo info ∗ ptsToUninit okmPtr okmLen ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      HmacSha256At F hkdfPtr dqHkdf prk [] ∗
      ptsToU64 infoCellPtr dqCell infoPtr ∗
      ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
      ptsTo infoPtr dqInfo info ∗ ptsTo okmPtr .full (hkdfExpand F prk info okmLen) ∗ heap pa sa)

private def pqxdhSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
  | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 3 => pl.symAddr privateKeyCalculateAgreementSym
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 6 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id
  | 7 => pl.atomAddr cst16_off4d0Atom.id
  | 8 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
  | 9 => pl.symAddr kyber1024DecapsulateSym
  | 10 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 11 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 12 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
  | 13 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
  | 14 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  | 15 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
  | 16 => pl.atomAddr pqxdhAcceptAtom.id
  | _ => 0#64

private def pqxdhStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 16 => 4944 + pqxdhAcceptSubStack m
  | _ => pqxdhAcceptSubStack m

private def pqxdhProg : MidProg :=
  MidProg.add MidProg.empty 16
    { fn := pqxdhAccept_l2, cc := 0,
      abPred := FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks }

private def pqxdhBaseExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  let e0 : Arm64EnvCtx := Arm64EnvCtx.empty (pqxdhSymAddr pl) pqxdhAccept_ccTable
  let e1 := e0.withCallFam 0 1 (fun (p : BitVec 64 × Dfrac × PublicKey) => isCanonV4Spec p.1 p.2.1 p.2.2)
  let e2 := e1.withCall 1 2 noAllocShimV4Spec
  let e3 := e2.withCallFam 2 3 (fun (p : Nat × Nat) => rdlAllocV4Spec m.Heap m.Block p.1 p.2)
  let e4 := e3.withCallFam 3 4 (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × PrivateKey × PublicKey × Nat × Nat) =>
    calcAgrV4Spec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  let e5 := e4.withCallFam 4 5 (fun (p : Dfrac × List (BitVec 8) × Nat) => memcpyV4Spec p.1 p.2.1 p.2.2)
  let e6 := e5.withCallFam 5 6 (fun (p : BitVec 64 × Nat × Nat × Nat) => deallocV4Spec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2)
  e6.withCallFam 8 5 (fun (p : BitVec 64 × BitVec 64 × Dfrac × Nat × List (BitVec 8) × List (BitVec 8) × Nat × Nat) =>
    vecAppendV4Spec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)

private def pqxdhTermExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  let e1 := (pqxdhBaseExt pl m).withCallFam 9 4
    (fun (p : { q : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) //
        Kyber1024DecapsTerminates q.2.2.2.2.2.1 }) =>
      decapsTermV4Spec kyberDecaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  let e2 := e1.withCallFam 13 9
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Option (List (BitVec 8)) × List (BitVec 8) × Nat × Nat) =>
      hkdfExtractV4Spec F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  e2.withCallFam 15 10
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) × Nat × Nat × Nat) =>
      hkdfExpandV4Spec F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)

private def pqxdhStuckExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (finalPost : BitVec 64 → SepProp) (kpkSec : List (BitVec 8))
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  (pqxdhBaseExt pl m).withCallFam 9 4
    (fun (p : (List (BitVec 8) × BitVec 64 × BitVec 64 × BitVec 64) × PLift (¬ Kyber1024DecapsTerminates kpkSec)) =>
      decapsStuckV4Spec onExit finalPost kpkSec p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)

private theorem pqxdhBaseExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hcalcAgr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa)) :
    Arm64ExtSound onExit ctx (pqxdhBaseExt pl m) (pqxdhStackOf m) .sysv := by
  dsimp only [pqxdhBaseExt, isCanonV4Spec, noAllocShimV4Spec, rdlAllocV4Spec,
    calcAgrV4Spec, memcpyV4Spec, deallocV4Spec, vecAppendV4Spec]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 5 = some _; decide +kernel) ?_
    (fun p rb => by
      dsimp only [vecAppendElementsSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hlt, hbnd, hfit⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hlt, hbnd, by unfold VecAppendBudgetOk; simp [hfit]⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => vec_append_elements_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 hpl halloc_ctx hcanonCtx hrt hm)
  swap
  · intro _; simp only [vecAppendElementsSpec, pqxdhStackOf, pqxdhAcceptSubStack, Nat.max_def]; split_ifs <;> omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 6 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => dealloc_no_refund_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
  swap
  · intro _; simp only [freeBlockNoRefundSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 5 = some _; decide +kernel) ?_
    (fun p rb => by
      dsimp only [memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hn, hlen, hdb, hsb⟩ => ?_
      rw [← hn] at hlen hdb hsb ⊢
      exact pure_sepConj_intro_left ⟨hlen, hdb, hsb⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok p.1 p.2.1 hpl.runtime.sym_memcpy))
  swap
  · intro _; simp only [memcpyUninitSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_sret ?_
    (by change pqxdhAccept_ccTable.lookup 4 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hcalcAgr p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [privateKeyCalculateAgreementSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 3 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
  swap
  · intro _; simp only [rdlAllocSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 2 = some _; decide +kernel) ?_
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  swap
  · simp only [rustNoAllocShimSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 1 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical") ctx _
      rw [hplCanon.sym_22]; exact hcanon p.1 p.2.1 p.2.2)
  swap
  · intro _; simp only [publicKeyIsCanonicalSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  exact arm64ExtSound_empty (pqxdhSymAddr pl) pqxdhAccept_ccTable (pqxdhStackOf m)

private theorem pqxdhTermExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl) (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hcalcAgr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa)) :
    Arm64ExtSound onExit ctx (pqxdhTermExt pl F kyberDecaps m) (pqxdhStackOf m) .sysv := by
  have hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)
  dsimp only [pqxdhTermExt, decapsTermV4Spec, hkdfExtractV4Spec, hkdfExpandV4Spec]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 10 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hkdf_expand_multi_info_atom_ok F (m.Heap p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
      hcrypto hpl.no_veneers
      (hextCrypto.sha256_compress_ok p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2) hmemcpy hmemset)
  swap
  · intro _; simp only [hkdfExpandMultiInfoSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 9 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hkdf_extract_atom_ok F (m.Heap p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      hcrypto hpl.no_veneers
      (hextCrypto.sha256_compress_ok p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2) hmemcpy hmemset)
  swap
  · intro _; simp only [hkdfExtractSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_sret ?_
    (by change pqxdhAccept_ccTable.lookup 4 = some _; decide +kernel) ?_
    (fun p rb => by
      dsimp only [kyberDecapsTermCallSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hdk, hct, hb1, hb2, hb3⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, hdk, hct, p.property, hb1, hb2, hb3⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hextSupp.kyber_decaps_term_ok p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  swap
  · intro _; simp only [kyberDecapsTermCallSpec, pqxdhStackOf, pqxdhAcceptSubStack]; omega
  exact pqxdhBaseExt_sound m hpl hplCanon halloc_ctx hcanonCtx hrt hm hcanon hcalcAgr

private theorem pqxdhStuckExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {finalPost : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (kpkSec : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl) (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hcalcAgr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa))
    (hdecaps_stuck : ∀ (rbDec : MachineRegs) (ctRest : List (BitVec 8)) (Frame : SepProp),
      rbDec.sp.toNat % 16 = 0 →
      kpkSec.length = 3168 → ctRest.length = 1568 →
      ¬ Kyber1024DecapsTerminates kpkSec →
      Reaches onExit (pl.symAddr kyber1024DecapsulateSym)
        (ctx ∗ regsOwn rbDec ∗ StackBelow rbDec.sp (pqxdhAcceptSubStack m) ∗
          ptsTo rbDec.x0 .full kpkSec ∗ ptsTo rbDec.x1 .full ctRest ∗
          ptsToUninit rbDec.x8 32 ∗ Frame)
        finalPost) :
    Arm64ExtSound onExit ctx (pqxdhStuckExt pl finalPost kpkSec m) (pqxdhStackOf m) .sysv := by
  have hbase := pqxdhBaseExt_sound m hpl hplCanon halloc_ctx hcanonCtx hrt hm hcanon hcalcAgr
  exact arm64ExtSound_withCallFam_sret
    (α := (List (BitVec 8) × BitVec 64 × BitVec 64 × BitVec 64) × PLift (¬ Kyber1024DecapsTerminates kpkSec))
    (sym := 9) (ccId := 4) (nArgs := 2)
    (abiSpec := fun p =>
      { stackNeed := pqxdhAcceptSubStack m
        pre := fun rb =>
          ⌜rb.x0 = p.1.2.1 ∧ rb.x1 = p.1.2.2.1 ∧ rb.x8 = p.1.2.2.2 ∧
            kpkSec.length = 3168 ∧ p.1.1.length = 1568 ∧
            ¬ Kyber1024DecapsTerminates kpkSec⌝ ∗
          ptsTo p.1.2.1 .full kpkSec ∗ ptsTo p.1.2.2.1 .full p.1.1 ∗
          ptsToUninit p.1.2.2.2 32 ∗ (∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc')
        post := fun _ _ => ⌜False⌝ }) hbase
    (by change pqxdhAccept_ccTable.lookup 4 = some _; decide +kernel)
    (fun _ => Nat.le_refl _)
    (fun p rb => by
      dsimp only [decapsStuckV4Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hdk, hct⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, hdk, hct, p.2.down⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => decaps_stuck_to_abiCallOk m kpkSec p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 hdecaps_stuck)

private theorem pqxdhProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx}
    (m : MallocngIface onExit pl)
    (hSymAddr : ext.symAddr = pqxdhSymAddr pl)
    (hCallConvs : ext.callConvs = pqxdhAccept_ccTable)
    (hpl : ProtocolPlacementCore pl)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hExt : Arm64ExtSound onExit ctx ext (pqxdhStackOf m) .sysv) :
    Arm64ProgLinked onExit ctx pqxdhProg ext (pqxdhStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded pqxdhAcceptAtom pl :=
    Entails.trans hacc (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded pqxdhAcceptAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers pqxdhAcceptAtom.id off))
  refine (arm64ProgLinked_empty hExt).add (cc := pqxdhAccept_cc) (by rw [hCallConvs]; decide +kernel) ?_
  intro envCtx hS _ hCC hEnvCalls
  rw [hSymAddr] at hS hEnvCalls ⊢
  rw [hCallConvs] at hCC hEnvCalls
  change ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr pqxdhAcceptAtom.id) ctx envCtx
    pqxdhAccept_cc (pqxdhAccept_hints.frameSize + pqxdhAcceptSubStack m) .sysv
    (FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks) pqxdhAccept_l2
  refine pqxdhAccept_lowerSoundWith onExit pl ctx envCtx (pqxdhAcceptSubStack m)
    (fun d => pqxdhStackOf m d.sym) hcode hven ?_ ?_ ?_ ?_
  · intro d hd
    dsimp only [pqxdhAccept_hints] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.le_refl _
  · intro desc calleeCc sig spec hmem hlk hsig hcall
    dsimp only [pqxdhAccept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_⟩ <;>
      · convert hEnvCalls _ _ calleeCc sig spec hlk hsig hcall using 2
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, pqxdhSymAddr,
          privateKeyCalculateAgreementSym, kyber1024DecapsulateSym,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro desc hmem
    dsimp only [pqxdhAccept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp [hS, pqxdhSymAddr, LinkPlacement.resolveTarget] <;> rfl
  · intro desc hmem
    dsimp only [pqxdhAccept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simp [hS, pqxdhSymAddr, LinkPlacement.resolveTarget]; rfl

/-! ## 3. Shared V5 Proof Context & Error-Path Stage Lemmas -/

private theorem pqxdhBaseExt_calls_isCanon (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    (pqxdhBaseExt pl m).calls 0 1 (isCanonV4Spec pkPtr dq pk) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨pkPtr, dq, pk⟩, rfl⟩))))))

private theorem pqxdhBaseExt_calls_noAllocShim (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl) :
    (pqxdhBaseExt pl m).calls 1 2 noAllocShimV4Spec :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))

private theorem pqxdhBaseExt_calls_rdlAlloc (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl) (pa sa : Nat) :
    (pqxdhBaseExt pl m).calls 2 3 (rdlAllocV4Spec m.Heap m.Block pa sa) :=
  .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨pa, sa⟩, rfl⟩))))

private theorem pqxdhBaseExt_calls_calcAgr (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) :
    (pqxdhBaseExt pl m).calls 3 4 (calcAgrV4Spec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa) :=
  .inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa⟩, rfl⟩)))

private theorem pqxdhBaseExt_calls_memcpy (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat) :
    (pqxdhBaseExt pl m).calls 4 5 (memcpyV4Spec dq srcBs n) :=
  .inr (.inr (.inl ⟨rfl, rfl, ⟨dq, srcBs, n⟩, rfl⟩))

private theorem pqxdhBaseExt_calls_dealloc (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat) :
    (pqxdhBaseExt pl m).calls 5 6 (deallocV4Spec m.Heap m.Block ptr req pa sa) :=
  .inr (.inl ⟨rfl, rfl, ⟨ptr, req, pa, sa⟩, rfl⟩)

private theorem pqxdhBaseExt_calls_vecAppend (pl : LinkPlacement)
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (vecPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (cap : Nat)
    (elems srcBs : List (BitVec 8)) (pa sa : Nat) :
    (pqxdhBaseExt pl m).calls 8 5 (vecAppendV4Spec m.Heap m.Block vecPtr srcPtr dqSrc cap elems srcBs pa sa) :=
  .inl ⟨rfl, rfl, ⟨vecPtr, srcPtr, dqSrc, cap, elems, srcBs, pa, sa⟩, rfl⟩

private theorem pqxdhTermExt_base (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    {sym cc spec} (h : (pqxdhBaseExt pl m).calls sym cc spec) :
    (pqxdhTermExt pl F kyberDecaps m).calls sym cc spec :=
  .inr (.inr (.inr h))

private theorem pqxdhStuckExt_base (pl : LinkPlacement) (finalPost : BitVec 64 → SepProp)
    (kpkSec : List (BitVec 8)) {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    {sym cc spec} (h : (pqxdhBaseExt pl m).calls sym cc spec) :
    (pqxdhStuckExt pl finalPost kpkSec m).calls sym cc spec :=
  .inr h

private theorem pqxdhTermExt_calls_decaps (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (ssPtr skPtr ctPtr : BitVec 64) (dqSk dqCt : Dfrac) (skBs ctBs : List (BitVec 8))
    (hTerm : Kyber1024DecapsTerminates skBs) :
    (pqxdhTermExt pl F kyberDecaps m).calls 9 4
      (decapsTermV4Spec kyberDecaps ssPtr skPtr ctPtr dqSk dqCt skBs ctBs) :=
  .inr (.inr (.inl ⟨rfl, rfl, ⟨⟨ssPtr, skPtr, ctPtr, dqSk, dqCt, skBs, ctBs⟩, hTerm⟩, rfl⟩))

private theorem pqxdhTermExt_calls_hkdfExtract (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat) :
    (pqxdhTermExt pl F kyberDecaps m).calls 13 9
      (hkdfExtractV4Spec F m.Heap outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm pa sa) :=
  .inr (.inl ⟨rfl, rfl, ⟨outPtr, saltPtr, ikmPtr, dqSalt, dqIkm, salt?, ikm, pa, sa⟩, rfl⟩)

private theorem pqxdhTermExt_calls_hkdfExpand (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen pa sa : Nat) :
    (pqxdhTermExt pl F kyberDecaps m).calls 15 10
      (hkdfExpandV4Spec F m.Heap hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen pa sa) :=
  .inl ⟨rfl, rfl, ⟨hkdfPtr, infoCellPtr, infoPtr, okmPtr, dqHkdf, dqCell, dqInfo, prk, info, okmLen, pa, sa⟩, rfl⟩

private theorem pqxdhStuckExt_calls_decaps (pl : LinkPlacement) (finalPost : BitVec 64 → SepProp)
    (kpkSec : List (BitVec 8)) {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (ctRest : List (BitVec 8)) (skPtr ctPtr ssPtr : BitVec 64)
    (hDiv : ¬ Kyber1024DecapsTerminates kpkSec) :
    (pqxdhStuckExt pl finalPost kpkSec m).calls 9 4
      (decapsStuckV4Spec onExit finalPost kpkSec ctRest skPtr ctPtr ssPtr) :=
  .inl ⟨rfl, rfl, ⟨⟨ctRest, skPtr, ctPtr, ssPtr⟩, ⟨hDiv⟩⟩, rfl⟩

private theorem cst16_off4d0_bytes_eq :
    leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64 := by
  decide +kernel

private theorem lanon_400_bytes_len :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.length = 28 := by
  decide +kernel

private theorem lanon_400_split_0 :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 0) ++
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 16 := by
  decide +kernel

private theorem lanon_400_split_12 :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes =
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 12 ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 12) := by
  decide +kernel

private theorem lanon_400_overlap_eq :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes =
      (leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 0)).take 12 ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 12) := by
  decide +kernel

private theorem intro_ro_400 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes) := by
  have h1 : ctx ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes :=
    Entails.trans hacc (Entails.trans (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel)))
  have h2 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ h1)
  refine Entails.trans h2 (sepConj_mono_right _ ?_)
  have h3 : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ⊢
      ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat +
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes :=
    Entails.trans (by sep_cancel : _ ⊢ _ ∗ _)
      (sepConj_mono_left _ (ptsTo_va_bound (by decide +kernel)))
  refine Entails.trans h3 (pure_sepConj_elim_left fun hbnd => pure_sepConj_intro_left ?_ Entails.rfl)
  rw [lanon_400_bytes_len] at hbnd; dsimp only [Arm64.USER_VA_LIMIT] at hbnd; omega

private theorem intro_ro_cst16_4d0 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) := by
  have h1 : ctx ⊢ ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes :=
    Entails.trans hcanonCtx (Entails.trans (by unfold ProtocolPqxdhCanonCtx; sep_cancel)
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel)))
  have h2 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ h1)
  refine Entails.trans h2 (sepConj_mono_right _ ?_)
  have h3 : ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes ⊢
      ⌜(pl.atomAddr cst16_off4d0Atom.id).toNat + cst16_off4d0Atom.bytes.length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes :=
    Entails.trans (by sep_cancel : _ ⊢ _ ∗ _)
      (sepConj_mono_left _ (ptsTo_va_bound (by decide +kernel)))
  refine Entails.trans h3 (pure_sepConj_elim_left fun hbnd => pure_sepConj_intro_left ?_ ?_)
  · have hlen : cst16_off4d0Atom.bytes.length = 16 := by decide +kernel
    rw [hlen] at hbnd; dsimp only [Arm64.USER_VA_LIMIT] at hbnd; omega
  · rw [show cst16_off4d0Atom.bytes = leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) by
      decide +kernel]
    exact Entails.rfl

/-- Shared V5 block-proof environment for `<Pqxdh as Handshake>::accept`,
instantiated once for the terminating proof and once for the diverging/stuck proof. -/
private structure PqxdhV5Env (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) where
  ext : Arm64EnvCtx
  ab : AllocaId → BitVec 64
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ctBs : List (BitVec 8)
  ourOpkKp : Option KeyPair
  selfSess : Bool
  physAvail : Nat
  slotsAvail : Nat
  physNeed : Nat
  slotsNeed : Nat
  retPost : List Val → SepProp
  extra : SepProp
  hSymAddr : ext.symAddr = pqxdhSymAddr pl
  hBase : ∀ {sym cc spec}, (pqxdhBaseExt pl m).calls sym cc spec → ext.calls sym cc spec
  hab_bnd : (ab 0).toNat + 4864 ≤ Arm64.USER_VA_LIMIT
  hab_mod16 : (ab 0).toNat % 16 = 0
  hsretAl : sretPtr.toNat % 8 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hphysNeed : pqxdhAcceptPhysNeed ≤ physNeed
  hslotsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed
  hphysAvail : physNeed ≤ physAvail
  hslotsAvail : slotsNeed ≤ slotsAvail
  hRo400Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64
  hRo4d0Bnd : (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64
  hErrPost : ∀ (err : SignalProtocolError) (pa sa : Nat),
    physAvail - physNeed ≤ pa → slotsAvail - slotsNeed ≤ sa →
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp = .error err →
    (RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
      m.Heap pa sa ∗ extra) ⊢ retPost []

private abbrev PqxdhV5Env.mc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m) :
    MidBlockCtx arm64V4Arch .erased where
  prog := pqxdhProg
  ext := e.ext
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := pqxdhAccept_l2
  ab := e.ab
  post := fun rs => |==> (midAllocaRes arm64V4Arch.logic pqxdhAccept_l2.allocas e.ab ∗ e.retPost rs)

private theorem PqxdhV5Env.ab0_bnd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (off len : Nat) (h : off + len ≤ 4864) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 := e.hab_bnd; dsimp only [Arm64.USER_VA_LIMIT] at h1; bv_omega

private abbrev PqxdhV5Env.paramsAndCt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m) : SepProp :=
  RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP e.ourIk e.ourIdSk e.ourSpkKp e.theirIk
    e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
  RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs

private abbrev PqxdhV5Env.stackLive {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf : BitVec 64) (len : BitVec 64) : SepProp :=
  ptsToUninit (e.ab 0) 8 ∗
  ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
  ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
  ptsToU64 (e.ab 0 + 24#64) .full len ∗
  ptsToUninit (e.ab 0 + 32#64) 4832

private theorem ptsTo_split_n (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo addr .full bs ⊢
      ptsTo addr .full (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) .full (bs.drop n) := by
  rw [AtomSep.ptsTo_split_at hn hbs]; exact Entails.rfl

private theorem ptsTo_as_u32 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 4) :
    ptsTo addr .full bs ⊢ ptsToU32 addr .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

private theorem ptsTo_as_u64 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo addr .full bs ⊢ ptsToU64 addr .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

private theorem ptsTo_as_u128 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo addr .full bs ⊢ ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

private theorem ptsTo_as_u8 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 1) :
    ptsTo addr .full bs ⊢ ptsToU8 addr .full (bs.head (by intro he; simp [he] at h)) := by
  cases bs with
  | nil => simp at h
  | cons b tl =>
    cases tl with
    | nil => dsimp only [ptsToU8]; exact Entails.rfl
    | cons _ _ => simp at h

private theorem ptsTo_sret_split_b56 (sretPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
    ptsTo sretPtr .full bs ⊢
      ptsToU32 sretPtr .full (word32OfBytesLE (bs.take 4) 0) ∗
      ptsTo (sretPtr + 4#64) .full ((bs.drop 4).take 4) ∗
      ptsToU64 (sretPtr + 8#64) .full (word64OfBytesLE ((bs.drop 8).take 8) 0) ∗
      ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
      ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE ((bs.drop 24).take 8) 0) ∗
      ptsTo (sretPtr + 32#64) .full ((bs.drop 32).take 24) ∗
      ptsTo (sretPtr + 56#64) .full (bs.drop 56) := by
  have h1 := ptsTo_split_n sretPtr bs 4 (by omega) (by omega)
  have h2 := ptsTo_split_n (sretPtr + 4#64) (bs.drop 4) 4 (by simp [hbs]) (by simp [hbs])
  have h3 := ptsTo_split_n (sretPtr + 8#64) (bs.drop 8) 8 (by simp [hbs]) (by simp [hbs])
  have h4 := ptsTo_split_n (sretPtr + 16#64) (bs.drop 16) 8 (by simp [hbs]) (by simp [hbs])
  have h5 := ptsTo_split_n (sretPtr + 24#64) (bs.drop 24) 8 (by simp [hbs]) (by simp [hbs])
  have h6 := ptsTo_split_n (sretPtr + 32#64) (bs.drop 32) 24 (by simp [hbs]) (by simp [hbs])
  simp only [List.drop_drop] at h2 h3 h4 h5 h6
  rw [show (sretPtr + 4#64) + 4#64 = sretPtr + 8#64 by bv_omega] at h2
  rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at h3
  rw [show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega] at h4
  rw [show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega] at h5
  rw [show (sretPtr + 32#64) + 24#64 = sretPtr + 56#64 by bv_omega] at h6
  refine Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _
      (Entails.trans h5 (sepConj_mono_right _ h6)))))))))) ?_
  exact sepConj_mono (ptsTo_as_u32 _ _ (by simp [hbs]))
    (sepConj_mono_right _ (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
      (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
        (sepConj_mono_left _ (ptsTo_as_u64 _ _ (by simp [hbs]))))))

private theorem ptsTo_sret_split_dh (sretPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
    ptsTo sretPtr .full bs ⊢
      ptsToU32 sretPtr .full (word32OfBytesLE (bs.take 4) 0) ∗
      ptsTo (sretPtr + 4#64) .full ((bs.drop 4).take 4) ∗
      ptsToU64 (sretPtr + 8#64) .full (word64OfBytesLE ((bs.drop 8).take 8) 0) ∗
      ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
      ptsTo (sretPtr + 24#64) .full ((bs.drop 24).take 32) ∗
      ptsTo (sretPtr + 56#64) .full (bs.drop 56) := by
  have h1 := ptsTo_split_n sretPtr bs 4 (by omega) (by omega)
  have h2 := ptsTo_split_n (sretPtr + 4#64) (bs.drop 4) 4 (by simp [hbs]) (by simp [hbs])
  have h3 := ptsTo_split_n (sretPtr + 8#64) (bs.drop 8) 8 (by simp [hbs]) (by simp [hbs])
  have h4 := ptsTo_split_n (sretPtr + 16#64) (bs.drop 16) 8 (by simp [hbs]) (by simp [hbs])
  have h5 := ptsTo_split_n (sretPtr + 24#64) (bs.drop 24) 32 (by simp [hbs]) (by simp [hbs])
  simp only [List.drop_drop] at h2 h3 h4 h5
  rw [show (sretPtr + 4#64) + 4#64 = sretPtr + 8#64 by bv_omega] at h2
  rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at h3
  rw [show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega] at h4
  rw [show (sretPtr + 24#64) + 32#64 = sretPtr + 56#64 by bv_omega] at h5
  refine Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _ h5)))))))) ?_
  exact sepConj_mono (ptsTo_as_u32 _ _ (by simp [hbs]))
    (sepConj_mono_right _ (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
      (sepConj_mono_left _ (ptsTo_as_u64 _ _ (by simp [hbs])))))

private theorem ptsTo_sret_split_b7 (sretPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
    ptsTo sretPtr .full bs ⊢
      ptsToU32 sretPtr .full (word32OfBytesLE (bs.take 4) 0) ∗
      ptsTo (sretPtr + 4#64) .full ((bs.drop 4).take 4) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 8).take 16) 0)) ∗
      ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE ((bs.drop 24).take 8) 0) ∗
      ptsToU64 (sretPtr + 32#64) .full (word64OfBytesLE ((bs.drop 32).take 8) 0) ∗
      ptsToU8 (sretPtr + 40#64) .full (((bs.drop 40).take 1).head (by simp [hbs])) ∗
      ptsTo (sretPtr + 41#64) .full ((bs.drop 41).take 15) ∗
      ptsTo (sretPtr + 56#64) .full (bs.drop 56) := by
  have h1 := ptsTo_split_n sretPtr bs 4 (by omega) (by omega)
  have h2 := ptsTo_split_n (sretPtr + 4#64) (bs.drop 4) 4 (by simp [hbs]) (by simp [hbs])
  have h3 := ptsTo_split_n (sretPtr + 8#64) (bs.drop 8) 16 (by simp [hbs]) (by simp [hbs])
  have h4 := ptsTo_split_n (sretPtr + 24#64) (bs.drop 24) 8 (by simp [hbs]) (by simp [hbs])
  have h5 := ptsTo_split_n (sretPtr + 32#64) (bs.drop 32) 8 (by simp [hbs]) (by simp [hbs])
  have h6 := ptsTo_split_n (sretPtr + 40#64) (bs.drop 40) 1 (by simp [hbs]) (by simp [hbs])
  have h7 := ptsTo_split_n (sretPtr + 41#64) (bs.drop 41) 15 (by simp [hbs]) (by simp [hbs])
  simp only [List.drop_drop] at h2 h3 h4 h5 h6 h7
  rw [show (sretPtr + 4#64) + 4#64 = sretPtr + 8#64 by bv_omega] at h2
  rw [show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega] at h3
  rw [show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega] at h4
  rw [show (sretPtr + 32#64) + 8#64 = sretPtr + 40#64 by bv_omega] at h5
  rw [show (sretPtr + 40#64) + 1#64 = sretPtr + 41#64 by bv_omega] at h6
  rw [show (sretPtr + 41#64) + 15#64 = sretPtr + 56#64 by bv_omega] at h7
  refine Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _
      (Entails.trans h5 (sepConj_mono_right _ (Entails.trans h6 (sepConj_mono_right _ h7)))))))))))) ?_
  exact sepConj_mono (ptsTo_as_u32 _ _ (by simp [hbs]))
    (sepConj_mono_right _ (sepConj_mono (ptsTo_as_u128 _ _ (by simp [hbs]))
      (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
        (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
          (sepConj_mono_left _ (ptsTo_as_u8 _ _ (by simp [hbs])))))))

private theorem pqxdh_symAddr_eval {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} (hSym : ext.symAddr = pqxdhSymAddr pl) (s : SymId) :
    (progArch arm64V4Arch .erased pqxdhProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext s =
      pqxdhSymAddr pl s :=
  congrFun hSym s

private theorem pqxdh_post_of_uninit_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ e.retPost []) ⊢ e.mc.post [] := by
  dsimp only [PqxdhV5Env.mc]
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
  have hall : pqxdhAccept_l2.allocas = [{ size := 4864, align := 16 }] := by decide +kernel
  rw [hall]
  dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
  exact sepConj_mono_left _ (pure_sepConj_intro_left
    (by have := e.hab_bnd; dsimp only [Arm64.USER_VA_LIMIT] at this; omega) (by sep_perm))

/-- `B59`: return after alloca reclamation (accepting `|==> ptsToUninit (ab 0) 4864`). -/
private theorem pqxdh_b59_ret_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ e.retPost []) ⊢ e.mc.wpBlk 59 [] := by
  prog_steps_block
  exact pqxdh_post_of_uninit_bupd e

/-- `B59`: return when `ab 0` is already uninitialized. -/
private theorem pqxdh_b59_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m) :
    (ptsToUninit (e.ab 0) 4864 ∗ e.retPost []) ⊢ e.mc.wpBlk 59 [] :=
  Entails.trans (sepConj_mono_left _ (bupd_intro _)) (pqxdh_b59_ret_bupd e)

/-- `B58`: deallocate `secBuf` (`192` B) and jump to `B59`. -/
private theorem pqxdh_b58_dealloc_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf : BitVec 64) (pa sa : Nat)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      m.Heap pa sa ∗ (m.Heap pa sa -∗ e.retPost [])) ⊢
    e.mc.wpBlk 58 [Val.int .w64 secBuf, Val.int .w64 192#64] := by
  have _ := hsecBnd
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_dealloc pl m secBuf 192 pa sa)) => _
  prog_steps_block
  refine Entails.trans ?_ (pqxdh_post_of_uninit_bupd e)
  refine Entails.trans (by sep_perm :
    _ ⊢ (|==> ptsToUninit (e.ab 0) 4864) ∗ ((m.Heap pa sa -∗ e.retPost []) ∗ m.Heap pa sa)) ?_
  exact sepConj_mono_right _ (sepImp_elim Entails.rfl)

/-- `B57`: load `secBuf` from `ab 0 + 16`, forget stack slots into `|==> ptsToUninit (ab 0) 4864`, and jump to `B58`. -/
private theorem pqxdh_b57_dealloc_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf len : BitVec 64) (pa sa : Nat)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64) :
    (e.stackLive secBuf len ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      m.Heap pa sa ∗ (m.Heap pa sa -∗ e.retPost [])) ⊢
    e.mc.wpBlk 57 [Val.int .w64 192#64] := by
  dsimp only [PqxdhV5Env.stackLive]
  prog_steps_block
  refine Entails.trans ?_ (pqxdh_b58_dealloc_ret e secBuf pa sa hsecNe hsecBnd)
  have h1 : (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full len ∗
      ptsToUninit (e.ab 0 + 32#64) 4832) ⊢ |==> ptsToUninit (e.ab 0) 4864 := by
    have ha := ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU64_to_uninit (e.ab 0 + 8#64) 192#64)
      (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU64_to_uninit (e.ab 0 + 16#64) secBuf)
        (AtomSep.ptsToU64_to_uninit (e.ab 0 + 24#64) len))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗ (ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full len)) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 4832)) ?_
    refine Entails.trans (sepConj_mono_left _ ha) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hm1 := uninit_merge (e.ab 0) 8 8 (by omega)
    have hm2 := uninit_merge (e.ab 0) 16 8 (by omega)
    have hm3 := uninit_merge (e.ab 0) 24 8 (by omega)
    have hm4 := uninit_merge (e.ab 0) 32 4832 (by omega)
    refine Entails.trans (by sep_perm :
      _ ⊢ (((ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 8#64) 8) ∗
            ptsToUninit (e.ab 0 + 16#64) 8) ∗
          ptsToUninit (e.ab 0 + 24#64) 8) ∗ ptsToUninit (e.ab 0 + 32#64) 4832) ?_
    exact Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ hm1) hm2)) hm3)) hm4
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full len ∗
          ptsToUninit (e.ab 0 + 32#64) 4832) ∗
        (ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ (m.Heap pa sa -∗ e.retPost []))) ?_
  exact sepConj_mono_left _ h1

/-- `B56`: write copy-tag `SignalProtocolError` into `sretPtr`, then jump to `B57`. -/
private theorem pqxdh_b56_ct_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf len w1 w0 : BitVec 64) (tag : Nat) (err : SignalProtocolError) (pa sa : Nat)
    (hpa : e.physAvail - e.physNeed ≤ pa) (hsa : e.slotsAvail - e.slotsNeed ≤ sa)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp = .error err) :
    (e.stackLive secBuf len ∗ ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    e.mc.wpBlk 56 [Val.int .w64 w1, Val.int .w64 e.sretPtr, Val.int .w64 w0] := by
  dsimp only [PqxdhV5Env.stackLive]
  have hsp := ptsTo_sret_split_b56 e.sretPtr sretBs hsretBs
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsp)) ?_
  prog_steps_block
  set pad4 := (sretBs.drop 4).take 4
  set mid24 := (sretBs.drop 32).take 24
  set tail48 := sretBs.drop 56
  have hpad4 : pad4.length = 4 := by simp [pad4, hsretBs]
  have hmid24 : mid24.length = 24 := by simp [mid24, hsretBs]
  have htail48 : tail48.length = 48 := by simp [tail48, hsretBs]
  have hmid32 : (leBytes64 1568#64 ++ mid24).length = 32 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, hmid24]
  have hpack := pack_pqxdh_copy_err m.Block e.sretPtr tag w0 w1 pad4 (leBytes64 1568#64 ++ mid24) tail48 err
    e.hsret104 hpad4 hmid32 htail48 hw0 hcopy hmatch hne23
  refine Entails.trans ?_ (pqxdh_b57_dealloc_ret e secBuf len pa sa hsecNe hsecBnd)
  have hres : (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (e.sretPtr + 8#64) .full w0 ∗ ptsToU64 (e.sretPtr + 16#64) .full w1 ∗
      ptsToU64 (e.sretPtr + 24#64) .full 1568#64 ∗ ptsTo (e.sretPtr + 32#64) .full mid24 ∗
      ptsTo (e.sretPtr + 56#64) .full tail48) ⊢
      PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error err) := by
    refine Entails.trans ?_ hpack
    rw [ptsTo_append (addr := e.sretPtr + 24#64) (by rw [AtomSep.Pure.leBytes64_length, hmid24]; decide +kernel),
        AtomSep.Pure.leBytes64_length, show (e.sretPtr + 24#64) + 8#64 = e.sretPtr + 32#64 by bv_omega]
    dsimp only [ptsToU64]; sep_perm
  have hwand : (e.paramsAndCt ∗ e.extra ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error err)) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro
    exact Entails.trans (by dsimp only [PqxdhV5Env.paramsAndCt]; sep_perm) (e.hErrPost err pa sa hpa hsa heval)
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by
    dsimp only [PqxdhV5Env.stackLive, ptsToU32, ptsToU64]
    sep_perm :
    _ ⊢ e.stackLive secBuf len ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗
      (e.paramsAndCt ∗ e.extra ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (e.sretPtr + 8#64) .full w0 ∗ ptsToU64 (e.sretPtr + 16#64) .full w1 ∗
          ptsToU64 (e.sretPtr + 24#64) .full 1568#64 ∗ ptsTo (e.sretPtr + 32#64) .full mid24 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hres)) hwand))))

/-- `B15`: DH1/DH2/DH3 failure (`low byte = 3`) -> `B19 → B24 → B57`. -/
private theorem pqxdh_b15_dh_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf len w1 w2 : BitVec 64) (pa sa : Nat)
    (hpa : e.physAvail - e.physNeed ≤ pa) (hsa : e.slotsAvail - e.slotsNeed ≤ sa)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hw2 : BitVec.truncate 32 w2 &&& 255#32 = 3#32)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error .invalidKeyAgreement) :
    (e.stackLive secBuf len ∗ ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    e.mc.wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2] := by
  dsimp only [PqxdhV5Env.stackLive]
  have hsp := ptsTo_sret_split_dh e.sretPtr sretBs hsretBs
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsp)) ?_
  prog_steps_block
  simp only [hw2, show ((1#32 : BitVec 32).slt 3#32) = true by decide +kernel, ite_true]
  prog_steps_block
  prog_steps_block
  set pad4 := (sretBs.drop 4).take 4
  set mid32 := (sretBs.drop 24).take 32
  set tail48 := sretBs.drop 56
  have hpad4 : pad4.length = 4 := by simp [pad4, hsretBs]
  have hmid32 : mid32.length = 32 := by simp [mid32, hsretBs]
  have htail48 : tail48.length = 48 := by simp [tail48, hsretBs]
  have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10 (speTagBaseWord + 10#64) 0#64
    pad4 mid32 tail48 .invalidKeyAgreement e.hsret104 hpad4 hmid32 htail48 rfl
    (by decide +kernel) (fun _ h => h) (by omega)
  refine Entails.trans ?_ (pqxdh_b57_dealloc_ret e secBuf len pa sa hsecNe hsecBnd)
  have hwand : (e.paramsAndCt ∗ e.extra ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement)) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro
    exact Entails.trans (by dsimp only [PqxdhV5Env.paramsAndCt]; sep_perm)
      (e.hErrPost .invalidKeyAgreement pa sa hpa hsa heval)
  dsimp only [ProofLib.V4.Val.encodeLE]
  have htagEq : (9223372036854775818#64 : BitVec 64) = speTagBaseWord + 10#64 := by decide +kernel
  refine Entails.trans (by
    dsimp only [PqxdhV5Env.stackLive, ptsToU32, ptsToU64]
    rw [htagEq]
    sep_perm :
    _ ⊢ e.stackLive secBuf len ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗
      (e.paramsAndCt ∗ e.extra ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 10#64) ∗
          ptsToU64 (e.sretPtr + 16#64) .full 0#64 ∗
          ptsTo (e.sretPtr + 24#64) .full mid32 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpack)) hwand))))

/-- `B32`: DH4 failure (`low byte = 3`) -> `B48 → B52 → B53 → B57`. -/
private theorem pqxdh_b32_dh4_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf len w1 w2 : BitVec 64) (pa sa : Nat)
    (hpa : e.physAvail - e.physNeed ≤ pa) (hsa : e.slotsAvail - e.slotsNeed ≤ sa)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hw2 : BitVec.truncate 32 w2 &&& 255#32 = 3#32)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error .invalidKeyAgreement) :
    (e.stackLive secBuf len ∗ ptsTo e.sretPtr .full sretBs ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    e.mc.wpBlk 32 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2] := by
  dsimp only [PqxdhV5Env.stackLive]
  have hsp := ptsTo_sret_split_dh e.sretPtr sretBs hsretBs
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsp)) ?_
  prog_steps_block
  simp only [hw2, show ((1#32 : BitVec 32).slt 3#32) = true by decide +kernel, ite_true]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  set pad4 := (sretBs.drop 4).take 4
  set mid32 := (sretBs.drop 24).take 32
  set tail48 := sretBs.drop 56
  have hpad4 : pad4.length = 4 := by simp [pad4, hsretBs]
  have hmid32 : mid32.length = 32 := by simp [mid32, hsretBs]
  have htail48 : tail48.length = 48 := by simp [tail48, hsretBs]
  have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10 (speTagBaseWord + 10#64) 0#64
    pad4 mid32 tail48 .invalidKeyAgreement e.hsret104 hpad4 hmid32 htail48 rfl
    (by decide +kernel) (fun _ h => h) (by omega)
  refine Entails.trans ?_ (pqxdh_b57_dealloc_ret e secBuf len pa sa hsecNe hsecBnd)
  have hwand : (e.paramsAndCt ∗ e.extra ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement)) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro
    exact Entails.trans (by dsimp only [PqxdhV5Env.paramsAndCt]; sep_perm)
      (e.hErrPost .invalidKeyAgreement pa sa hpa hsa heval)
  dsimp only [ProofLib.V4.Val.encodeLE]
  have htagEq : (9223372036854775818#64 : BitVec 64) = speTagBaseWord + 10#64 := by decide +kernel
  refine Entails.trans (by
    dsimp only [PqxdhV5Env.stackLive, ptsToU32, ptsToU64]
    rw [htagEq]
    sep_perm :
    _ ⊢ e.stackLive secBuf len ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗
      (e.paramsAndCt ∗ e.extra ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 10#64) ∗
          ptsToU64 (e.sretPtr + 16#64) .full 0#64 ∗
          ptsTo (e.sretPtr + 24#64) .full mid32 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpack)) hwand))))

/-- `B6 → B7 → B59`: non-canonical `theirEk` error (`InvalidMessage(.preKey, .decryptionFailed)`). -/
private theorem pqxdh_b6_not_canon {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error (.invalidMessage .preKey .decryptionFailed)) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) ⊢
    e.mc.wpBlk 6 [Val.int .w64 e.sretPtr] := by
  have hmc28 := malloc28_le_pqxdhAcceptNeed
  have hpa28 : mallocPhysCost 28 ≤ e.physAvail := by have := e.hphysNeed; have := e.hphysAvail; omega
  have hsa28 : mallocSlotsCost 28 ≤ e.slotsAvail := by have := e.hslotsNeed; have := e.hslotsAvail; omega
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_noAllocShim pl m)) => _
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_rdlAlloc pl m e.physAvail e.slotsAvail)) => strBuf
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜strBuf ≠ 0#64 ∧ strBuf.toNat % 16 = 0 ∧ strBuf.toNat + 28 ≤ Arm64.USER_VA_LIMIT ∧
          strBuf.toNat + 28 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit strBuf 28 ∗ m.Block strBuf 28 ∗
        m.Heap (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28) ∗
        ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗ e.paramsAndCt ∗ e.extra ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hstrNe, _, _, hstrBnd⟩
  prog_steps_block
  simp only [hstrNe, beq_iff_eq, ite_false]
  set pad4 := (sretBs.drop 4).take 4
  set tail15 := (sretBs.drop 41).take 15
  set tail48 := sretBs.drop 56
  have hpad4 : pad4.length = 4 := by simp [pad4, hsretBs]
  have htail15 : tail15.length = 15 := by simp [tail15, hsretBs]
  have htail48 : tail48.length = 48 := by simp [tail48, hsretBs]
  set ro400 := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id
  set bs400 := lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes
  have hro400_dup : ptsTo ro400 .discarded bs400 ⊢
      ptsTo ro400 .discarded (leBytes128 (word128OfBytesLE bs400 0)) ∗
      ptsTo (ro400 + 12#64) .discarded (leBytes128 (word128OfBytesLE bs400 12)) := by
    have hv1 : ptsTo ro400 .discarded bs400 ⊢
        ptsTo ro400 .discarded (leBytes128 (word128OfBytesLE bs400 0)) := by
      conv_lhs => rw [show bs400 = _ from lanon_400_split_0]
      rw [ptsTo_append (addr := ro400) (by rw [AtomSep.Pure.leBytes128_length, List.length_drop, lanon_400_bytes_len]; omega)]
      sep_cancel
    have hv2 : ptsTo ro400 .discarded bs400 ⊢
        ptsTo (ro400 + 12#64) .discarded (leBytes128 (word128OfBytesLE bs400 12)) := by
      conv_lhs => rw [show bs400 = _ from lanon_400_split_12]
      have hl12 : (bs400.take 12).length = 12 := by simp [bs400, lanon_400_bytes_len]
      rw [ptsTo_append (addr := ro400) (by rw [hl12, AtomSep.Pure.leBytes128_length]; omega), hl12]
      sep_cancel
    exact Entails.trans (by sep_cancel : ptsTo ro400 .discarded bs400 ⊢ _ ∗ _) (sepConj_mono hv1 hv2)
  have hstrSp1 := uninit_split strBuf 16 12 (by omega)
  have hsretSp := ptsTo_sret_split_b7 e.sretPtr sretBs hsretBs
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo ro400 .discarded bs400 ∗ ptsToUninit strBuf 28 ∗ ptsTo e.sretPtr .full sretBs ∗
      (m.Block strBuf 28 ∗ m.Heap (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28) ∗
        ptsToUninit (e.ab 0) 4864 ∗ e.paramsAndCt ∗ e.extra ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)))) ?_
  refine Entails.trans (sepConj_mono hro400_dup (sepConj_mono hstrSp1 (sepConj_mono_left _ hsretSp))) ?_
  prog_steps_block
  rw [pqxdh_symAddr_eval e.hSymAddr 6]
  simp only [pqxdhSymAddr]
  prog_steps_block
  rw [pqxdh_symAddr_eval e.hSymAddr 7]
  simp only [pqxdhSymAddr]
  prog_steps_block
  have hstrResplit : (ptsTo strBuf .full (leBytes128 (word128OfBytesLE bs400 0)) ∗
      ptsToUninit (strBuf + 16#64) 12) ⊢
      |==> (ptsTo strBuf .full ((leBytes128 (word128OfBytesLE bs400 0)).take 12) ∗
        ptsToUninit (strBuf + 12#64) 16) := by
    have hsp : leBytes128 (word128OfBytesLE bs400 0) =
        (leBytes128 (word128OfBytesLE bs400 0)).take 12 ++
        (leBytes128 (word128OfBytesLE bs400 0)).drop 12 := (List.take_append_drop 12 _).symm
    have hl12 : ((leBytes128 (word128OfBytesLE bs400 0)).take 12).length = 12 := by
      simp [AtomSep.Pure.leBytes128_length]
    have hl4 : ((leBytes128 (word128OfBytesLE bs400 0)).drop 12).length = 4 := by
      simp [AtomSep.Pure.leBytes128_length]
    have h4u := forget_ptsTo (strBuf + 12#64) ((leBytes128 (word128OfBytesLE bs400 0)).drop 12) 4 hl4
    conv_lhs => rw [hsp, ptsTo_append (addr := strBuf) (by rw [hl12, hl4]; omega), hl12]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (strBuf + 12#64) .full ((leBytes128 (word128OfBytesLE bs400 0)).drop 12) ∗
        (ptsTo strBuf .full ((leBytes128 (word128OfBytesLE bs400 0)).take 12) ∗
          ptsToUninit (strBuf + 16#64) 12)) ?_
    refine Entails.trans (sepConj_mono_left _ h4u) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hm := uninit_merge (strBuf + 12#64) 4 12 (by omega)
    rw [BitVec.add_assoc, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl] at hm
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo strBuf .full ((leBytes128 (word128OfBytesLE bs400 0)).take 12) ∗
        (ptsToUninit (strBuf + 12#64) 4 ∗ ptsToUninit (strBuf + 16#64) 12)) ?_
    exact sepConj_mono_right _ hm
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo strBuf .full (leBytes128 (word128OfBytesLE bs400 0)) ∗
          ptsToUninit (strBuf + 16#64) 12) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hstrResplit) (Entails.trans (bupd_frame_r _ _) ?_)
  refine Entails.trans (bupd_mono ?_)
    (ProofLib.Core.V5.instElimBupdWpOpsStore
      (A := progArch arm64V4Arch .erased pqxdhProg e.ext { tlsBase := 0#64 } (fun o _ => onExit o)) ..).elim_bupd
  prog_steps_block
  have hstrJoin : (ptsTo strBuf .full ((leBytes128 (word128OfBytesLE bs400 0)).take 12) ∗
      ptsTo (strBuf + 12#64) .full (leBytes128 (word128OfBytesLE bs400 12))) ⊢
      ptsTo strBuf .full bs400 := by
    have hl12 : ((leBytes128 (word128OfBytesLE bs400 0)).take 12).length = 12 := by
      simp [AtomSep.Pure.leBytes128_length]
    conv_rhs => rw [show bs400 = _ from lanon_400_overlap_eq]
    rw [ptsTo_append (addr := strBuf) (by rw [hl12, AtomSep.Pure.leBytes128_length]; omega), hl12]
    exact Entails.rfl
  have htagSplit : ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ⊢
      ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
      ptsToU64 (e.sretPtr + 16#64) .full 28#64 := by
    rw [cst16_off4d0_bytes_eq,
        ptsTo_append (addr := e.sretPtr + 8#64) (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; omega),
        AtomSep.Pure.leBytes64_length, show (e.sretPtr + 8#64) + 8#64 = e.sretPtr + 16#64 by bv_omega]
    dsimp only [ptsToU64]; exact Entails.rfl
  have hpack := pack_pqxdh_not_canon_err m.Block e.sretPtr strBuf pad4 bs400 tail15 tail48
    e.hsret104 hstrNe hstrBnd hpad4 lanon_400_bytes_len htail15 htail48
  refine Entails.trans ?_ (pqxdh_b59_ret e)
  have hpaLeft : e.physAvail - e.physNeed ≤ e.physAvail - mallocPhysCost 28 := by
    have := e.hphysNeed; have := e.hphysAvail; omega
  have hsaLeft : e.slotsAvail - e.slotsNeed ≤ e.slotsAvail - mallocSlotsCost 28 := by
    have := e.hslotsNeed; have := e.hslotsAvail; omega
  have hret := e.hErrPost (.invalidMessage .preKey .decryptionFailed)
    (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28) hpaLeft hsaLeft heval
  have hdec128 : ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes
        (List.drop 0 (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))))) =
      leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) := by
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.encodeLE]
    rw [List.drop_zero, List.take_of_length_le (by rw [AtomSep.Pure.leBytes128_length]),
        AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by rw [AtomSep.Pure.leBytes128_length]),
        List.drop_zero, List.take_of_length_le (by rw [AtomSep.Pure.leBytes128_length])]
  rw [hdec128]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  refine Entails.trans (by
    dsimp only [ptsToU8, ptsToU32, ptsToU64]
    sep_cancel :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗
      (e.paramsAndCt ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
          ptsToU64 (e.sretPtr + 24#64) .full strBuf ∗ ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
          ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗ ptsTo (e.sretPtr + 41#64) .full tail15 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48 ∗
          (ptsTo strBuf .full ((leBytes128 (word128OfBytesLE bs400 0)).take 12) ∗
            ptsTo (strBuf + 12#64) .full (leBytes128 (word128OfBytesLE bs400 12))) ∗
          m.Block strBuf 28) ∗
        m.Heap (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28) ∗ e.extra)) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ hret)
  refine Entails.trans (by
    dsimp only [PqxdhV5Env.paramsAndCt]
    sep_perm :
    _ ⊢ RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP e.ourIk e.ourIdSk e.ourSpkKp e.theirIk
          e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
      RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
      (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
        ptsToU64 (e.sretPtr + 24#64) .full strBuf ∗ ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
        ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗ ptsTo (e.sretPtr + 41#64) .full tail15 ∗
        ptsTo (e.sretPtr + 56#64) .full tail48 ∗
        (ptsTo strBuf .full ((leBytes128 (word128OfBytesLE bs400 0)).take 12) ∗
          ptsTo (strBuf + 12#64) .full (leBytes128 (word128OfBytesLE bs400 12))) ∗
        m.Block strBuf 28) ∗
      m.Heap (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28) ∗ e.extra) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  refine Entails.trans ?_ hpack
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono htagSplit
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ hstrJoin))))))))) (by sep_perm)

private theorem sepExists_elim_left {α : Sort _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q :=
  sepImp_elim (AtomSep.sepExists_elim fun x => sepImp_intro (h x))

private theorem pqxdh_b56_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 56 false = true := by
  decide +kernel

private theorem bv64_add_add (x c1 c2 : BitVec 64) : (x + c1) + c2 = x + (c1 + c2) :=
  BitVec.add_assoc x c1 c2

private theorem bv64_add1_bnd (x : BitVec 64) (n : Nat) (hn : 1 ≤ n)
    (h : x.toNat + n ≤ 2 ^ 64) : (x + 1#64).toNat + (n - 1) ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

private theorem bv64_ab0_align16 (a : BitVec 64) (off : Nat)
    (h1 : a.toNat + 4864 ≤ Arm64.USER_VA_LIMIT) (h2 : a.toNat % 16 = 0)
    (hoff16 : off % 16 = 0) (hoff : off ≤ 4864) :
    (a + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  dsimp only [Arm64.USER_VA_LIMIT] at h1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1' : off < 2 ^ 64 := by omega
  have h2' : a.toNat + off < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2']
  omega

set_option maxHeartbeats 400000 in
/-- `B41`: copy `kpkSec` (`3168` B) and `ctRest` (`1568` B) to scratch (`ab 0 + 32`, `ab 0 + 3200`)
and call `kyber1024::decapsulate`, either terminating (`Or.inl`, allocating `ssBuf` and entering
`B42`) or diverging (`Or.inr`, closing immediately by `False.elim`). -/
private theorem pqxdh_b41_decaps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (kpkSecBuf ctBuf : BitVec 64) (ctRest : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hkpkLen : e.kpkSec.length = 3168) (hctRestLen : ctRest.length = 1568)
    (hkpkBufBnd : kpkSecBuf.toNat + 3168 ≤ 2 ^ 64)
    (hctRestBufBnd : (ctBuf + 1#64).toNat + 1568 ≤ 2 ^ 64)
    (hDecaps :
      (∃ (_ : Kyber1024DecapsTerminates e.kpkSec)
         (_ : e.ext.calls 9 4 (decapsTermV4Spec kyberDecaps (e.ab 0 + 32#64) (e.ab 0 + 3200#64)
            (e.ab 0 + 4768#64) .full .full e.kpkSec ctRest)),
        ∀ (ssBuf : BitVec 64), ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
          (ptsToUninit (e.ab 0 + 32#64) 4736 ∗
            ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
            ptsToUninit (e.ab 0 + 4800#64) 64 ∗
            ptsToUninit ssBuf 32 ∗ m.Block ssBuf 32 ∗
            m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗
            ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
            e.extra ∗ Frame) ⊢
          e.mc.wpBlk 42 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 (e.ab 0 + 4864#64)])
      ∨
      (∃ (finalPost : BitVec 64 → SepProp),
        ¬ Kyber1024DecapsTerminates e.kpkSec ∧
        e.ext.calls 9 4 (decapsStuckV4Spec onExit finalPost e.kpkSec ctRest
          (e.ab 0 + 32#64) (e.ab 0 + 3200#64) (e.ab 0 + 4768#64)) ∧
        (e.extra ⊢ ∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc'))) :
    (ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
      ptsTo kpkSecBuf e.dqP e.kpkSec ∗
      ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
      ptsToUninit (e.ab 0 + 32#64) 4832 ∗
      m.Heap pa sa ∗ e.extra ∗ Frame) ⊢
    e.mc.wpBlk 41 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
      Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 ctBuf] := by
  cases hkpk : e.kpkSec with
  | nil => simp [hkpk] at hkpkLen
  | cons k0 kRest =>
    cases hctr : ctRest with
    | nil => simp [hctr] at hctRestLen
    | cons c1 cRest =>
      have hkRestLen : kRest.length = 3167 := by simp [hkpk] at hkpkLen; omega
      have hcRestLen : cRest.length = 1567 := by simp [hctr] at hctRestLen; omega
      have hkSplit : ptsTo kpkSecBuf e.dqP (k0 :: kRest) ⊢
          ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest := by
        rw [ptsTo_cons_eq (by rw [hkRestLen]; omega)]; dsimp only [ptsToU8]; exact Entails.rfl
      have hcSplit : ptsTo (ctBuf + 1#64) e.dqCt (c1 :: cRest) ⊢
          ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest := by
        rw [ptsTo_cons_eq (by rw [hcRestLen]; omega), bv64_add_add]
        dsimp only [ptsToU8]; exact Entails.rfl
      have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
          ptsToUninit (e.ab 0 + 32#64) 1 ∗ ptsToUninit (e.ab 0 + 33#64) 3167 ∗
          ptsToUninit (e.ab 0 + 3200#64) 1 ∗ ptsToUninit (e.ab 0 + 3201#64) 1567 ∗
          ptsToUninit (e.ab 0 + 4768#64) 32 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 := by
        have s1 := uninit_split (e.ab 0 + 32#64) 1 4831 (by omega)
        have s2 := uninit_split (e.ab 0 + 33#64) 3167 1664 (by omega)
        have s3 := uninit_split (e.ab 0 + 3200#64) 1 1663 (by omega)
        have s4 := uninit_split (e.ab 0 + 3201#64) 1567 96 (by omega)
        have s5 := uninit_split (e.ab 0 + 4768#64) 32 64 (by omega)
        rw [bv64_add_add] at s1 s2 s3 s4 s5
        exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _
          (Entails.trans s3 (sepConj_mono_right _ (Entails.trans s4 (sepConj_mono_right _ s5)))))))
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono hkSplit
        (sepConj_mono hcSplit (sepConj_mono_left _ hscrSp)))) ?_
      have h32Orr : (e.ab 0 + 32#64) ||| 1#64 = e.ab 0 + 33#64 := by
        rw [orr_one_of_align16 _ (bv64_ab0_align16 (e.ab 0) 32 e.hab_bnd e.hab_mod16 rfl (by omega)), bv64_add_add]; rfl
      have h3200Orr : (e.ab 0 + 3200#64) ||| 1#64 = e.ab 0 + 3201#64 := by
        rw [orr_one_of_align16 _ (bv64_ab0_align16 (e.ab 0) 3200 e.hab_bnd e.hab_mod16 rfl (by omega)), bv64_add_add]; rfl
      have h_ab33 : (e.ab 0 + 33#64).toNat + 3167 ≤ 2 ^ 64 := e.ab0_bnd 33 3167 (by omega)
      have h_kpk1 : (kpkSecBuf + 1#64).toNat + 3167 ≤ 2 ^ 64 := bv64_add1_bnd kpkSecBuf 3168 (by omega) hkpkBufBnd
      have h_ab3201 : (e.ab 0 + 3201#64).toNat + 1567 ≤ 2 ^ 64 := e.ab0_bnd 3201 1567 (by omega)
      have h_ct2 : (ctBuf + 2#64).toNat + 1567 ≤ 2 ^ 64 := by
        have h1 := bv64_add1_bnd (ctBuf + 1#64) 1568 (by omega) hctRestBufBnd
        rwa [bv64_add_add] at h1
      prog_steps_block
      rw [h32Orr]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (e.ab 0 + 33#64) 3167 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest ∗ _) ?_
      prog_ext_call! (e.hBase (pqxdhBaseExt_calls_memcpy pl m e.dqP kRest 3167)) => _r1
      prog_steps_block
      rw [h3200Orr]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (e.ab 0 + 3201#64) 1567 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest ∗ _) ?_
      prog_ext_call! (e.hBase (pqxdhBaseExt_calls_memcpy pl m e.dqCt cRest 1567)) => _r2
      prog_steps_block
      dsimp only [PqxdhV5Env.mc]
      have hkCopyJoin : (ptsTo (e.ab 0 + 32#64) .full [k0] ∗ ptsTo (e.ab 0 + 33#64) .full kRest) ⊢
          ptsTo (e.ab 0 + 32#64) .full (k0 :: kRest) := by
        rw [ptsTo_cons_eq (p := e.ab 0 + 32#64) (b := k0) (tl := kRest) (by rw [hkRestLen]; omega), bv64_add_add]
        dsimp only [ptsToU8]; exact Entails.rfl
      have hcCopyJoin : (ptsTo (e.ab 0 + 3200#64) .full [c1] ∗ ptsTo (e.ab 0 + 3201#64) .full cRest) ⊢
          ptsTo (e.ab 0 + 3200#64) .full (c1 :: cRest) := by
        rw [ptsTo_cons_eq (p := e.ab 0 + 3200#64) (b := c1) (tl := cRest) (by rw [hcRestLen]; omega), bv64_add_add]
        dsimp only [ptsToU8]; exact Entails.rfl
      have hkSrcJoin : (ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest) ⊢
          ptsTo kpkSecBuf e.dqP (k0 :: kRest) := by
        rw [ptsTo_cons_eq (by rw [hkRestLen]; omega)]; dsimp only [ptsToU8]; exact Entails.rfl
      have hcSrcJoin : (ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest) ⊢
          ptsTo (ctBuf + 1#64) e.dqCt (c1 :: cRest) := by
        rw [ptsTo_cons_eq (by rw [hcRestLen]; omega), bv64_add_add]; dsimp only [ptsToU8]; exact Entails.rfl
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      refine Entails.trans (by
        dsimp only [ptsToU8]
        sep_cancel :
        _ ⊢ (ptsTo (e.ab 0 + 32#64) .full [k0] ∗ ptsTo (e.ab 0 + 33#64) .full kRest) ∗
          (ptsTo (e.ab 0 + 3200#64) .full [c1] ∗ ptsTo (e.ab 0 + 3201#64) .full cRest) ∗
          (ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest) ∗
          (ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest) ∗
          (ptsToUninit (e.ab 0 + 4768#64) 32 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗ m.Heap pa sa ∗ e.extra ∗ Frame)) ?_
      refine Entails.trans (sepConj_mono hkCopyJoin (sepConj_mono hcCopyJoin
        (sepConj_mono hkSrcJoin (sepConj_mono_left _ hcSrcJoin)))) ?_
      rw [← hkpk, ← hctr]
      rcases hDecaps with ⟨_, hCallTerm, hB42⟩ | ⟨finalPost, _, hCallStuck, hExtraK⟩
      · have h_ab32 := e.ab0_bnd 32 3168 (by omega)
        have h_ab3200 := e.ab0_bnd 3200 1568 (by omega)
        have h_ab4768 := e.ab0_bnd 4768 32 (by omega)
        dsimp only [decapsTermV4Spec] at hCallTerm
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := pqxdhProg)
          (sretPtr := e.ab 0 + 4768#64) (xs := [e.ab 0 + 32#64, e.ab 0 + 3200#64])
          (by decide +kernel) hCallTerm rfl rfl
          (F := ptsToUninit (e.ab 0 + 4800#64) 64 ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
            m.Heap pa sa ∗ e.extra ∗ Frame) ?_ ?_
        · refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hkpkLen, hctRestLen, h_ab32, h_ab3200, h_ab4768⟩ Entails.rfl))
          sep_perm
        · have hscrForget : (ptsTo (e.ab 0 + 32#64) .full e.kpkSec ∗
              ptsTo (e.ab 0 + 3200#64) .full ctRest) ⊢ |==> ptsToUninit (e.ab 0 + 32#64) 4736 := by
            have hf1 := forget_ptsTo (e.ab 0 + 32#64) e.kpkSec 3168 hkpkLen
            have hf2 := forget_ptsTo (e.ab 0 + 3200#64) ctRest 1568 hctRestLen
            refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hf1 hf2) (bupd_mono ?_)
            have hm := uninit_merge (e.ab 0 + 32#64) 3168 1568 (by omega)
            rwa [bv64_add_add] at hm
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := pqxdhProg) (xs := [])
            (by decide +kernel) (e.hBase (pqxdhBaseExt_calls_noAllocShim pl m)) rfl rfl
            (F := ptsToUninit (e.ab 0 + 32#64) 4736 ∗
              ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
              ptsToUninit (e.ab 0 + 4800#64) 64 ∗
              ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
              ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
              m.Heap pa sa ∗ e.extra ∗ Frame) ?_ ?_
          · refine Entails.trans (by sep_perm :
              _ ⊢ (ptsTo (e.ab 0 + 32#64) .full e.kpkSec ∗ ptsTo (e.ab 0 + 3200#64) .full ctRest) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hscrForget) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            sep_perm
          · prog_steps_block
            refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := pqxdhProg) (xs := [32#64, 1#64])
              (by decide +kernel) (e.hBase (pqxdhBaseExt_calls_rdlAlloc pl m pa sa)) rfl rfl
              (F := ptsToUninit (e.ab 0 + 32#64) 4736 ∗
                ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
                ptsToUninit (e.ab 0 + 4800#64) 64 ∗
                ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
                ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
                e.extra ∗ Frame) ?_ fun ssBuf => ?_
            · refine Entails.trans ?_ (sepConj_mono_left _
                (pure_sepConj_intro_left ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hpa32, hsa32⟩ Entails.rfl))
              sep_perm
            · dsimp only
              simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜ssBuf ≠ 0#64 ∧ ssBuf.toNat % 16 = 0 ∧ ssBuf.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧
                      ssBuf.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
              apply pure_sepConj_elim_left; rintro ⟨hssNe, _, _, hssBnd⟩
              prog_steps_block
              simp only [hssNe, beq_iff_eq, ite_false]
              refine Entails.trans ?_ (hB42 ssBuf hssNe hssBnd)
              sep_perm
      · refine Entails.trans (by sep_perm : _ ⊢ e.extra ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hExtraK) ?_
        dsimp only [decapsStuckV4Spec] at hCallStuck
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := pqxdhProg)
          (sretPtr := e.ab 0 + 4768#64) (xs := [e.ab 0 + 32#64, e.ab 0 + 3200#64])
          (by decide +kernel) hCallStuck rfl rfl
          (F := ptsToUninit (e.ab 0 + 4800#64) 64 ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
            m.Heap pa sa ∗ Frame) ?_ ?_
        · refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hkpkLen, hctRestLen⟩ Entails.rfl))
          sep_perm
        · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)

/-- `B37 → B38 → B39 → B40 → B41`: validate ciphertext header, copy `kpkSec` and `ctRest`
to scratch (`ab 0 + 32` and `ab 0 + 3200`), and execute `kyber1024::decapsulate` (terminating
via `Or.inl` into `B42`, or diverging/stuck via `Or.inr` closing immediately by `False.elim`). -/
private theorem pqxdh_b37_to_b41_decaps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPre : List (BitVec 8)) (pa sa : Nat)
    (hsecPreLen : secPre.length ≤ 160)
    (hpa : e.physAvail - e.physNeed ≤ pa) (hsa : e.slotsAvail - e.slotsNeed ≤ sa)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hPreCt : ∀ err,
      (match e.ctBs with
       | [] => Except.error SignalProtocolError.noKeyTypeIdentifier
       | b0 :: _ =>
         if b0 != 8#8 then Except.error (.badKeyType b0)
         else if e.ctBs.length != 1569 then Except.error (.badKeyLength e.ctBs.length)
         else Except.ok ()) = Except.error err →
      pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp = .error err)
    (hDecaps : ∀ (ctRest : List (BitVec 8)),
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 → e.kpkSec.length = 3168 →
      (∃ (_ : Kyber1024DecapsTerminates e.kpkSec)
         (_ : e.ext.calls 9 4 (decapsTermV4Spec kyberDecaps (e.ab 0 + 32#64) (e.ab 0 + 3200#64)
            (e.ab 0 + 4768#64) .full .full e.kpkSec ctRest)),
        ∀ (ssBuf : BitVec 64), ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
            ptsToUninit (e.ab 0 + 32#64) 4736 ∗
            ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
            ptsToUninit (e.ab 0 + 4800#64) 64 ∗
            ptsToUninit ssBuf 32 ∗ m.Block ssBuf 32 ∗
            ptsTo secBuf .full secPre ∗
            ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
            m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
            m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
            e.paramsAndCt ∗ e.extra) ⊢
          e.mc.wpBlk 42 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 (e.ab 0 + 4864#64)])
      ∨
      (∃ (finalPost : BitVec 64 → SepProp),
        ¬ Kyber1024DecapsTerminates e.kpkSec ∧
        e.ext.calls 9 4 (decapsStuckV4Spec onExit finalPost e.kpkSec ctRest
          (e.ab 0 + 32#64) (e.ab 0 + 3200#64) (e.ab 0 + 4768#64)) ∧
        (e.extra ⊢ ∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc'))) :
    (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗
      ptsTo e.sretPtr .full sretBs ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
      m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    e.mc.wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hsecForget : (ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ⊢
      |==> ptsToUninit secBuf 192 := by
    have hf := forget_ptsTo secBuf secPre secPre.length rfl
    refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hm := uninit_merge secBuf secPre.length (192 - secPre.length) (by omega)
    rw [show secPre.length + (192 - secPre.length) = 192 by omega] at hm
    exact hm
  -- Unpack `RecipientParamsOwn` and `RustBoxSliceOwn` for `ctBoxPtr`
  dsimp only [PqxdhV5Env.paramsAndCt]
  unfold RecipientParamsOwn RustBoxSliceOwn
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ pad6 : List (BitVec 8),
          ⌜e.paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
          IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
        (∃ₛ ctBuf : BitVec 64,
          ⌜e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 ∧ e.ctBs.length < 2 ^ 63 ∧
            ctBuf ≠ 0#64 ∧ ctBuf.toNat + e.ctBs.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 e.ctBs.length) ∗
          (if e.ctBs.length = 0 then emp
           else ptsTo ctBuf e.dqCt e.ctBs ∗
             (if e.dqCt = .full then m.Block ctBuf e.ctBs.length else emp))) ∗
        (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
          ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.extra)) ?_
  refine sepExists_elim_left fun pad6 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpBnd, hpad6⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ ctBuf : BitVec 64,
          ⌜e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 ∧ e.ctBs.length < 2 ^ 63 ∧
            ctBuf ≠ 0#64 ∧ ctBuf.toNat + e.ctBs.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 e.ctBs.length) ∗
          (if e.ctBs.length = 0 then emp
           else ptsTo ctBuf e.dqCt e.ctBs ∗
             (if e.dqCt = .full then m.Block ctBuf e.ctBs.length else emp))) ∗
        (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
          e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
          ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.extra)) ?_
  refine sepExists_elim_left fun ctBuf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hctBoxBnd, hctLen63, hctBufNe, hctBufBnd⟩ => ?_
  -- Step B37 (`ctBs.length == 0`)
  prog_steps_block
  cases hct : e.ctBs with
  | nil =>
    simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true by decide +kernel, ite_true]
    prog_steps_block
    have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .error .noKeyTypeIdentifier := hPreCt .noKeyTypeIdentifier (by simp [hct])
    have hrepack : (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
        ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
        ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 0) ∗ emp) ⊢
        e.paramsAndCt := by
      dsimp only [PqxdhV5Env.paramsAndCt]; rw [hct]
      refine Entails.trans (by sep_perm :
        _ ⊢ (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
              KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
              IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
              PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
              KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
            (ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
              ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 0) ∗ emp)) ?_
      refine sepConj_mono ?_ ?_
      · unfold RecipientParamsOwn
        refine Entails.trans ?_ (sepExists_intro _ pad6)
        exact pure_sepConj_intro_left ⟨hpBnd, hpad6⟩ Entails.rfl
      · unfold RustBoxSliceOwn
        refine Entails.trans ?_ (sepExists_intro _ ctBuf)
        exact pure_sepConj_intro_left
          ⟨hctBoxBnd, by simp, hctBufNe, by simpa [hct] using hctBufBnd⟩ (by simp only [List.length_nil, ite_true]; exact Entails.rfl)
    have hAbsorb := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 56)
      (args := [Val.int .w64 e.ctBoxPtr, Val.int .w64 e.sretPtr, Val.int .w64 9223372036854775815#64])
      pqxdh_b56_absorbs_bupd
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo secBuf .full secPre ∗
            ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ∗
          (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
            m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.extra ∗
            (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
              KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
              IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
              PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
              KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
              ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
              ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 0) ∗ emp))) ?_
    refine Entails.trans (sepConj_mono_left _ hsecForget) (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) hAbsorb))
    refine Entails.trans ?_ (pqxdh_b56_ct_err e sretBs hsretBs secBuf (BitVec.ofNat 64 secPre.length)
      e.ctBoxPtr 9223372036854775815#64 7 .noKeyTypeIdentifier pa sa hpa hsa hsecNe hsecBnd
      (by decide +kernel) (by decide +kernel) (by omega) (fun _ h => h) heval)
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepack)))))) (by sep_perm)
  | cons b0 ctRest =>
    have hctNe0 : (BitVec.ofNat 64 (b0 :: ctRest).length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, List.length_cons] at h1
      rw [Nat.mod_eq_of_lt (by rw [hct] at hctLen63; simp at hctLen63; omega)] at h1
      omega
    have hctLenPos : (b0 :: ctRest).length ≠ 0 := by simp
    simp only [hctNe0, hctLenPos, Bool.false_eq_true, ite_false]
    -- Split `b0 :: ctRest` into `b0` at `ctBuf` and `ctRest` at `ctBuf + 1`
    have hctSplit0 : ptsTo ctBuf e.dqCt (b0 :: ctRest) ⊢
        ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest := by
      rw [ptsTo_cons_eq (by rw [hct] at hctLen63; simp at hctLen63; omega)]
      dsimp only [ptsToU8]; exact Entails.rfl
    have hctJoin0 : (ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ⊢
        ptsTo ctBuf e.dqCt (b0 :: ctRest) := by
      rw [ptsTo_cons_eq (by rw [hct] at hctLen63; simp at hctLen63; omega)]
      dsimp only [ptsToU8]; exact Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo ctBuf e.dqCt (b0 :: ctRest) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hctSplit0) ?_
    -- Step B38 (`b0 == 8#8`)
    prog_steps_block
    have hrepackCons : (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
        ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
        ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
        (ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ∗
        (if e.dqCt = .full then m.Block ctBuf (b0 :: ctRest).length else emp)) ⊢
        e.paramsAndCt := by
      dsimp only [PqxdhV5Env.paramsAndCt]; rw [hct]
      refine Entails.trans (by sep_perm :
        _ ⊢ (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
              KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
              IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
              PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
              KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
            (ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
              ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
              (ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ∗
              (if e.dqCt = .full then m.Block ctBuf (b0 :: ctRest).length else emp))) ?_
      refine sepConj_mono ?_ ?_
      · unfold RecipientParamsOwn
        refine Entails.trans ?_ (sepExists_intro _ pad6)
        exact pure_sepConj_intro_left ⟨hpBnd, hpad6⟩ Entails.rfl
      · unfold RustBoxSliceOwn
        refine Entails.trans ?_ (sepExists_intro _ ctBuf)
        refine pure_sepConj_intro_left
          ⟨hctBoxBnd, by simpa [hct] using hctLen63, hctBufNe, by simpa [hct] using hctBufBnd⟩ ?_
        simp only [hctLenPos, ite_false]
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hctJoin0))
    by_cases hb0 : b0 = 8#8
    · subst hb0
      simp only [show (BitVec.zeroExtend 64 (8#8 : BitVec 8) != 8#64) = false by decide +kernel,
        Bool.false_eq_true, ite_false]
      -- Step B39 (`ctBs.length == 1569`)
      prog_steps_block
      by_cases hlen : (8#8 :: ctRest).length = 1569
      · have hlenEq : (BitVec.ofNat 64 (8#8 :: ctRest).length != 1569#64) = false := by
          rw [hlen]; decide +kernel
        have hctRestLen : ctRest.length = 1568 := by simp at hlen; omega
        simp only [hlenEq, Bool.false_eq_true, ite_false]
        -- Unpack `KemKeyPairOwn` -> `kpkSec` `RustBoxSliceOwn` (keeping `kpkPub` folded)
        refine Entails.trans (by sep_perm :
          _ ⊢ KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold KemKeyPairOwn; exact Entails.rfl)) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hkemBnd, hkpkPubLen, hkpkSecLen⟩ => ?_
        rw [show (e.paramsPtr + 0xc0#64) + 16#64 = e.paramsPtr + 208#64 by bv_omega]
        refine Entails.trans (by sep_perm :
          _ ⊢ RustBoxSliceOwn m.Block (e.paramsPtr + 208#64) e.dqP e.kpkSec ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
        refine sepExists_elim_left fun kpkSecBuf => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hkpkBoxBnd, hkpkLen63, hkpkBufNe, hkpkBufBnd⟩ => ?_
        rw [show (e.paramsPtr + 208#64) + 8#64 = e.paramsPtr + 216#64 by bv_omega]
        simp only [hkpkSecLen, show (3168 : Nat) ≠ 0 by omega, ite_false]
        -- Step B40 (`kpkSec.length == 3168`, auto-pruned directly into B41!)
        prog_steps_block
        -- Delegate `B41` (`memcpy` × 2 + `kyber1024::decapsulate`) with an opaque `Frame`!
        have hkemRepack : (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsToU64 (e.paramsPtr + 216#64) e.dqP (BitVec.ofNat 64 3168) ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗
            (if e.dqP = .full then m.Block kpkSecBuf 3168 else emp)) ⊢
            KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec := by
          unfold KemKeyPairOwn
          refine pure_sepConj_intro_left ⟨hkemBnd, hkpkPubLen, hkpkSecLen⟩ ?_
          refine sepConj_mono_right _ ?_
          unfold RustBoxSliceOwn
          refine Entails.trans ?_ (sepExists_intro _ kpkSecBuf)
          rw [show (e.paramsPtr + 0xc0#64) + 16#64 = e.paramsPtr + 208#64 by bv_omega,
              show (e.paramsPtr + 208#64) + 8#64 = e.paramsPtr + 216#64 by bv_omega]
          refine pure_sepConj_intro_left ⟨hkpkBoxBnd, hkpkLen63, hkpkBufNe, hkpkBufBnd⟩ ?_
          simp only [hkpkSecLen, show (3168 : Nat) ≠ 0 by omega, ite_false]
          sep_perm
        dsimp only [PqxdhV5Env.stackLive]
        set b41Frame : SepProp :=
          RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
          ptsToU64 (e.paramsPtr + 216#64) e.dqP (BitVec.ofNat 64 3168) ∗
          (if e.dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
          IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (8#8 :: ctRest).length) ∗
          ptsToU8 ctBuf e.dqCt 8#8 ∗
          (if e.dqCt = .full then m.Block ctBuf (8#8 :: ctRest).length else emp) ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsTo e.sretPtr .full sretBs ∗ ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf 192
        refine Entails.trans (by dsimp only [b41Frame]; sep_perm :
          _ ⊢ ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗
            ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
            ptsToUninit (e.ab 0 + 32#64) 4832 ∗
            m.Heap pa sa ∗ e.extra ∗ b41Frame) ?_
        refine pqxdh_b41_decaps e kpkSecBuf ctBuf ctRest pa sa b41Frame hpa32 hsa32
          hkpkSecLen hctRestLen (by rw [← hkpkSecLen]; exact hkpkBufBnd)
          (by rw [hct] at hctBufBnd; simp at hctBufBnd; bv_omega) ?_
        rcases hDecaps ctRest hct hctRestLen hkpkSecLen with ⟨hTerm, hCallTerm, hB42⟩ | ⟨fp, hDiv, hCallStuck, hExtraK⟩
        · refine Or.inl ⟨hTerm, hCallTerm, fun ssBuf hssNe hssBnd => ?_⟩
          refine Entails.trans ?_ (hB42 ssBuf hssNe hssBnd)
          refine Entails.trans (by dsimp only [b41Frame]; sep_perm :
            _ ⊢ (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
                  ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
                  ptsToU64 (e.paramsPtr + 216#64) e.dqP (BitVec.ofNat 64 3168) ∗
                  ptsTo kpkSecBuf e.dqP e.kpkSec ∗
                  (if e.dqP = .full then m.Block kpkSecBuf 3168 else emp)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hkemRepack) ?_
          refine Entails.trans (by sep_perm :
            _ ⊢ (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
                  KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
                  IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
                  PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
                  KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
                  ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
                  OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
                  ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
                  ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
                  ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
                  ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (8#8 :: ctRest).length) ∗
                  (ptsToU8 ctBuf e.dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ∗
                  (if e.dqCt = .full then m.Block ctBuf (8#8 :: ctRest).length else emp)) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ hrepackCons) (by sep_perm)
        · exact Or.inr ⟨fp, hDiv, hCallStuck, hExtraK⟩
      · -- `ctBs.length ≠ 1569` -> `B50 → B56`
        have hlenNe : (BitVec.ofNat 64 (8#8 :: ctRest).length != 1569#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have h1 := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at h1
          have hlt : (8#8 :: ctRest).length < 2 ^ 63 := by simpa [hct] using hctLen63
          rw [Nat.mod_eq_of_lt (by omega)] at h1
          omega
        simp only [hlenNe, ite_true]
        prog_steps_block
        have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
            .error (.badKeyLength e.ctBs.length) := by
          refine hPreCt (.badKeyLength e.ctBs.length) ?_
          have hne : ctRest.length ≠ 1568 := by simp at hlen; omega
          simp [hct, hne]
        have hAbsorb := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
          (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
          (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
          (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 56)
          (args := [Val.int .w64 (BitVec.ofNat 64 (8#8 :: ctRest).length), Val.int .w64 e.sretPtr,
            Val.int .w64 (speTagBaseWord + 34#64)])
          pqxdh_b56_absorbs_bupd
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo secBuf .full secPre ∗
                ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ∗
              (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
                m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.extra ∗
                (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
                  KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
                  IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
                  PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
                  KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
                  ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
                  OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
                  ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
                  ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
                  ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
                  ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (8#8 :: ctRest).length) ∗
                  (ptsToU8 ctBuf e.dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ∗
                  (if e.dqCt = .full then m.Block ctBuf (8#8 :: ctRest).length else emp)))) ?_
        refine Entails.trans (sepConj_mono_left _ hsecForget) (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono ?_) hAbsorb))
        refine Entails.trans ?_ (pqxdh_b56_ct_err e sretBs hsretBs secBuf (BitVec.ofNat 64 secPre.length)
          (BitVec.ofNat 64 (8#8 :: ctRest).length) (speTagBaseWord + 34#64) 34
          (.badKeyLength e.ctBs.length) pa sa hpa hsa hsecNe hsecBnd
          rfl (by decide +kernel) (by omega) (fun _ h => h) heval)
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepackCons)))))) (by sep_perm)
    · -- `b0 ≠ 8#8` -> `B47 → B56`
      have hb0Ne : (BitVec.zeroExtend 64 b0 != 8#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq; apply hb0; bv_solve
      simp only [hb0Ne, ite_true]
      prog_steps_block
      have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
          .error (.badKeyType b0) := by
        refine hPreCt (.badKeyType b0) ?_
        simp [hct, hb0]
      have hAbsorb := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
        (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
        (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
        (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 56)
        (args := [Val.int .w64 (BitVec.zeroExtend 64 b0), Val.int .w64 e.sretPtr,
          Val.int .w64 9223372036854775839#64])
        pqxdh_b56_absorbs_bupd
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo secBuf .full secPre ∗
              ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ∗
            (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
              m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.extra ∗
              (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
                KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
                IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
                PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
                KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
                ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
                OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
                ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
                ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
                ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
                ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
                (ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ∗
                (if e.dqCt = .full then m.Block ctBuf (b0 :: ctRest).length else emp)))) ?_
      refine Entails.trans (sepConj_mono_left _ hsecForget) (Entails.trans (bupd_frame_r _ _)
        (Entails.trans (bupd_mono ?_) hAbsorb))
      refine Entails.trans ?_ (pqxdh_b56_ct_err e sretBs hsretBs secBuf (BitVec.ofNat 64 secPre.length)
        (BitVec.zeroExtend 64 b0) 9223372036854775839#64 31 (.badKeyType b0) pa sa hpa hsa hsecNe hsecBnd
        (by decide +kernel) (by decide +kernel) (by omega) (fun _ h => h) heval)
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepackCons)))))) (by sep_perm)

/-! ### Stage 3b: `B0..B37` (`is_canonical`, `Vec::with_capacity(192)`, DH1..DH4) -/

private theorem pqxdh_b1_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 1 false = true := by
  decide +kernel

private theorem pqxdh_b6_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 6 false = true := by
  decide +kernel

private theorem pqxdh_b9_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 9 false = true := by
  decide +kernel

private theorem pqxdh_b14_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 14 false = true := by
  decide +kernel

private theorem pqxdh_b15_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 5 15 false = true := by
  decide +kernel

private theorem pqxdh_b31_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 31 false = true := by
  decide +kernel

private theorem pqxdh_b32_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 5 32 false = true := by
  decide +kernel

private theorem bv64_and1_of_trunc32 (x : BitVec 64) (b : Bool)
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    ((x &&& 1#64) == 0#64) = !b := by
  cases b <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  · simp only [beq_iff_eq]; bv_solve
  · simp only [beq_eq_false_iff_ne]; bv_solve

private theorem ptsToU64_split_lo32 (p w : BitVec 64) :
    ptsToU64 p .full w ⊢
      ptsToU32 p .full (w.truncate 32) ∗ ptsTo (p + 4#64) .full ((leBytes64 w).drop 4) := by
  have htake : (leBytes64 w).take 4 = leBytes32 (w.truncate 32) := by
    simp only [leBytes64, leBytes32, List.take, List.cons.injEq, and_true]
    exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
  have hlen : (leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length w
  have heq : leBytes64 w = leBytes32 (w.truncate 32) ++ (leBytes64 w).drop 4 := by
    rw [← htake, List.take_append_drop]
  dsimp only [ptsToU64, ptsToU32]
  rw [heq, ptsTo_append (addr := p) (by rw [AtomSep.Pure.leBytes32_length, List.length_drop, hlen]; decide +kernel),
      AtomSep.Pure.leBytes32_length]
  exact Entails.rfl

private theorem forget_dh_sret24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h0 := forget_ptsTo p (leBytes64 w0) 8 (AtomSep.Pure.leBytes64_length w0)
  have h1 := forget_ptsTo (p + 8#64) (leBytes64 w1) 8 (AtomSep.Pure.leBytes64_length w1)
  have h2 := forget_ptsTo (p + 16#64) (leBytes64 w2) 8 (AtomSep.Pure.leBytes64_length w2)
  dsimp only [ptsToU64]
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair h0 (ProofLib.Arm64.V5.bupd_pair h1 h2)) (bupd_mono ?_)
  have m1 := uninit_merge (p + 8#64) 8 8 (by omega)
  rw [bv64_add_add] at m1
  have m2 := uninit_merge p 8 16 (by omega)
  exact Entails.trans (sepConj_mono_right _ m1) m2

private theorem forget_dh_sret24_lo32 (p w0 w1 w2 : BitVec 64) :
    (ptsToU32 p .full (w0.truncate 32) ∗ ptsTo (p + 4#64) .full ((leBytes64 w0).drop 4) ∗
      ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h0a := forget_ptsTo p (leBytes32 (w0.truncate 32)) 4 (AtomSep.Pure.leBytes32_length _)
  have h0b := forget_ptsTo (p + 4#64) ((leBytes64 w0).drop 4) 4 (by rw [List.length_drop, AtomSep.Pure.leBytes64_length])
  have h1 := forget_ptsTo (p + 8#64) (leBytes64 w1) 8 (AtomSep.Pure.leBytes64_length w1)
  have h2 := forget_ptsTo (p + 16#64) (leBytes64 w2) 8 (AtomSep.Pure.leBytes64_length w2)
  dsimp only [ptsToU32, ptsToU64]
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair h0a
    (ProofLib.Arm64.V5.bupd_pair h0b (ProofLib.Arm64.V5.bupd_pair h1 h2))) (bupd_mono ?_)
  have m0 := uninit_merge p 4 4 (by omega)
  have m1 := uninit_merge (p + 8#64) 8 8 (by omega)
  rw [bv64_add_add] at m1
  have m2 := uninit_merge p 8 16 (by omega)
  exact Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) ∗ (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8))
    (Entails.trans (sepConj_mono m0 m1) m2)

private theorem forget_b0_stack (a : BitVec 64) :
    (ptsToUninit a 768 ∗ ptsTo (a + 768#64) .full (leBytes64 0#64) ∗ ptsToUninit (a + 776#64) 4088) ⊢
      |==> ptsToUninit a 4864 := by
  have hf := forget_ptsTo (a + 768#64) (leBytes64 0#64) 8 (AtomSep.Pure.leBytes64_length _)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hf)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  have m1 := uninit_merge (a + 768#64) 8 4088 (by omega)
  rw [bv64_add_add] at m1
  have m2 := uninit_merge a 768 4096 (by omega)
  exact Entails.trans (sepConj_mono_right _ m1) m2

private theorem pqxdh_b0_to_b2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (hB2 : publicKeyIsCanonicalPure e.theirEk = true →
      ∀ (secBuf : BitVec 64), secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
        (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
          ptsTo e.sretPtr .full sretBs ∗
          m.Heap (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192) ∗
          e.paramsAndCt ∗ e.extra) ⊢
        e.mc.wpBlk 2 [Val.int .w64 secBuf, Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
          Val.int .w64 (e.ab 0 + 4864#64)]) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) ⊢
    e.mc.wpBlk 0 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr] := by
  -- Extract `PublicKeyAt (paramsPtr + 160)` while keeping the rest of `e.paramsAndCt` opaque!
  dsimp only [PqxdhV5Env.paramsAndCt]
  refine Entails.trans (by sep_perm :
    _ ⊢ RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP e.ourIk e.ourIdSk e.ourSpkKp
      e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold RecipientParamsOwn; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun pad6 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpBnd, hpad6⟩ => ?_
  set restP : SepProp :=
    IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
    KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
    IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
    KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
    ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
    OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
    ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
    ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
    RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs
  have hrepackP : (PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗ restP) ⊢ e.paramsAndCt := by
    dsimp only [PqxdhV5Env.paramsAndCt, restP]
    refine Entails.trans (by sep_perm :
      _ ⊢ (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
            KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
            IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
            PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
            KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
            ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
            OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
            ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
            ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs) ?_
    refine sepConj_mono_left _ ?_
    unfold RecipientParamsOwn
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    exact pure_sepConj_intro_left ⟨hpBnd, hpad6⟩ Entails.rfl
  have habSp : ptsToUninit (e.ab 0) 4864 ⊢
      ptsToUninit (e.ab 0) 768 ∗ ptsToUninit (e.ab 0 + 768#64) 8 ∗ ptsToUninit (e.ab 0 + 776#64) 4088 := by
    have s1 := uninit_split (e.ab 0) 768 4096 (by omega)
    have s2 := uninit_split (e.ab 0 + 768#64) 8 4088 (by omega)
    rw [bv64_add_add] at s2
    exact Entails.trans s1 (sepConj_mono_right _ s2)
  set roPair : SepProp :=
    ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
      (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))
  refine Entails.trans (by dsimp only [restP, roPair]; sep_perm :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
      restP ∗ ptsTo e.sretPtr .full sretBs ∗ m.Heap e.physAvail e.slotsAvail ∗ e.extra ∗ roPair) ?_
  refine Entails.trans (sepConj_mono_left _ habSp) ?_
  have hpk160Bnd : (e.paramsPtr + 160#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_isCanon pl m (e.paramsPtr + 160#64) e.dqP e.theirEk)) => isCan
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜isCan.truncate 32 = (if publicKeyIsCanonicalPure e.theirEk then 1#32 else 0#32)⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hcanRet => ?_
  prog_steps_block
  rw [bv64_and1_of_trunc32 isCan (publicKeyIsCanonicalPure e.theirEk) hcanRet]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  cases hcan : publicKeyIsCanonicalPure e.theirEk with
  | false =>
    simp only [Bool.not_false, ite_true]
    have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .error (.invalidMessage .preKey .decryptionFailed) := by
      unfold pqxdhAcceptEval; simp [hcan]
    have hAbs6 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 6)
      (args := [Val.int .w64 e.sretPtr]) pqxdh_b6_absorbs_bupd
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0) 768 ∗ ptsTo (e.ab 0 + 768#64) .full (leBytes64 0#64) ∗
            ptsToUninit (e.ab 0 + 776#64) 4088) ∗
          (PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗ restP) ∗
          (ptsTo e.sretPtr .full sretBs ∗ m.Heap e.physAvail e.slotsAvail ∗ e.extra ∗ roPair)) ?_
    refine Entails.trans (sepConj_mono (forget_b0_stack (e.ab 0)) (sepConj_mono_left _ hrepackP)) ?_
    refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs6)
    refine Entails.trans ?_ (pqxdh_b6_not_canon e sretBs hsretBs heval)
    dsimp only [roPair]; sep_perm
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hAbs1 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 1)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)])
      pqxdh_b1_absorbs_bupd
    refine Entails.trans (by sep_cancel :
      _ ⊢ (ptsToUninit (e.ab 0) 768 ∗ ptsTo (e.ab 0 + 768#64) .full (leBytes64 0#64) ∗
            ptsToUninit (e.ab 0 + 776#64) 4088) ∗
          (PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗ restP) ∗
          (ptsTo e.sretPtr .full sretBs ∗ m.Heap e.physAvail e.slotsAvail ∗ e.extra)) ?_
    refine Entails.trans (sepConj_mono (forget_b0_stack (e.ab 0)) (sepConj_mono_left _ hrepackP)) ?_
    refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs1)
    have hpa192 : mallocPhysCost 192 ≤ e.physAvail := by
      have := e.hphysNeed; have := e.hphysAvail; unfold pqxdhAcceptPhysNeed at *; omega
    have hsa192 : mallocSlotsCost 192 ≤ e.slotsAvail := by
      have := e.hslotsNeed; have := e.hslotsAvail; unfold pqxdhAcceptSlotsNeed at *; omega
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_noAllocShim pl m)) => _
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_rdlAlloc pl m e.physAvail e.slotsAvail)) => secBuf
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜secBuf ≠ 0#64 ∧ secBuf.toNat % 16 = 0 ∧ secBuf.toNat + 192 ≤ Arm64.USER_VA_LIMIT ∧
            secBuf.toNat + 192 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hsecNe, _, _, hsecBnd⟩ => ?_
    prog_steps_block
    simp only [hsecNe, beq_iff_eq, ite_false]
    refine Entails.trans ?_ (hB2 hcan secBuf hsecNe hsecBnd)
    sep_perm

/-- `B2 → B3 → B4 → B5 → B9` (or `B15` on zero DH1): write `0xff`*32 + `Vec` header, run DH1. -/
private theorem pqxdh_b2_to_b9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf : BitVec 64) (pa sa : Nat) (Frame : SepProp)
    (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (e.stackLive secBuf 32#64 ∗ ptsToUninit secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          m.Heap pa sa ∗ Frame) ⊢
        e.mc.wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList == List.replicate 32 0#8) = false →
      (e.stackLive secBuf 64#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList) ∗
        ptsToUninit (secBuf + 64#64) 128 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      e.mc.wpBlk 9 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 secBuf, Val.int .w64 64#64]) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      m.Heap pa sa ∗ Frame) ⊢
    e.mc.wpBlk 2 [Val.int .w64 secBuf, Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
      Val.int .w64 (e.ab 0 + 4864#64)] := by
  have habSp : ptsToUninit (e.ab 0) 4864 ⊢
      ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 8#64) 8 ∗ ptsToUninit (e.ab 0 + 16#64) 8 ∗
      ptsToUninit (e.ab 0 + 24#64) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0) 8 4856 (by omega)
    have s2 := uninit_split (e.ab 0 + 8#64) 8 4848 (by omega)
    have s3 := uninit_split (e.ab 0 + 16#64) 8 4840 (by omega)
    have s4 := uninit_split (e.ab 0 + 24#64) 8 4832 (by omega)
    have s5 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at s2 s3 s4 s5
    exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _
      (Entails.trans s3 (sepConj_mono_right _ (Entails.trans s4 (sepConj_mono_right _ s5)))))))
  have hsecSp : ptsToUninit secBuf 192 ⊢
      ptsToUninit secBuf 16 ∗ ptsToUninit (secBuf + 16#64) 16 ∗
      ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 128 := by
    have s1 := uninit_split secBuf 16 176 (by omega)
    have s2 := uninit_split (secBuf + 16#64) 16 160 (by omega)
    have s3 := uninit_split (secBuf + 32#64) 32 128 (by omega)
    rw [bv64_add_add] at s2 s3
    exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _ s3)))
  refine Entails.trans (sepConj_mono habSp (sepConj_mono_left _ hsecSp)) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_calcAgr pl m (e.ab 0 + 32#64) (e.paramsPtr + 96#64)
    (e.paramsPtr + 128#64) e.dqP e.dqP e.ourSpkKp.privateKey e.theirIk.publicKey pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourSpkKp.privateKey e.theirIk.publicKey ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  set dh1 := (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList
  cases hdh1 : (dh1 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15)) ?_
    prog_steps_block
    have hAbs15 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 5) (blkId := 15)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 (word64OfBytesLE (pad15.drop 7) 0),
        Val.int .w64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)])
      pqxdh_b15_absorbs_bupd
    have hsecForget : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 128) ⊢
        |==> ptsToUninit secBuf 192 := by
      have f1 := forget_ptsTo secBuf (leBytes128 0xffffffffffffffffffffffffffffffff#128) 16 (AtomSep.Pure.leBytes128_length _)
      have f2 := forget_ptsTo (secBuf + 16#64) (leBytes128 0xffffffffffffffffffffffffffffffff#128) 16 (AtomSep.Pure.leBytes128_length _)
      refine Entails.trans (sepConj_mono f1 (sepConj_mono_left _ f2)) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
      refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (bupd_mono ?_)
      have m3 := uninit_merge (secBuf + 32#64) 32 128 (by omega)
      have m2 := uninit_merge (secBuf + 16#64) 16 160 (by omega)
      have m1 := uninit_merge secBuf 16 176 (by omega)
      rw [bv64_add_add] at m3 m2
      exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ m3) m2)) m1
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    refine Entails.trans (by
      dsimp only [ptsToU64]
      sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
          (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
            ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
            ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 128) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 32#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
            m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _)
      (sepConj_mono_left _ hsecForget)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (Entails.trans (bupd_mono ?_) hAbs15)
    refine Entails.trans ?_ (hErr hdh1 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5Env.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full dh1 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
    refine sepExists_elim_left fun dh1Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh1Ne, hdh1Bnd⟩ => ?_
    have hdh1Len : dh1.length = 32 := (x25519Ref _ _).toList_length
    simp only [bv64_add_add, BitVec.reduceAdd, hdh1Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    have hsec32Bnd : (secBuf + 32#64).toNat + 32 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    prog_steps_block
    prog_steps_block
    prog_steps_block
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_memcpy pl m .full dh1 32)) => _r1
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_dealloc pl m dh1Buf 32
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) => _
    have hAbs9 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 9)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 secBuf, Val.int .w64 64#64]) pqxdh_b9_absorbs_bupd
    have hsecJoin : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 32#64) .full dh1) ⊢
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1) := by
      have hff : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
          ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
          ptsTo secBuf .full (List.replicate 32 0xff#8) := by
        rw [← ff32_eq_qpair, ptsTo_append (addr := secBuf) (by simp [AtomSep.Pure.leBytes128_length]),
            AtomSep.Pure.leBytes128_length]
        exact Entails.rfl
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
              ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ∗
            ptsTo (secBuf + 32#64) .full dh1) ?_
      refine Entails.trans (sepConj_mono_left _ hff) ?_
      rw [ptsTo_append (addr := secBuf) (by simp [hdh1Len]), List.length_replicate]
      exact Entails.rfl
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    refine Entails.trans (by
      dsimp only [ptsToU64]
      sep_cancel :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full dh1Buf ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full 32#64) ∗
          (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
            ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
            ptsTo (secBuf + 32#64) .full dh1) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 64#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsToUninit (secBuf + 64#64) 128 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
            m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _) (sepConj_mono_left _ hsecJoin)) ?_
    refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs9)
    refine Entails.trans ?_ (hOk hdh1)
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5Env.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)

/-- `B9 → B10 → B11 → B12 → B14` (or `B15` on zero DH2). -/
private theorem pqxdh_b9_to_b14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf : BitVec 64) (sec64 : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hsec64Len : sec64.length = 64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : ((x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (e.stackLive secBuf 64#64 ∗ ptsToUninit secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap pa sa ∗ Frame) ⊢
        e.mc.wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : ((x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false →
      (e.stackLive secBuf 96#64 ∗
        ptsTo secBuf .full (sec64 ++ (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList) ∗
        ptsToUninit (secBuf + 96#64) 96 ∗
        PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      e.mc.wpBlk 14 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 secBuf, Val.int .w64 96#64]) :
    (e.stackLive secBuf 64#64 ∗ ptsTo secBuf .full sec64 ∗ ptsToUninit (secBuf + 64#64) 128 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      m.Heap pa sa ∗ Frame) ⊢
    e.mc.wpBlk 9 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
      Val.int .w64 secBuf, Val.int .w64 64#64] := by
  dsimp only [PqxdhV5Env.stackLive]
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
    rwa [bv64_add_add] at s1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hscrSp) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_calcAgr pl m (e.ab 0 + 32#64) (e.paramsPtr + 32#64)
    (e.paramsPtr + 160#64) e.dqP e.dqP e.ourIdSk e.theirEk pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourIdSk e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  set dh2 := (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList
  cases hdh2 : (dh2 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15)) ?_
    prog_steps_block
    have hAbs15 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 5) (blkId := 15)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 (word64OfBytesLE (pad15.drop 7) 0),
        Val.int .w64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)])
      pqxdh_b15_absorbs_bupd
    have hsecForget : (ptsTo secBuf .full sec64 ∗ ptsToUninit (secBuf + 64#64) 128) ⊢ |==> ptsToUninit secBuf 192 := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo secBuf sec64 64 hsec64Len)) ?_
      exact Entails.trans (bupd_frame_r _ _) (bupd_mono (uninit_merge secBuf 64 128 (by omega)))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
          (ptsTo secBuf .full sec64 ∗ ptsToUninit (secBuf + 64#64) 128) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 64#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗
            PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _)
      (sepConj_mono_left _ hsecForget)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (Entails.trans (bupd_mono ?_) hAbs15)
    refine Entails.trans ?_ (hErr hdh2 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5Env.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full dh2 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
    refine sepExists_elim_left fun dh2Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh2Ne, hdh2Bnd⟩ => ?_
    have hdh2Len : dh2.length = 32 := (x25519Ref _ _).toList_length
    simp only [bv64_add_add, BitVec.reduceAdd, hdh2Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    have hsecSp : ptsToUninit (secBuf + 64#64) 128 ⊢
        ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 96 := by
      have s1 := uninit_split (secBuf + 64#64) 32 96 (by omega)
      rwa [bv64_add_add] at s1
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (secBuf + 64#64) 128 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hsecSp) ?_
    have hsec64Bnd : (secBuf + 64#64).toNat + 32 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    prog_steps_block
    prog_steps_block
    prog_steps_block
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_memcpy pl m .full dh2 32)) => _r1
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_dealloc pl m dh2Buf 32
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) => _
    have hAbs14 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 14)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 secBuf, Val.int .w64 96#64]) pqxdh_b14_absorbs_bupd
    have hsecJoin : (ptsTo secBuf .full sec64 ∗ ptsTo (secBuf + 64#64) .full dh2) ⊢
        ptsTo secBuf .full (sec64 ++ dh2) := by
      rw [ptsTo_append (addr := secBuf) (by rw [hsec64Len, hdh2Len]; omega), hsec64Len]
      exact Entails.rfl
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    refine Entails.trans (by
      dsimp only [ptsToU64]
      sep_cancel :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full dh2Buf ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full 32#64) ∗
          (ptsTo secBuf .full sec64 ∗ ptsTo (secBuf + 64#64) .full dh2) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 96#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsToUninit (secBuf + 96#64) 96 ∗
            PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _) (sepConj_mono_left _ hsecJoin)) ?_
    refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs14)
    refine Entails.trans ?_ (hOk hdh2)
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5Env.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)

/-- `B14 → B26 → B27 → B28` (`→ B29 → B37` if `ourOpkKp = none`, `→ B31` if `some opkKp`, or `B15` on zero DH3). -/
private theorem pqxdh_b14_to_b28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf : BitVec 64) (sec96 : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hsec96Len : sec96.length = 96) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (e.stackLive secBuf 96#64 ∗ ptsToUninit secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
          m.Heap pa sa ∗ Frame) ⊢
        e.mc.wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hNone : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false →
      e.ourOpkKp = none →
      (e.stackLive secBuf 128#64 ∗
        ptsTo secBuf .full (sec96 ++ (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList) ∗
        ptsToUninit (secBuf + 128#64) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      e.mc.wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)])
    (hSome : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false →
      ∀ opkKp, e.ourOpkKp = some opkKp →
      (e.stackLive secBuf 128#64 ∗
        ptsTo secBuf .full (sec96 ++ (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList) ∗
        ptsToUninit (secBuf + 128#64) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      e.mc.wpBlk 31 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (e.stackLive secBuf 96#64 ∗ ptsTo secBuf .full sec96 ∗ ptsToUninit (secBuf + 96#64) 96 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
      m.Heap pa sa ∗ Frame) ⊢
    e.mc.wpBlk 14 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
      Val.int .w64 secBuf, Val.int .w64 96#64] := by
  dsimp only [PqxdhV5Env.stackLive]
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
    rwa [bv64_add_add] at s1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hscrSp) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_calcAgr pl m (e.ab 0 + 32#64) (e.paramsPtr + 96#64)
    (e.paramsPtr + 160#64) e.dqP e.dqP e.ourSpkKp.privateKey e.theirEk pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourSpkKp.privateKey e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  set dh3 := (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList
  cases hdh3 : (dh3 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15)) ?_
    prog_steps_block
    have hAbs15 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 5) (blkId := 15)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 (word64OfBytesLE (pad15.drop 7) 0),
        Val.int .w64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)])
      pqxdh_b15_absorbs_bupd
    have hsecForget : (ptsTo secBuf .full sec96 ∗ ptsToUninit (secBuf + 96#64) 96) ⊢ |==> ptsToUninit secBuf 192 := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo secBuf sec96 96 hsec96Len)) ?_
      exact Entails.trans (bupd_frame_r _ _) (bupd_mono (uninit_merge secBuf 96 96 (by omega)))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
          (ptsTo secBuf .full sec96 ∗ ptsToUninit (secBuf + 96#64) 96) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 96#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
            m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _)
      (sepConj_mono_left _ hsecForget)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (Entails.trans (bupd_mono ?_) hAbs15)
    refine Entails.trans ?_ (hErr hdh3 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5Env.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full dh3 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
    refine sepExists_elim_left fun dh3Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh3Ne, hdh3Bnd⟩ => ?_
    have hdh3Len : dh3.length = 32 := (x25519Ref _ _).toList_length
    simp only [bv64_add_add, BitVec.reduceAdd, hdh3Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    have hsecSp : ptsToUninit (secBuf + 96#64) 96 ⊢
        ptsToUninit (secBuf + 96#64) 32 ∗ ptsToUninit (secBuf + 128#64) 64 := by
      have s1 := uninit_split (secBuf + 96#64) 32 64 (by omega)
      rwa [bv64_add_add] at s1
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (secBuf + 96#64) 96 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hsecSp) ?_
    have hsec96Bnd : (secBuf + 96#64).toNat + 32 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    prog_steps_block
    prog_steps_block
    prog_steps_block
    prog_steps_block
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_memcpy pl m .full dh3 32)) => _r1
    prog_steps_block
    have hdh3Forget : (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
        ptsToU64 (e.ab 0 + 40#64) .full dh3Buf ∗ ptsToU64 (e.ab 0 + 48#64) .full 32#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808) ⊢ |==> ptsToUninit (e.ab 0 + 32#64) 4832 := by
      have hf := forget_dh_sret24 (e.ab 0 + 32#64) 0#64 dh3Buf 32#64
      simp only [bv64_add_add, BitVec.reduceAdd] at hf
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (e.ab 0 + 40#64) .full dh3Buf ∗
          ptsToU64 (e.ab 0 + 48#64) .full 32#64) ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ?_
      refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
      rwa [bv64_add_add] at hm
    have hdh3Val : (ptsTo dh3Buf .full dh3) ⊢ |==> ptsToUninit dh3Buf 32 :=
      forget_ptsTo dh3Buf dh3 32 hdh3Len
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := pqxdhProg)
      (xs := [dh3Buf, 32#64, 1#64]) (by decide +kernel)
      (e.hBase (pqxdhBaseExt_calls_dealloc pl m dh3Buf 32
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) rfl rfl
      (F := ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 32#64) 4832 ∗
        ptsTo secBuf .full sec96 ∗ ptsTo (secBuf + 96#64) .full dh3 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ Frame) ?_ ?_
    · dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      refine Entails.trans (by
        dsimp only [ptsToU64]
        sep_cancel :
        _ ⊢ ptsTo dh3Buf .full dh3 ∗
          (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (e.ab 0 + 40#64) .full dh3Buf ∗
            ptsToU64 (e.ab 0 + 48#64) .full 32#64 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗
          (m.Block dh3Buf 32 ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
            ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
            ptsTo secBuf .full sec96 ∗ ptsTo (secBuf + 96#64) .full dh3 ∗
            ptsToUninit (secBuf + 128#64) 64 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ Frame)) ?_
      refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hdh3Val
        (ProofLib.Arm64.V5.bupd_pair hdh3Forget (AtomSep.bupd_intro _))) (bupd_mono ?_)
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdh3Ne⟩ Entails.rfl))
      sep_perm
    · have hsecJoin : (ptsTo secBuf .full sec96 ∗ ptsTo (secBuf + 96#64) .full dh3) ⊢
          ptsTo secBuf .full (sec96 ++ dh3) := by
        rw [ptsTo_append (addr := secBuf) (by rw [hsec96Len, hdh3Len]; omega), hsec96Len]
        exact Entails.rfl
      cases hopk : e.ourOpkKp with
      | none =>
        refine Entails.trans (by sep_perm : _ ⊢ OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold OptKeyPairAt; exact Entails.rfl)) ?_
        refine sepExists_elim_left fun tail64 => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hopkBnd, htail64⟩ => ?_
        prog_steps_block
        prog_steps_block
        have hrepackOpt : (ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
            ptsTo ((e.paramsPtr + 232#64) + 1#64) e.dqP tail64) ⊢
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none := by
          unfold OptKeyPairAt
          refine Entails.trans ?_ (sepExists_intro _ tail64)
          exact pure_sepConj_intro_left ⟨hopkBnd, htail64⟩ Entails.rfl
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo secBuf .full sec96 ∗ ptsTo (secBuf + 96#64) .full dh3) ∗
            (ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
              ptsTo ((e.paramsPtr + 232#64) + 1#64) e.dqP tail64) ∗ _) ?_
        refine Entails.trans (sepConj_mono hsecJoin (sepConj_mono_left _ hrepackOpt)) ?_
        refine Entails.trans ?_ (hNone hdh3 hopk)
        dsimp only [PqxdhV5Env.stackLive]; sep_perm
      | some opkKp =>
        refine Entails.trans (by sep_perm : _ ⊢ OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold OptKeyPairAt; exact Entails.rfl)) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hopkBnd => ?_
        prog_steps_block
        have hrepackOpt : (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
            KeyPairAt ((e.paramsPtr + 232#64) + 1#64) e.dqP opkKp) ⊢
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) := by
          unfold OptKeyPairAt; exact pure_sepConj_intro_left hopkBnd Entails.rfl
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo secBuf .full sec96 ∗ ptsTo (secBuf + 96#64) .full dh3) ∗
            (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
              KeyPairAt ((e.paramsPtr + 232#64) + 1#64) e.dqP opkKp) ∗ _) ?_
        refine Entails.trans (sepConj_mono hsecJoin (sepConj_mono_left _ hrepackOpt)) ?_
        refine Entails.trans ?_ (hSome hdh3 opkKp hopk)
        dsimp only [PqxdhV5Env.stackLive]; sep_perm

/-- `B31 → B35 → B36 → B37` (or `B32` on zero DH4). -/
private theorem pqxdh_b31_to_b37 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (opkKp : KeyPair) (secBuf : BitVec 64) (sec128 : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hsec128Len : sec128.length = 128) (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : ((x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (e.stackLive secBuf 128#64 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap pa sa ∗ Frame) ⊢
        e.mc.wpBlk 32 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : ((x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false →
      ∀ (secBuf' : BitVec 64), secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
        (e.stackLive secBuf' 160#64 ∗
          ptsTo secBuf' .full (sec128 ++ (x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList) ∗
          ptsToUninit (secBuf' + 160#64) 32 ∗ m.Block secBuf' 192 ∗
          PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
        e.mc.wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (e.stackLive secBuf 128#64 ∗ ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
      m.Block secBuf 192 ∗
      PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      m.Heap pa sa ∗ Frame) ⊢
    e.mc.wpBlk 31 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  dsimp only [PqxdhV5Env.stackLive]
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
    rwa [bv64_add_add] at s1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hscrSp) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  prog_steps_block
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_calcAgr pl m (e.ab 0 + 32#64) (e.paramsPtr + 265#64)
    (e.paramsPtr + 160#64) e.dqP e.dqP opkKp.privateKey e.theirEk pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) opkKp.privateKey e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  set dh4 := (x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList
  cases hdh4 : (dh4 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono (ptsToU64_split_lo32 (e.ab 0 + 32#64) 1#64)
      (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15))) ?_
    prog_steps_block
    have hAbs32 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
      (onExit := fun o _ => onExit o) (fuel := 5) (blkId := 32)
      (args := [Val.int .w64 e.sretPtr, Val.int .w64 (word64OfBytesLE (pad15.drop 7) 0),
        Val.int .w64 (word64OfBytesLE (3#8 :: pad15.take 7) 0)])
      pqxdh_b32_absorbs_bupd
    have hsecForget : (ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64) ⊢ |==> ptsToUninit secBuf 192 := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo secBuf sec128 128 hsec128Len)) ?_
      exact Entails.trans (bupd_frame_r _ _) (bupd_mono (uninit_merge secBuf 128 64 (by omega)))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU32 (e.ab 0 + 32#64) .full ((1#64 : BitVec 64).truncate 32) ∗
            ptsTo ((e.ab 0 + 32#64) + 4#64) .full ((leBytes64 1#64).drop 4) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
          (ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗ m.Block secBuf 192 ∗
            PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24_lo32 (e.ab 0 + 32#64) 1#64 _ _)
      (sepConj_mono_left _ hsecForget)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (Entails.trans (bupd_mono ?_) hAbs32)
    refine Entails.trans ?_ (hErr hdh4 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5Env.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full dh4 ∗ ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗ _) ?_
    refine Entails.trans (sepConj_mono (by unfold RustBoxSliceOwn; exact Entails.rfl)
      (sepConj_mono_left _ (ptsToU64_split_lo32 (e.ab 0 + 32#64) 0#64))) ?_
    refine sepExists_elim_left fun dh4Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh4Ne, hdh4Bnd⟩ => ?_
    have hdh4Len : dh4.length = 32 := (x25519Ref _ _).toList_length
    clear_value dh4
    simp only [bv64_add_add, BitVec.reduceAdd, hdh4Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    -- Pack `ab 0 + 8..32` + `secBuf` into `RustVecU8CapOwn m.Block (ab 0 + 8) .full 192 sec128` for `vecAppend`!
    have hpackVec : (ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗ ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗ ptsTo secBuf .full sec128 ∗
        ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192) ⊢
        RustVecU8CapOwn m.Block (e.ab 0 + 8#64) .full 192 sec128 := by
      unfold RustVecU8CapOwn
      refine Entails.trans ?_ (sepExists_intro _ secBuf)
      have h_ab8_24 : (e.ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 8 24 (by omega)
      refine pure_sepConj_intro_left ⟨h_ab8_24, by omega, by omega, hsecNe, hsecBnd⟩ ?_
      simp only [bv64_add_add, BitVec.reduceAdd, hsec128Len, show (192 : Nat) ≠ 0 by omega, ite_false, ite_true]
      sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗ ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗ ptsTo secBuf .full sec128 ∗
            ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpackVec) ?_
    have hvecFit : sec128.length + dh4.length ≤ 192 := by omega
    prog_steps_block
    rw [show ((BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64) == 0#64) = true by decide +kernel]
    simp only [ite_true]
    prog_steps_block
    have hdh4Bv : (32#64 : BitVec 64) = BitVec.ofNat 64 dh4.length := by rw [hdh4Len]
    have hdh4Lt : dh4.length < 2 ^ 63 := by rw [hdh4Len]; omega
    rw [hdh4Bv]
    prog_ext_call! (e.hBase (pqxdhBaseExt_calls_vecAppend pl m (e.ab 0 + 8#64) dh4Buf .full
      192 sec128 dh4 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) => _rv
    have hcapAfter : vecAppendCapAfter 192 sec128.length dh4.length = 192 := by
      unfold vecAppendCapAfter; rw [hsec128Len, hdh4Len]; simp
    have hphysAfter : vecAppendPhysAfter 192 sec128.length dh4.length (pa - mallocPhysCost 32) = pa - mallocPhysCost 32 := by
      unfold vecAppendPhysAfter; rw [hsec128Len, hdh4Len]; simp
    have hslotsAfter : vecAppendSlotsAfter 192 sec128.length dh4.length (sa - mallocSlotsCost 32) = sa - mallocSlotsCost 32 := by
      unfold vecAppendSlotsAfter; rw [hsec128Len, hdh4Len]; simp
    rw [hcapAfter, hphysAfter, hslotsAfter, ← hdh4Bv]
    prog_steps_block
    prog_steps_block
    have hdh4Forget : (ptsToU32 (e.ab 0 + 32#64) .full ((0#64 : BitVec 64).truncate 32) ∗
        ptsTo (e.ab 0 + 36#64) .full ((leBytes64 0#64).drop 4) ∗
        ptsToU64 (e.ab 0 + 40#64) .full dh4Buf ∗ ptsToU64 (e.ab 0 + 48#64) .full 32#64 ∗
        ptsToUninit (e.ab 0 + 56#64) 4808) ⊢ |==> ptsToUninit (e.ab 0 + 32#64) 4832 := by
      have hf := forget_dh_sret24_lo32 (e.ab 0 + 32#64) 0#64 dh4Buf 32#64
      simp only [bv64_add_add, BitVec.reduceAdd] at hf
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU32 (e.ab 0 + 32#64) .full ((0#64 : BitVec 64).truncate 32) ∗
          ptsTo (e.ab 0 + 36#64) .full ((leBytes64 0#64).drop 4) ∗
          ptsToU64 (e.ab 0 + 40#64) .full dh4Buf ∗ ptsToU64 (e.ab 0 + 48#64) .full 32#64) ∗
          ptsToUninit (e.ab 0 + 56#64) 4808) ?_
      refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
      rwa [bv64_add_add] at hm
    have hdh4Val : (ptsTo dh4Buf .full dh4) ⊢ |==> ptsToUninit dh4Buf 32 :=
      forget_ptsTo dh4Buf dh4 32 hdh4Len
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := pqxdhProg)
      (xs := [dh4Buf, 32#64, 1#64]) (by decide +kernel)
      (e.hBase (pqxdhBaseExt_calls_dealloc pl m dh4Buf 32
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) rfl rfl
      (F := ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 4832 ∗
        RustVecU8CapOwn m.Block (e.ab 0 + 8#64) .full 192 (sec128 ++ dh4) ∗
        PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗ Frame) ?_ ?_
    · refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo dh4Buf .full dh4 ∗
          (ptsToU32 (e.ab 0 + 32#64) .full ((0#64 : BitVec 64).truncate 32) ∗
            ptsTo (e.ab 0 + 36#64) .full ((leBytes64 0#64).drop 4) ∗
            ptsToU64 (e.ab 0 + 40#64) .full dh4Buf ∗ ptsToU64 (e.ab 0 + 48#64) .full 32#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808) ∗
          (m.Block dh4Buf 32 ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
            ptsToUninit (e.ab 0) 8 ∗
            RustVecU8CapOwn m.Block (e.ab 0 + 8#64) .full 192 (sec128 ++ dh4) ∗
            PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗ Frame)) ?_
      refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hdh4Val
        (ProofLib.Arm64.V5.bupd_pair hdh4Forget (AtomSep.bupd_intro _))) (bupd_mono ?_)
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdh4Ne⟩ Entails.rfl))
      sep_perm
    · refine Entails.trans (by sep_perm :
        _ ⊢ RustVecU8CapOwn m.Block (e.ab 0 + 8#64) .full 192 (sec128 ++ dh4) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (by unfold RustVecU8CapOwn; exact Entails.rfl)) ?_
      refine sepExists_elim_left fun secBuf' => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, _, _, hsecNe', hsecBnd'⟩ => ?_
      have hlen160 : (sec128 ++ dh4).length = 160 := by rw [List.length_append, hsec128Len, hdh4Len]
      simp only [bv64_add_add, BitVec.reduceAdd, hlen160, show (192 : Nat) ≠ 0 by omega, ite_false, ite_true]
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpBlockTerm, ProofLib.V4.envGetList, List.map]
      refine Entails.trans ?_ (hOk hdh4 secBuf' hsecNe' hsecBnd')
      dsimp only [PqxdhV5Env.stackLive]; simp only [Nat.reduceSub]; sep_perm

/-- `B0..B37` composed: `is_canonical`, `Vec::with_capacity(192)`, DH1..DH4, handing off to `B37`
with exact `secPre` and remaining heap budget `(pa, sa)`. -/
private theorem pqxdh_b0_to_b37 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (hB37 : ∀ (secBuf : BitVec 64) (secPre : List (BitVec 8)) (pa sa : Nat),
      (secPre.length = 128 ∨ secPre.length = 160) →
      e.physAvail - e.physNeed ≤ pa - mallocPhysCost 32 →
      e.slotsAvail - e.slotsNeed ≤ sa - mallocSlotsCost 32 →
      mallocPhysCost 32 ≤ pa → mallocSlotsCost 32 ≤ sa →
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      (∀ err,
        (match e.ctBs with
         | [] => Except.error SignalProtocolError.noKeyTypeIdentifier
         | b0 :: _ =>
           if b0 != 8#8 then Except.error (.badKeyType b0)
           else if e.ctBs.length != 1569 then Except.error (.badKeyLength e.ctBs.length)
           else Except.ok ()) = Except.error err →
        pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp = .error err) →
      (∀ ctRest, e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
        pqxdhBobPreDecapsOk e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.ctBs e.ourOpkKp = true ∧
        pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
          .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest))) →
      (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗
        ptsTo e.sretPtr .full sretBs ∗
        ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        m.Block secBuf 192 ∗ m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
      e.mc.wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) ⊢
    e.mc.wpBlk 0 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr] := by
  refine pqxdh_b0_to_b2 e sretBs hsretBs fun hcan secBuf hsecNe hsecBnd => ?_
  -- Unpack the key fields of `RecipientParamsOwn` ONCE for all 4 DH legs!
  dsimp only [PqxdhV5Env.paramsAndCt]
  refine Entails.trans (by sep_perm :
    _ ⊢ RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP e.ourIk e.ourIdSk e.ourSpkKp
      e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold RecipientParamsOwn; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun pad6 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpBnd, hpad6⟩ => ?_
  -- Also unpack `IdentityKeyPairAt` (for `ourIdSk @ +32`) and `KeyPairAt` (for `ourSpkKp.privateKey @ +96`)
  refine Entails.trans (by sep_perm :
    _ ⊢ IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗ _) ?_
  refine Entails.trans (sepConj_mono (by unfold IdentityKeyPairAt; exact Entails.rfl)
    (sepConj_mono_left _ (by unfold KeyPairAt; exact Entails.rfl))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hikpBnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(e.paramsPtr + 0x40#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hspkBnd => ?_
  rw [bv64_add_add]
  set restKeys : SepProp :=
    IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
    PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
    KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
    ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
    ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
    ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
    RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs
  have hrepackAll : ∀ (opt : Option KeyPair), e.ourOpkKp = opt →
      (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP opt ∗ restKeys) ⊢ e.paramsAndCt := by
    intro opt hopt; subst hopt
    dsimp only [PqxdhV5Env.paramsAndCt, restKeys]
    have hikp : (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗ PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk) ⊢
        IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk := by
      unfold IdentityKeyPairAt; exact pure_sepConj_intro_left hikpBnd Entails.rfl
    have hspk : (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey) ⊢
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp := by
      unfold KeyPairAt; rw [bv64_add_add]; exact pure_sepConj_intro_left hspkBnd Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗ PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk) ∗
        (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey) ∗ _) ?_
    refine Entails.trans (sepConj_mono hikp (sepConj_mono_left _ hspk)) ?_
    refine Entails.trans (by
      dsimp only [IdentityKeyAt]
      sep_perm :
      _ ⊢ (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
            KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
            IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
            PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
            KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
            ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
            OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
            ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
            ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs) ?_
    refine sepConj_mono_left _ ?_
    unfold RecipientParamsOwn
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    exact pure_sepConj_intro_left ⟨hpBnd, hpad6⟩ Entails.rfl
  -- Budget arithmetic across 5 allocations (`192 + 5 * 32`)
  have hpNeed := e.hphysNeed; have hsNeed := e.hslotsNeed
  have hpAvail := e.hphysAvail; have hsAvail := e.hslotsAvail
  unfold pqxdhAcceptPhysNeed at hpNeed; unfold pqxdhAcceptSlotsNeed at hsNeed
  set pa1 := e.physAvail - mallocPhysCost 192
  set sa1 := e.slotsAvail - mallocSlotsCost 192
  set pa2 := pa1 - mallocPhysCost 32
  set sa2 := sa1 - mallocSlotsCost 32
  set pa3 := pa2 - mallocPhysCost 32
  set sa3 := sa2 - mallocSlotsCost 32
  set pa4 := pa3 - mallocPhysCost 32
  set sa4 := sa3 - mallocSlotsCost 32
  set pa5 := pa4 - mallocPhysCost 32
  set sa5 := sa4 - mallocSlotsCost 32
  -- Leg 1 (`B2 → B9`)
  set fr1 : SepProp :=
    PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
    PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
    OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
    restKeys ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗ e.extra
  refine Entails.trans (by dsimp only [fr1, restKeys, IdentityKeyAt]; sep_perm :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      m.Heap pa1 sa1 ∗ fr1) ?_
  refine pqxdh_b2_to_b9 e secBuf pa1 sa1 fr1 hsecBnd (by omega) (by omega) ?_ ?_
  · intro hdh1 w1 w2 hw2
    have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
        .error .invalidKeyAgreement := by
      unfold pqxdhAcceptEval
      simp only [hcan, hdh1, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    refine Entails.trans ?_ (pqxdh_b15_dh_err e sretBs hsretBs secBuf 32#64 w1 w2 pa1 sa1
      (by omega) (by omega) hsecNe hsecBnd hw2 heval)
    refine Entails.trans (by dsimp only [fr1]; sep_perm :
      _ ⊢ (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ restKeys) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ (hrepackAll e.ourOpkKp rfl)) (by sep_perm)
  · intro hdh1
    set sec64 := List.replicate 32 0xff#8 ++ (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList
    have hsec64Len : sec64.length = 64 := by
      simp only [sec64, List.length_append, List.length_replicate, List.Vector.toList_length]
    -- Leg 2 (`B9 → B14`)
    set fr2 : SepProp :=
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
      restKeys ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗ e.extra
    refine Entails.trans (by dsimp only [fr1, fr2]; sep_perm :
      _ ⊢ e.stackLive secBuf 64#64 ∗ ptsTo secBuf .full sec64 ∗ ptsToUninit (secBuf + 64#64) 128 ∗
        PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        m.Heap pa2 sa2 ∗ fr2) ?_
    refine pqxdh_b9_to_b14 e secBuf sec64 pa2 sa2 fr2 hsec64Len hsecBnd (by omega) (by omega) ?_ ?_
    · intro hdh2 w1 w2 hw2
      have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
          .error .invalidKeyAgreement := by
        unfold pqxdhAcceptEval
        simp only [hcan, hdh1, hdh2, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      refine Entails.trans ?_ (pqxdh_b15_dh_err e sretBs hsretBs secBuf 64#64 w1 w2 pa2 sa2
        (by omega) (by omega) hsecNe hsecBnd hw2 heval)
      refine Entails.trans (by dsimp only [fr2]; sep_perm :
        _ ⊢ (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
              PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
              PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
              PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
              OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ restKeys) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ (hrepackAll e.ourOpkKp rfl)) (by sep_perm)
    · intro hdh2
      set sec96 := sec64 ++ (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList
      have hsec96Len : sec96.length = 96 := by
        simp only [sec96, List.length_append, hsec64Len, List.Vector.toList_length]
      -- Leg 3 (`B14 → B28`)
      set fr3 : SepProp :=
        PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        restKeys ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗ e.extra
      refine Entails.trans (by dsimp only [fr2, fr3]; sep_perm :
        _ ⊢ e.stackLive secBuf 96#64 ∗ ptsTo secBuf .full sec96 ∗ ptsToUninit (secBuf + 96#64) 96 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
          m.Heap pa3 sa3 ∗ fr3) ?_
      refine pqxdh_b14_to_b28 e secBuf sec96 pa3 sa3 fr3 hsec96Len hsecBnd (by omega) (by omega) ?_ ?_ ?_
      · intro hdh3 w1 w2 hw2
        have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
            .error .invalidKeyAgreement := by
          unfold pqxdhAcceptEval
          simp only [hcan, hdh1, hdh2, hdh3, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        refine Entails.trans ?_ (pqxdh_b15_dh_err e sretBs hsretBs secBuf 96#64 w1 w2 pa3 sa3
          (by omega) (by omega) hsecNe hsecBnd hw2 heval)
        refine Entails.trans (by dsimp only [fr3]; sep_perm :
          _ ⊢ (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
                PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
                PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
                PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
                OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ restKeys) ∗ _) ?_
        exact Entails.trans (sepConj_mono_left _ (hrepackAll e.ourOpkKp rfl)) (by sep_perm)
      · -- `ourOpkKp = none` -> `B37` with `sec128`
        intro hdh3 hopk
        set sec128 := sec96 ++ (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList
        have hsec128Len : sec128.length = 128 := by
          simp only [sec128, List.length_append, hsec96Len, List.Vector.toList_length]
        refine Entails.trans ?_ (hB37 secBuf sec128 pa4 sa4 (Or.inl hsec128Len) (by omega) (by omega)
          (by omega) (by omega) hsecNe hsecBnd ?_ ?_)
        · rw [hsec128Len]
          refine Entails.trans (by dsimp only [fr3]; sep_perm :
            _ ⊢ (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
                  PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
                  PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
                  PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
                  OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none ∗ restKeys) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ (hrepackAll none hopk)) (by sep_perm)
        · intro err herr
          unfold pqxdhAcceptEval
          simp only [hcan, hdh1, hdh2, hdh3, hopk, Bool.not_true, Bool.false_eq_true, ite_false]
          cases hct : e.ctBs with
          | nil => rw [hct] at herr; dsimp only at herr ⊢; cases herr; rfl
          | cons b0 ctRest =>
            rw [hct] at herr; dsimp only at herr ⊢
            split_ifs at herr ⊢ <;> (cases herr; rfl)
        · intro ctRest hct hctLen
          refine ⟨?_, ?_⟩
          · unfold pqxdhBobPreDecapsOk
            simp only [bne, hcan, hdh1, hdh2, hdh3, hopk, hct, List.head?_cons, List.length_cons, hctLen,
              beq_self_eq_true, Bool.not_false, Bool.and_true]
          · unfold pqxdhAcceptEval
            simp only [hcan, hdh1, hdh2, hdh3, hopk, hct, Bool.not_true, Bool.false_eq_true, ite_false,
              bne_self_eq_false, List.length_cons, hctLen, List.append_nil]
            rfl
      · -- `ourOpkKp = some opkKp` -> Leg 4 (`B31 → B37`)
        intro hdh3 opkKp hopk
        set sec128 := sec96 ++ (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList
        have hsec128Len : sec128.length = 128 := by
          simp only [sec128, List.length_append, hsec96Len, List.Vector.toList_length]
        -- Unpack `OptKeyPairAt (some opkKp)` -> `PrivateKeyAt (paramsPtr + 265)`
        refine Entails.trans (by sep_perm :
          _ ⊢ OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold OptKeyPairAt; exact Entails.rfl)) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hopkBnd => ?_
        refine Entails.trans (by sep_perm : _ ⊢ KeyPairAt ((e.paramsPtr + 232#64) + 1#64) e.dqP opkKp ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold KeyPairAt; exact Entails.rfl)) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hopkKpBnd => ?_
        rw [bv64_add_add, bv64_add_add]
        have hrepackOpk : (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
            PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
            PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey) ⊢
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) := by
          unfold OptKeyPairAt
          refine pure_sepConj_intro_left hopkBnd (sepConj_mono_right _ ?_)
          unfold KeyPairAt; rw [bv64_add_add, bv64_add_add]
          rw [bv64_add_add] at hopkKpBnd
          exact pure_sepConj_intro_left hopkKpBnd Entails.rfl
        set fr4 : SepProp :=
          PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
          PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
          restKeys ∗ ptsTo e.sretPtr .full sretBs ∗ e.extra
        refine Entails.trans (by dsimp only [fr3, fr4]; sep_perm :
          _ ⊢ e.stackLive secBuf 128#64 ∗ ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
            m.Block secBuf 192 ∗
            PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap pa4 sa4 ∗ fr4) ?_
        refine pqxdh_b31_to_b37 e opkKp secBuf sec128 pa4 sa4 fr4 hsec128Len hsecNe hsecBnd
          (by omega) (by omega) ?_ ?_
        · intro hdh4 w1 w2 hw2
          have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
              .error .invalidKeyAgreement := by
            unfold pqxdhAcceptEval
            simp only [hcan, hdh1, hdh2, hdh3, hopk, hdh4, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
          refine Entails.trans ?_ (pqxdh_b32_dh4_err e sretBs hsretBs secBuf 128#64 w1 w2 pa4 sa4
            (by omega) (by omega) hsecNe hsecBnd hw2 heval)
          refine Entails.trans (by dsimp only [fr4]; sep_perm :
            _ ⊢ (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
                  PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
                  PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hrepackOpk) ?_
          refine Entails.trans (by sep_perm :
            _ ⊢ (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
                  PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
                  PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
                  PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
                  OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) ∗ restKeys) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ (hrepackAll (some opkKp) hopk)) (by sep_perm)
        · intro hdh4 secBuf' hsecNe' hsecBnd'
          set sec160 := sec128 ++ (x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList
          have hsec160Len : sec160.length = 160 := by
            simp only [sec160, List.length_append, hsec128Len, List.Vector.toList_length]
          refine Entails.trans ?_ (hB37 secBuf' sec160 pa5 sa5 (Or.inr hsec160Len) (by omega) (by omega)
            (by omega) (by omega) hsecNe' hsecBnd' ?_ ?_)
          · rw [hsec160Len]
            refine Entails.trans (by dsimp only [fr4]; sep_perm :
              _ ⊢ (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
                    PublicKeyAt (e.paramsPtr + 233#64) e.dqP opkKp.publicKey ∗
                    PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hrepackOpk) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ (PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
                    PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
                    PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
                    PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
                    OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) ∗ restKeys) ∗ _) ?_
            exact Entails.trans (sepConj_mono_left _ (hrepackAll (some opkKp) hopk)) (by sep_perm)
          · intro err herr
            unfold pqxdhAcceptEval
            simp only [hcan, hdh1, hdh2, hdh3, hopk, hdh4, Bool.not_true, Bool.false_eq_true, ite_false]
            cases hct : e.ctBs with
            | nil => rw [hct] at herr; dsimp only at herr ⊢; cases herr; rfl
            | cons b0 ctRest =>
              rw [hct] at herr; dsimp only at herr ⊢
              split_ifs at herr ⊢ <;> (cases herr; rfl)
          · intro ctRest hct hctLen
            refine ⟨?_, ?_⟩
            · unfold pqxdhBobPreDecapsOk
              simp only [bne, hcan, hdh1, hdh2, hdh3, hopk, hdh4, hct, List.head?_cons, List.length_cons, hctLen,
                beq_self_eq_true, Bool.not_false, Bool.and_true]
            · unfold pqxdhAcceptEval
              simp only [hcan, hdh1, hdh2, hdh3, hopk, hdh4, hct, Bool.not_true, Bool.false_eq_true, ite_false,
                bne_self_eq_false, List.length_cons, hctLen]
              rfl

/-! ### Stage 3c: `B42 → B43 → B67 → B44 → B45 → B58 → B59` (`ss` append, HKDF extract/expand, OKM pack) -/

private theorem pqxdh_b58_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 58 false = true := by
  decide +kernel

private theorem ptsTo_sret_split_ok (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 104) :
    ptsTo p .full bs ⊢
      ptsToU32 p .full (word32OfBytesLE (bs.take 4) 0) ∗
      ptsTo (p + 4#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 4).take 16) 0)) ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 20).take 16) 0)) ∗
      ptsTo (p + 36#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 36).take 16) 0)) ∗
      ptsTo (p + 52#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 52).take 16) 0)) ∗
      ptsTo (p + 68#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 68).take 16) 0)) ∗
      ptsTo (p + 84#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 84).take 16) 0)) ∗
      ptsToU32 (p + 100#64) .full (word32OfBytesLE (bs.drop 100) 0) := by
  have h1 := ptsTo_split_n p bs 4 (by omega) (by omega)
  have h2 := ptsTo_split_n (p + 4#64) (bs.drop 4) 16 (by simp [h]) (by simp [h])
  have h3 := ptsTo_split_n (p + 20#64) (bs.drop 20) 16 (by simp [h]) (by simp [h])
  have h4 := ptsTo_split_n (p + 36#64) (bs.drop 36) 16 (by simp [h]) (by simp [h])
  have h5 := ptsTo_split_n (p + 52#64) (bs.drop 52) 16 (by simp [h]) (by simp [h])
  have h6 := ptsTo_split_n (p + 68#64) (bs.drop 68) 16 (by simp [h]) (by simp [h])
  have h7 := ptsTo_split_n (p + 84#64) (bs.drop 84) 16 (by simp [h]) (by simp [h])
  simp only [List.drop_drop, bv64_add_add, BitVec.reduceAdd] at h2 h3 h4 h5 h6 h7
  refine Entails.trans h1 (sepConj_mono (ptsTo_as_u32 _ _ (by simp [h])) ?_)
  refine Entails.trans h2 (sepConj_mono (ptsTo_as_u128 _ _ (by simp [h])) ?_)
  refine Entails.trans h3 (sepConj_mono (ptsTo_as_u128 _ _ (by simp [h])) ?_)
  refine Entails.trans h4 (sepConj_mono (ptsTo_as_u128 _ _ (by simp [h])) ?_)
  refine Entails.trans h5 (sepConj_mono (ptsTo_as_u128 _ _ (by simp [h])) ?_)
  refine Entails.trans h6 (sepConj_mono (ptsTo_as_u128 _ _ (by simp [h])) ?_)
  exact Entails.trans h7 (sepConj_mono (ptsTo_as_u128 _ _ (by simp [h])) (ptsTo_as_u32 _ _ (by simp [h])))

private theorem uninit_split_16x4 (p : BitVec 64) :
    ptsToUninit p 64 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
      ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 := by
  have s1 := uninit_split p 16 48 (by omega)
  have s2 := uninit_split (p + 16#64) 16 32 (by omega)
  have s3 := uninit_split (p + 32#64) 16 16 (by omega)
  rw [bv64_add_add] at s2 s3
  exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _ s3)))

private theorem uninit_split_16x9 (p : BitVec 64) :
    ptsToUninit p 144 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
      ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 := by
  have s1 := uninit_split p 16 128 (by omega)
  have s2 := uninit_split (p + 16#64) 16 112 (by omega)
  have s3 := uninit_split (p + 32#64) 16 96 (by omega)
  have s4 := uninit_split (p + 48#64) 16 80 (by omega)
  have s5 := uninit_split (p + 64#64) 16 64 (by omega)
  have s6 := uninit_split (p + 80#64) 16 48 (by omega)
  have s7 := uninit_split (p + 96#64) 16 32 (by omega)
  have s8 := uninit_split (p + 112#64) 16 16 (by omega)
  rw [bv64_add_add] at s2 s3 s4 s5 s6 s7 s8
  exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _
    (Entails.trans s3 (sepConj_mono_right _ (Entails.trans s4 (sepConj_mono_right _
      (Entails.trans s5 (sepConj_mono_right _ (Entails.trans s6 (sepConj_mono_right _
        (Entails.trans s7 (sepConj_mono_right _ s8)))))))))))))

private theorem forget_16x9 (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 128) :
    (ptsTo p .full (leBytes128 w0) ∗ ptsTo (p + 16#64) .full (leBytes128 w1) ∗
      ptsTo (p + 32#64) .full (leBytes128 w2) ∗ ptsTo (p + 48#64) .full (leBytes128 w3) ∗
      ptsTo (p + 64#64) .full (leBytes128 w4) ∗ ptsTo (p + 80#64) .full (leBytes128 w5) ∗
      ptsTo (p + 96#64) .full (leBytes128 w6) ∗ ptsTo (p + 112#64) .full (leBytes128 w7) ∗
      ptsTo (p + 128#64) .full (leBytes128 w8)) ⊢ |==> ptsToUninit p 144 := by
  have f0 := forget_ptsTo p _ 16 (AtomSep.Pure.leBytes128_length w0)
  have f1 := forget_ptsTo (p + 16#64) _ 16 (AtomSep.Pure.leBytes128_length w1)
  have f2 := forget_ptsTo (p + 32#64) _ 16 (AtomSep.Pure.leBytes128_length w2)
  have f3 := forget_ptsTo (p + 48#64) _ 16 (AtomSep.Pure.leBytes128_length w3)
  have f4 := forget_ptsTo (p + 64#64) _ 16 (AtomSep.Pure.leBytes128_length w4)
  have f5 := forget_ptsTo (p + 80#64) _ 16 (AtomSep.Pure.leBytes128_length w5)
  have f6 := forget_ptsTo (p + 96#64) _ 16 (AtomSep.Pure.leBytes128_length w6)
  have f7 := forget_ptsTo (p + 112#64) _ 16 (AtomSep.Pure.leBytes128_length w7)
  have f8 := forget_ptsTo (p + 128#64) _ 16 (AtomSep.Pure.leBytes128_length w8)
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair f0 (ProofLib.Arm64.V5.bupd_pair f1
    (ProofLib.Arm64.V5.bupd_pair f2 (ProofLib.Arm64.V5.bupd_pair f3
      (ProofLib.Arm64.V5.bupd_pair f4 (ProofLib.Arm64.V5.bupd_pair f5
        (ProofLib.Arm64.V5.bupd_pair f6 (ProofLib.Arm64.V5.bupd_pair f7 f8)))))))) (bupd_mono ?_)
  have m8 := uninit_merge (p + 112#64) 16 16 (by omega)
  have m7 := uninit_merge (p + 96#64) 16 32 (by omega)
  have m6 := uninit_merge (p + 80#64) 16 48 (by omega)
  have m5 := uninit_merge (p + 64#64) 16 64 (by omega)
  have m4 := uninit_merge (p + 48#64) 16 80 (by omega)
  have m3 := uninit_merge (p + 32#64) 16 96 (by omega)
  have m2 := uninit_merge (p + 16#64) 16 112 (by omega)
  have m1 := uninit_merge p 16 128 (by omega)
  rw [bv64_add_add] at m8 m7 m6 m5 m4 m3 m2
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ m8) m7)) m6)) m5)) m4)) m3)) m2)) m1

private theorem forget_16x6 (p : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 128) :
    (ptsTo p .full (leBytes128 w0) ∗ ptsTo (p + 16#64) .full (leBytes128 w1) ∗
      ptsTo (p + 32#64) .full (leBytes128 w2) ∗ ptsTo (p + 48#64) .full (leBytes128 w3) ∗
      ptsTo (p + 64#64) .full (leBytes128 w4) ∗ ptsTo (p + 80#64) .full (leBytes128 w5)) ⊢
      |==> ptsToUninit p 96 := by
  have f0 := forget_ptsTo p _ 16 (AtomSep.Pure.leBytes128_length w0)
  have f1 := forget_ptsTo (p + 16#64) _ 16 (AtomSep.Pure.leBytes128_length w1)
  have f2 := forget_ptsTo (p + 32#64) _ 16 (AtomSep.Pure.leBytes128_length w2)
  have f3 := forget_ptsTo (p + 48#64) _ 16 (AtomSep.Pure.leBytes128_length w3)
  have f4 := forget_ptsTo (p + 64#64) _ 16 (AtomSep.Pure.leBytes128_length w4)
  have f5 := forget_ptsTo (p + 80#64) _ 16 (AtomSep.Pure.leBytes128_length w5)
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair f0 (ProofLib.Arm64.V5.bupd_pair f1
    (ProofLib.Arm64.V5.bupd_pair f2 (ProofLib.Arm64.V5.bupd_pair f3
      (ProofLib.Arm64.V5.bupd_pair f4 f5))))) (bupd_mono ?_)
  have m5 := uninit_merge (p + 64#64) 16 16 (by omega)
  have m4 := uninit_merge (p + 48#64) 16 32 (by omega)
  have m3 := uninit_merge (p + 32#64) 16 48 (by omega)
  have m2 := uninit_merge (p + 16#64) 16 64 (by omega)
  have m1 := uninit_merge p 16 80 (by omega)
  rw [bv64_add_add] at m5 m4 m3 m2
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ m5) m4)) m3)) m2)) m1

private theorem join_u64_pair_to_u128 (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢
      ptsTo p .full (leBytes128 (word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0)) := by
  have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  dsimp only [ptsToU64]
  have hEq := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1)
    (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; omega)
  rw [AtomSep.Pure.leBytes64_length] at hEq
  rw [← hEq]
  exact ptsTo_as_u128 p _ h16

private theorem join_zero128_x6 (p : BitVec 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (p + 32#64) .full (leBytes128 0#128) ∗ ptsTo (p + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (p + 64#64) .full (leBytes128 0#128) ∗ ptsTo (p + 80#64) .full (leBytes128 0#128)) ⊢
      ptsTo p .full (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
        leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128) := by
  have hl : (leBytes128 0#128).length = 16 := AtomSep.Pure.leBytes128_length 0#128
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := p) (by simp [hl]), hl,
      ptsTo_append (addr := p + 16#64) (by simp [hl]), hl,
      ptsTo_append (addr := p + 16#64 + 16#64) (by simp [hl]), hl,
      ptsTo_append (addr := p + 16#64 + 16#64 + 16#64) (by simp [hl]), hl,
      ptsTo_append (addr := p + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl]), hl]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

private theorem val_eq_int_w64 {v : ProofLib.V4.Val} (h : v.ty = .int .w64) :
    ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x =>
    have hw : w = .w64 := by simpa [ProofLib.V4.Val.ty] using h
    subst hw; exact ⟨x, rfl⟩
  | v128 _ => simp [ProofLib.V4.Val.ty] at h
  | bool _ => simp [ProofLib.V4.Val.ty] at h

private theorem pqxdh_b44_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (secBuf : BitVec 64) (secrets okm : List (BitVec 8)) (pa sa : Nat)
    (w32 w48 w96 w112 : BitVec 128) (z0 z1 z2 z3 z4 z5 : BitVec 128)
    (sr0 sr1 sr2 sr3 sr4 sr5 : BitVec 128) (Frame : SepProp)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hFrameForget : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗ Frame) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsTo (e.ab 0 + 32#64) .full (leBytes128 w32) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes128 w48) ∗
      ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (e.ab 0 + 96#64) .full (leBytes128 w96) ∗
      ptsTo (e.ab 0 + 112#64) .full (leBytes128 w112) ∗
      ptsTo (e.ab 0 + 3200#64) .full (leBytes128 z0) ∗
      ptsTo (e.ab 0 + 3216#64) .full (leBytes128 z1) ∗
      ptsTo (e.ab 0 + 3232#64) .full (leBytes128 z2) ∗
      ptsTo (e.ab 0 + 3248#64) .full (leBytes128 z3) ∗
      ptsTo (e.ab 0 + 3264#64) .full (leBytes128 z4) ∗
      ptsTo (e.ab 0 + 3280#64) .full (leBytes128 z5) ∗
      ptsToU32 e.sretPtr .full 0#32 ∗
      ptsTo (e.sretPtr + 4#64) .full (leBytes128 sr0) ∗
      ptsTo (e.sretPtr + 20#64) .full (leBytes128 sr1) ∗
      ptsTo (e.sretPtr + 36#64) .full (leBytes128 sr2) ∗
      ptsTo (e.sretPtr + 52#64) .full (leBytes128 sr3) ∗
      ptsTo (e.sretPtr + 68#64) .full (leBytes128 sr4) ∗
      ptsTo (e.sretPtr + 84#64) .full (leBytes128 sr5) ∗
      ptsToU32 (e.sretPtr + 100#64) .full 0#32 ∗
      m.Block secBuf 192 ∗ m.Heap pa sa ∗ Frame) ⊢
    e.mc.wpBlk 44
      [Val.int .w64 e.sretPtr, Val.int .w64 192#64, Val.int .w64 (e.ab 0 + 32#64), Val.int .w64 secBuf,
        Val.v128 (word128OfBytesLE (okm.take 32) 16), Val.v128 (word128OfBytesLE (okm.take 32) 0),
        Val.v128 (word128OfBytesLE ((okm.drop 64).take 32) 16), Val.v128 (word128OfBytesLE ((okm.drop 64).take 32) 0)] := by
  prog_steps_block
  prog_steps_block
  have hpackOk := pack_sret_ok m.Block e.sretPtr F secrets okm hokmEq e.hsret104
  have hAbs58 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
    (A := arm64V4Arch) (P := pqxdhProg) (ext := e.ext) (cfg := { tlsBase := 0#64 })
    (fn := pqxdhAccept_l2) (ab := e.ab) (post := e.mc.post) (tailPost := e.mc.tailPost)
    (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 58)
    (args := [Val.int .w64 secBuf, Val.int .w64 192#64]) pqxdh_b58_absorbs_bupd
  have hfA := forget_16x6 (e.ab 0 + 32#64)
    (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
    (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0) (word128OfBytesLE ((okm.drop 64).take 32) 16)
  have hfB := forget_16x6 (e.ab 0 + 3200#64)
    (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0) (word128OfBytesLE ((okm.drop 64).take 32) 16)
    (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
  simp only [bv64_add_add, BitVec.reduceAdd] at hfA hfB
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo (e.ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
            ptsTo (e.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
            ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
            ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
            ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
            ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ∗
          (ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
            ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
            ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
            ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
            ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
            ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16))) ∗ Frame) ∗
        (ptsToU32 e.sretPtr .full 0#32 ∗
          ptsTo (e.sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (e.sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (e.sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (e.sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
          ptsTo (e.sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (e.sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsToU32 (e.sretPtr + 100#64) .full 0#32) ∗
        m.Block secBuf 192 ∗ m.Heap pa sa) ?_
  have hmergeF :
      ((ptsTo (e.ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ∗
      (ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
        ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16))) ∗ Frame) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt) := by
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hfA (ProofLib.Arm64.V5.bupd_pair hfB (AtomSep.bupd_intro Frame))) ?_
    exact AtomSep.bupd_bind hFrameForget
  refine Entails.trans (sepConj_mono hmergeF (sepConj_mono_left _ hpackOk)) ?_
  refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs58)
  refine Entails.trans ?_ (pqxdh_b58_dealloc_ret e secBuf pa sa hsecNe hsecBnd)
  have hwand : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗ e.paramsAndCt) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro; exact Entails.trans (by sep_perm) hOkPost
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗
      (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗ e.paramsAndCt)) ?_
  exact sepConj_mono (AtomSep.bupd_intro _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwand)))

private theorem pqxdh_b67_split_prk (base : BitVec 64) (prk : List (BitVec 8)) (hprkLen : prk.length = 32) :
    ptsTo (base + 32#64) .full prk ⊢
      ptsToU64 (base + 32#64) .full (word64OfBytesLE (prk.take 8) 0) ∗
      ptsToU64 (base + 40#64) .full (word64OfBytesLE ((prk.drop 8).take 8) 0) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE (prk.drop 16) 0)) := by
  have s1 := ptsTo_split_n (base + 32#64) prk 8 (by omega) (by omega)
  have s2 := ptsTo_split_n (base + 40#64) (prk.drop 8) 8 (by simp [hprkLen]) (by simp [hprkLen])
  simp only [List.drop_drop, bv64_add_add, BitVec.reduceAdd] at s1 s2
  refine Entails.trans s1 (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hprkLen])) ?_)
  exact Entails.trans s2 (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hprkLen]))
    (ptsTo_as_u128 _ _ (by simp [hprkLen])))

private theorem pqxdh_b67_repack_hmac (F : ShaCompress) (base : BitVec 64)
    (prk bufPad : List (BitVec 8))
    (hab_bnd : base.toNat + 4864 ≤ Arm64.USER_VA_LIMIT) (hab_mod16 : base.toNat % 16 = 0)
    (hbufPad : bufPad.length = 63 - ([] : List (BitVec 8)).length % 64) :
    let hmBs := hmacSha256Bytes F prk [] bufPad
    (ptsTo (base + 3200#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
      ptsTo (base + 3216#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
      ptsTo (base + 3232#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
      ptsTo (base + 3248#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
      ptsTo (base + 3264#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
      ptsTo (base + 3280#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
      ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
      ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
      ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ⊢
      HmacSha256At F (base + 3200#64) .full prk [] := by
  intro hmBs
  have hhmacLen : hmBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
  have h16 := bv64_ab0_align16 base 3200 hab_bnd hab_mod16 rfl (by omega)
  have hbnd : (base + 3200#64).toNat + 144 ≤ 2 ^ 64 := by
    have h1 : base.toNat + 3200 < 2 ^ 64 := by dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3200 < 2 ^ 64),
        Nat.mod_eq_of_lt h1]
    dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd; omega
  unfold HmacSha256At
  refine Entails.trans ?_ (sepExists_intro _ bufPad)
  refine pure_sepConj_intro_left ⟨by omega, hbnd, hbufPad⟩ ?_
  rw [split_hmac144_9_single (base + 3200#64) hmBs hhmacLen]
  simp only [bv64_add_add, BitVec.reduceAdd]; exact Entails.rfl

private theorem pqxdh_b67_forget_frame (base secBuf : BitVec 64)
    (secPre secrets hmBs hmBs2 okm : List (BitVec 8)) (P : SepProp)
    (hsecLenLe : secPre.length ≤ 160) (hsecretsLen : secrets.length = secPre.length + 32) :
    (ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 3200#64) 96 ∗
      (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full 192#64 ∗
        ptsToU64 (base + 16#64) .full secBuf ∗
        ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
        ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
        ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
        ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
        ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
        ptsToUninit (base + 208#64) 2992 ∗
        ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
        ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
        ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
        ptsToUninit (base + 3344#64) 1424 ∗
        ptsTo (base + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (base + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (base + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (base + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (base + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (base + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
        ptsTo secBuf .full secrets ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (192 - (secPre.length + 32)) ∗
        P)) ⊢
      |==> (ptsToUninit base 4864 ∗ ptsToUninit secBuf 192 ∗ P) := by
  have hsecForget : (ptsTo secBuf .full secrets ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (192 - (secPre.length + 32))) ⊢
      |==> ptsToUninit secBuf 192 := by
    have hf := forget_ptsTo secBuf secrets (secPre.length + 32) (by omega)
    refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hm := uninit_merge secBuf (secPre.length + 32) (192 - (secPre.length + 32)) (by omega)
    rwa [show (secPre.length + 32) + (192 - (secPre.length + 32)) = 192 by omega] at hm
  have habHdrForget : (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full 192#64 ∗
      ptsToU64 (base + 16#64) .full secBuf ∗
      ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 secPre.length)) ⊢ |==> ptsToUninit base 32 := by
    have f1 := forget_dh_sret24 (base + 8#64) 192#64 secBuf (BitVec.ofNat 64 secPre.length)
    simp only [bv64_add_add, BitVec.reduceAdd] at f1
    refine Entails.trans (sepConj_mono_right _ f1) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    exact uninit_merge base 8 24 (by omega)
  have h128Forget : (ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
      ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
      ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
      ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
      ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ⊢
      |==> ptsToUninit (base + 128#64) 80 := by
    have f6 := forget_ptsTo (base + 128#64) (leBytes128 (word128OfBytesLE hmBs 64)) 16 (AtomSep.Pure.leBytes128_length _)
    have f7 := forget_ptsTo (base + 144#64) (leBytes128 (word128OfBytesLE hmBs 80)) 16 (AtomSep.Pure.leBytes128_length _)
    have f8 := forget_ptsTo (base + 160#64) (leBytes128 (word128OfBytesLE hmBs 96)) 16 (AtomSep.Pure.leBytes128_length _)
    have f9 := forget_ptsTo (base + 176#64) (leBytes128 (word128OfBytesLE hmBs 112)) 16 (AtomSep.Pure.leBytes128_length _)
    have f10 := forget_ptsTo (base + 192#64) (leBytes128 (word128OfBytesLE hmBs 128)) 16 (AtomSep.Pure.leBytes128_length _)
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair f6 (ProofLib.Arm64.V5.bupd_pair f7
      (ProofLib.Arm64.V5.bupd_pair f8 (ProofLib.Arm64.V5.bupd_pair f9 f10)))) (bupd_mono ?_)
    have m4 := uninit_merge (base + 176#64) 16 16 (by omega)
    have m3 := uninit_merge (base + 160#64) 16 32 (by omega)
    have m2 := uninit_merge (base + 144#64) 16 48 (by omega)
    have m1 := uninit_merge (base + 128#64) 16 64 (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd] at m4 m3 m2 m1
    exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _ m4) m3)) m2)) m1
  have h3296Forget : (ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
      ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
      ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128))) ⊢
      |==> ptsToUninit (base + 3296#64) 48 := by
    have fa := forget_ptsTo (base + 3296#64) (leBytes128 (word128OfBytesLE hmBs2 96)) 16 (AtomSep.Pure.leBytes128_length _)
    have fb := forget_ptsTo (base + 3312#64) (leBytes128 (word128OfBytesLE hmBs2 112)) 16 (AtomSep.Pure.leBytes128_length _)
    have fc := forget_ptsTo (base + 3328#64) (leBytes128 (word128OfBytesLE hmBs2 128)) 16 (AtomSep.Pure.leBytes128_length _)
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair fa (ProofLib.Arm64.V5.bupd_pair fb fc)) (bupd_mono ?_)
    have m2 := uninit_merge (base + 3312#64) 16 16 (by omega)
    have m1 := uninit_merge (base + 3296#64) 16 32 (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd] at m2 m1
    exact Entails.trans (sepConj_mono_right _ m2) m1
  have h4768Forget := forget_16x6 (base + 4768#64)
    (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
    (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0) (word128OfBytesLE ((okm.drop 64).take 32) 16)
  simp only [bv64_add_add, BitVec.reduceAdd] at h4768Forget
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full 192#64 ∗
          ptsToU64 (base + 16#64) .full secBuf ∗
          ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 secPre.length)) ∗
        (ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ∗
        (ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128))) ∗
        (ptsTo (base + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (base + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (base + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (base + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsTo (base + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (base + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ∗
        (ptsTo secBuf .full secrets ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (192 - (secPre.length + 32))) ∗
        (ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 208#64) 2992 ∗
          ptsToUninit (base + 3200#64) 96 ∗ ptsToUninit (base + 3344#64) 1424 ∗ P)) ?_
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair habHdrForget
    (ProofLib.Arm64.V5.bupd_pair h128Forget
      (ProofLib.Arm64.V5.bupd_pair h3296Forget
        (ProofLib.Arm64.V5.bupd_pair h4768Forget
          (ProofLib.Arm64.V5.bupd_pair hsecForget (AtomSep.bupd_intro _)))))) (bupd_mono ?_)
  have m7 := uninit_merge (base + 3344#64) 1424 96 (by omega)
  have m6 := uninit_merge (base + 3296#64) 48 1520 (by omega)
  have m5 := uninit_merge (base + 3200#64) 96 1568 (by omega)
  have m4 := uninit_merge (base + 208#64) 2992 1664 (by omega)
  have m3 := uninit_merge (base + 128#64) 80 4656 (by omega)
  have m2 := uninit_merge (base + 32#64) 96 4736 (by omega)
  have m1 := uninit_merge base 32 4832 (by omega)
  simp only [bv64_add_add, BitVec.reduceAdd] at m7 m6 m5 m4 m3 m2
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit base 32 ∗ ptsToUninit (base + 32#64) 96 ∗
          ptsToUninit (base + 128#64) 80 ∗ ptsToUninit (base + 208#64) 2992 ∗
          ptsToUninit (base + 3200#64) 96 ∗ ptsToUninit (base + 3296#64) 48 ∗
          ptsToUninit (base + 3344#64) 1424 ∗ ptsToUninit (base + 4768#64) 96) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ m7) m6)) m5)) m4)) m3)) m2)) m1)) ?_
  sep_perm

private def padEnv : Nat → (Nat → ProofLib.V4.Val) → List ProofLib.V4.Val → List ProofLib.V4.Val
  | 0, _, tl => tl
  | n + 1, f, tl => f n :: padEnv n f tl

private theorem padEnv_congr (n : Nat) (f g : Nat → ProofLib.V4.Val) (tl : List ProofLib.V4.Val)
    (h : ∀ i < n, f i = g i) : padEnv n f tl = padEnv n g tl := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [padEnv, h n (Nat.lt_succ_self n)]
    exact congrArg _ (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))

private theorem list_eq_padEnv (xs tl : List ProofLib.V4.Val) :
    xs ++ tl = padEnv xs.length (fun i => xs.getD (xs.length - 1 - i) (.int .w64 0#64)) tl := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, padEnv, Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
    congr 1
    rw [ih]
    refine padEnv_congr xs.length _ _ tl fun i hi => ?_
    have hpos : xs.length - i = (xs.length - 1 - i) + 1 := by omega
    rw [hpos, List.getD_cons_succ]

private theorem list_eq_padEnv_take_drop (n : Nat) (env : List ProofLib.V4.Val) (h : n ≤ env.length) :
    env = padEnv n (fun i => (env.take n).getD (n - 1 - i) (.int .w64 0#64)) (env.drop n) := by
  have hlen : (env.take n).length = n := by simp [List.length_take, Nat.min_eq_left h]
  conv_lhs => rw [← List.take_append_drop n env]
  rw [list_eq_padEnv, hlen]

private theorem arm64_wpOps_append {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {ops1 ops2 : List ProofLib.V4.Op} {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} :
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (ops1 ++ ops2) env k =
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops1 env
      (fun env' => ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) ops2 env' k) :=
  ProofLib.V4.wpOps_append _ _ _ _ _ _ _ _ _ _

private theorem arm64_wpOps_padEnv {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {ops : List ProofLib.V4.Op} {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp}
    {Pre : SepProp} (n : Nat) (h : n ≤ env.length)
    (hwp : Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops
      (padEnv n (fun i => (env.take n).getD (n - 1 - i) (.int .w64 0#64)) (env.drop n)) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops env k := by
  rwa [list_eq_padEnv_take_drop n env h]

private def pqxdhB67_tailOps : List ProofLib.V4.Op := [
  .pure (.const128 0#128) [],
  .pure (.allocaAddr 0 32) [],
  .store .w128 0 1,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [1, 0],
  .store .w128 0 3,
  .pure (.allocaAddr 0 64) [],
  .store .w128 0 4,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [1, 0],
  .store .w128 0 6,
  .pure (.allocaAddr 0 32) [],
  .load .w128 0,
  .pure (.allocaAddr 0 48) [],
  .load .w128 0,
  .pure (.allocaAddr 0 64) [],
  .load .w128 0,
  .pure (.allocaAddr 0 80) [],
  .load .w128 0,
  .pure (.const .w64 3216#64) [],
  .pure (.bin .add .w64) [99, 0],
  .store .w128 0 2,
  .pure (.const .w64 3200#64) [],
  .pure (.bin .add .w64) [101, 0],
  .store .w128 0 6,
  .pure (.const .w64 3184#64) [],
  .pure (.bin .add .w64) [103, 0],
  .store .w128 0 10,
  .pure (.const .w64 3168#64) [],
  .pure (.bin .add .w64) [105, 0],
  .store .w128 0 14,
  .pure (.const .w64 100#64) [],
  .pure (.bin .add .w64) [110, 0],
  .pure (.const .w32 0#32) [],
  .store .w32 1 0,
  .pure (.const .w64 4768#64) [],
  .pure (.bin .add .w64) [110, 0],
  .load .w128 0,
  .pure (.const .w64 4784#64) [],
  .pure (.bin .add .w64) [113, 0],
  .load .w128 0,
  .pure (.const .w64 4800#64) [],
  .pure (.bin .add .w64) [116, 0],
  .load .w128 0,
  .pure (.const .w64 4752#64) [],
  .pure (.bin .add .w64) [119, 0],
  .load .w128 0,
  .pure (.const .w64 4736#64) [],
  .pure (.bin .add .w64) [122, 0],
  .load .w128 0,
  .pure (.const .w32 0#32) [],
  .store .w32 128 0,
  .pure (.allocaAddr 0 64) [],
  .store .w128 0 14,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [1, 0],
  .store .w128 0 13,
  .pure (.const .w64 4816#64) [],
  .pure (.bin .add .w64) [129, 0],
  .load .w128 0
]

private theorem b67_decode_zero128 :
    ProofLib.V4.Val.as128
      (ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w128
        (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (leBytes128 0#128)))) = 0#128 := by
  decide +kernel

private def pqxdhB67_midOps : List ProofLib.V4.Op := [
  .pure (.const .w64 112#64) [],
  .pure (.bin .add .w64) [26, 0],
  .load .w128 0,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [2, 0],
  .load .w128 0,
  .pure (.symAddr 14 0) [],
  .pure (.allocaAddr 0 3200) [],
  .pure (.const .w32 46#32) [],
  .pure (.const .w64 46#64) [],
  .pure (.allocaAddr 0 3200) [],
  .pure (.allocaAddr 0 32) [],
  .pure (.const .w64 96#64) [],
  .pure (.bin .sub .w64) [39, 0],
  .pure (.const .w64 3248#64) [],
  .pure (.bin .add .w64) [40, 0],
  .store .w128 0 13,
  .pure (.const .w64 144#64) [],
  .pure (.bin .add .w64) [42, 0],
  .load .w128 0,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [2, 0],
  .load .w128 0,
  .pure (.const .w64 3264#64) [],
  .pure (.bin .add .w64) [48, 0],
  .store .w128 0 18,
  .pure (.const .w32 96#32) [],
  .pure (.const .w64 96#64) [],
  .pure (.const .w64 64#64) [],
  .pure (.bin .add .w64) [19, 0],
  .pure (.allocaAddr 0 32) [],
  .store .w64 0 22,
  .pure (.const .w64 8#64) [],
  .pure (.bin .add .w64) [1, 0],
  .store .w64 0 21,
  .pure (.const .w64 3280#64) [],
  .pure (.bin .add .w64) [57, 0],
  .store .w128 0 14,
  .pure (.allocaAddr 0 80) [],
  .load .w128 0,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [2, 0],
  .load .w128 0,
  .pure (.const .w64 3296#64) [],
  .pure (.bin .add .w64) [64, 0],
  .store .w128 0 18,
  .pure (.allocaAddr 0 64) [],
  .load .w128 0,
  .pure (.const .w64 3184#64) [],
  .pure (.bin .add .w64) [68, 0],
  .store .w128 0 9,
  .pure (.const .w64 3200#64) [],
  .pure (.bin .add .w64) [70, 0],
  .store .w128 0 8,
  .pure (.allocaAddr 0 112) [],
  .load .w128 0,
  .pure (.const .w64 16#64) [],
  .pure (.bin .add .w64) [2, 0],
  .load .w128 0,
  .pure (.const .w64 3168#64) [],
  .pure (.bin .add .w64) [77, 0],
  .store .w128 0 11,
  .pure (.const .w64 3216#64) [],
  .pure (.bin .add .w64) [79, 0],
  .store .w128 0 7,
  .pure (.const .w64 3232#64) [],
  .pure (.bin .add .w64) [81, 0],
  .store .w128 0 6,
  .call 15 10 [46, 45, 43, 31]
]

set_option maxHeartbeats 400000 in
private theorem pqxdh_b67_after_expand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (secBuf : BitVec 64) (secPreLen : Nat)
    (secrets okm hmBs hmBs2 : List (BitVec 8)) (pa sa : Nat)
    (w32_0 w48_0 : BitVec 128) (Fhold : SepProp) (f : Nat → ProofLib.V4.Val)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hFrameForget' : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
      (Fhold ∗
        ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)))) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsTo (e.ab 0 + 32#64) .full (leBytes128 w32_0) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes128 w48_0) ∗
      ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
      ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
      ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
      ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
      ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE hmBs2 0)) ∗
      ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE hmBs2 16)) ∗
      ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE hmBs2 32)) ∗
      ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE hmBs2 48)) ∗
      ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE hmBs2 64)) ∗
      ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE hmBs2 80)) ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsToU32 e.sretPtr .full (word32OfBytesLE (sretBs.take 4) 0) ∗
      ptsTo (e.sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 4).take 16) 0)) ∗
      ptsTo (e.sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 20).take 16) 0)) ∗
      ptsTo (e.sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 36).take 16) 0)) ∗
      ptsTo (e.sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 52).take 16) 0)) ∗
      ptsTo (e.sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 68).take 16) 0)) ∗
      ptsTo (e.sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 84).take 16) 0)) ∗
      ptsToU32 (e.sretPtr + 100#64) .full (word32OfBytesLE (sretBs.drop 100) 0) ∗
      m.Block secBuf 192 ∗ m.Heap pa sa ∗ Fhold) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pqxdhProg e.ext
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o)
      pqxdhB67_tailOps
      (padEnv 81 f
        [Val.int .w64 (BitVec.ofNat 64 secPreLen), Val.int .w64 secBuf, Val.int .w64 (e.ab 0 + 32#64),
         Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 192#64, Val.int .w64 e.sretPtr])
      (fun env' => ProofLib.V4.wpTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pqxdhProg e.ext
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased e.ext 67
        (ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pqxdhProg e.ext
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased e.ext { tlsBase := 0#64 } pqxdhAccept_l2 e.ab e.mc.post e.mc.tailPost (fun o _ => onExit o))
        e.mc.post e.mc.tailPost (ProofLib.V4.Term.br 44 [134, 133, 131, 130, 10, 7, 0, 13]) env') := by
  dsimp only [pqxdhB67_tailOps, padEnv]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  rw [b67_decode_zero128]
  refine Entails.trans ?_ (pqxdh_b44_to_ret e secBuf secrets okm pa sa
    0#128 0#128 (word128OfBytesLE hmBs 32) (word128OfBytesLE hmBs 48)
    0#128 0#128 0#128 0#128 (word128OfBytesLE hmBs2 64) (word128OfBytesLE hmBs2 80)
    (word128OfBytesLE ((sretBs.drop 4).take 16) 0) (word128OfBytesLE ((sretBs.drop 20).take 16) 0)
    (word128OfBytesLE ((sretBs.drop 36).take 16) 0) (word128OfBytesLE ((sretBs.drop 52).take 16) 0)
    (word128OfBytesLE ((sretBs.drop 68).take 16) 0) (word128OfBytesLE ((sretBs.drop 84).take 16) 0)
    (Fhold ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)))
    hokmEq hsecNe hsecBnd hFrameForget' hOkPost)
  dsimp only [ptsToU32]; sep_perm

set_option maxHeartbeats 600000 in
private theorem pqxdh_b67_mid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPreLen : Nat) (secrets prk okm : List (BitVec 8)) (pa sa : Nat)
    (Frame : SepProp) (f : Nat → ProofLib.V4.Val)
    (hprkLen : prk.length = 32)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hokmDef : okm = hkdfExpand F prk pqxdhInfoBytes 96)
    (hokmLen : okm.length = 96)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExpand : e.ext.calls 15 10 (hkdfExpandV4Spec F m.Heap (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4768#64)
      .full .full .discarded prk pqxdhInfoBytes 96 pa sa))
    (hFrameForget : ∀ (bufPad bufPad2 : List (BitVec 8)),
      let hmBs := hmacSha256Bytes F prk [] bufPad
      let hmBs2 := hmacSha256Bytes F prk [] bufPad2
      (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
        (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
          ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
          ptsTo secBuf .full secrets ∗ Frame)) ⊢
        |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (HmacSha256Own F (e.ab 0 + 64#64) prk [] ∗
      ptsTo (e.ab 0 + 32#64) .full prk ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
      ptsTo secBuf .full secrets ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      Frame) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pqxdhProg e.ext
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o)
      (pqxdhB67_midOps ++ pqxdhB67_tailOps)
      (padEnv 23 f
        [Val.int .w64 (BitVec.ofNat 64 secPreLen), Val.int .w64 secBuf, Val.int .w64 (e.ab 0 + 32#64),
         Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 192#64, Val.int .w64 e.sretPtr])
      (fun env' => ProofLib.V4.wpTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pqxdhProg e.ext
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased e.ext 67
        (ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pqxdhProg e.ext
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased e.ext { tlsBase := 0#64 } pqxdhAccept_l2 e.ab e.mc.post e.mc.tailPost (fun o _ => onExit o))
        e.mc.post e.mc.tailPost (ProofLib.V4.Term.br 44 [134, 133, 131, 130, 10, 7, 0, 13]) env') := by
  set ro362 := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  rw [arm64_wpOps_append]
  dsimp only [pqxdhB67_midOps, padEnv]
  refine Entails.trans (sepConj_mono_left _ (by dsimp only [HmacSha256Own, HmacSha256At]; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun bufPad => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hbufPad⟩ => ?_
  set hmBs := hmacSha256Bytes F prk [] bufPad with hhmBsDef
  have hhmBsLen : hmBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
  clear_value hmBs
  rw [split_hmac144_9_single (e.ab 0 + 64#64) hmBs hhmBsLen]
  have h3200Sp := uninit_split_16x9 (e.ab 0 + 3200#64)
  simp only [bv64_add_add, BitVec.reduceAdd] at h3200Sp ⊢
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (e.ab 0 + 32#64) .full prk ∗ ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
        ptsTo secBuf .full secrets ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
        m.Heap pa sa ∗ ptsTo ro362 .discarded pqxdhInfoBytes ∗ Frame) ∗ _) ?_
  generalize hFmid : (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
    ptsTo secBuf .full secrets ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
    m.Heap pa sa ∗ ptsTo ro362 .discarded pqxdhInfoBytes ∗ Frame) = Fmid
  refine Entails.trans (sepConj_mono (pqxdh_b67_split_prk (e.ab 0) prk hprkLen) (sepConj_mono_left _ h3200Sp)) ?_
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
  subst hFmid
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
          ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
          ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
          ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
          ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ∗
        (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128)) ∗ _) ?_
  refine Entails.trans (sepConj_mono (by rw [hhmBsDef]; exact pqxdh_b67_repack_hmac F (e.ab 0) prk bufPad e.hab_bnd e.hab_mod16 hbufPad)
    (sepConj_mono_left _ (by
      have hj := join_zero128_x6 (e.ab 0 + 4768#64); simp only [bv64_add_add, BitVec.reduceAdd] at hj; exact hj))) ?_
  rw [pqxdh_symAddr_eval e.hSymAddr 14]; simp only [pqxdhSymAddr]
  have h_ab3200_al4 : (e.ab 0 + 3200#64).toNat % 4 = 0 := by
    have h16 := bv64_ab0_align16 (e.ab 0) 3200 e.hab_bnd e.hab_mod16 rfl (by omega); omega
  have h_ab3200_144 := e.ab0_bnd 3200 144 (by omega)
  have h_ab32_16 := e.ab0_bnd 32 16 (by omega)
  have h_ab4768_96 := e.ab0_bnd 4768 96 (by omega)
  have hinfo46 : pqxdhInfoBytes.length = 46 := LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes_length
  have hinfoBnd : ro362.toNat + pqxdhInfoBytes.length ≤ 2 ^ 64 := by rw [hinfo46]; exact hro362Bnd
  have hinfoLt : pqxdhInfoBytes.length < 2 ^ 59 := by rw [hinfo46]; omega
  have hinfoBv : (46#64 : BitVec 64) = BitVec.ofNat 64 pqxdhInfoBytes.length := by rw [hinfo46]
  rw [hinfoBv]
  dsimp only [hkdfExpandV4Spec] at hExpand
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := pqxdhProg)
    (xs := [e.ab 0 + 3200#64, e.ab 0 + 32#64, e.ab 0 + 4768#64, 96#64])
    (by decide +kernel) hExpand rfl rfl
    (F := ptsTo (e.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (prk.drop 16) 0)) ∗
      ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
      ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
      ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
      ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
      ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
      ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
      ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
      ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
      ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
      ptsTo secBuf .full secrets ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      Frame) ?_ fun _rx => ?_
  · have hokmUninit : ptsTo (e.ab 0 + 4768#64) .full
        (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
         leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128) ⊢
        |==> ptsToUninit (e.ab 0 + 4768#64) 96 :=
      forget_ptsTo (e.ab 0 + 4768#64) _ 96 (by simp [AtomSep.Pure.leBytes128_length])
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (e.ab 0 + 4768#64) .full
          (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
           leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hokmUninit) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, by omega, by omega, h_ab3200_al4, h_ab3200_144,
        h_ab32_16, hinfoBnd, hinfoLt, h_ab4768_96⟩ Entails.rfl))
    dsimp only [ptsToU64, ro362]
    rw [show (e.ab 0 + 32#64) + 8#64 = e.ab 0 + 40#64 by rw [bv64_add_add]; rfl]
    sep_perm
  dsimp only [ProofLib.V4.wpOps]
  rw [← hokmDef]
  refine Entails.trans (by sep_perm :
    _ ⊢ HmacSha256At F (e.ab 0 + 3200#64) .full prk [] ∗
      (ptsToU64 (e.ab 0 + 32#64) .full ro362 ∗ ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (BitVec.ofNat 64 pqxdhInfoBytes.length)) ∗
      ptsTo (e.ab 0 + 4768#64) .full okm ∗
      ptsTo e.sretPtr .full sretBs ∗ _) ?_
  refine Entails.trans (sepConj_mono (by unfold HmacSha256At; exact Entails.rfl)
    (sepConj_mono (join_u64_pair_to_u128 (e.ab 0 + 32#64) _ _)
      (sepConj_mono_right _ (sepConj_mono_left _ (ptsTo_sret_split_ok e.sretPtr sretBs hsretBs))))) ?_
  refine sepExists_elim_left fun bufPad2 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hbufPad2⟩ => ?_
  set hmBs2 := hmacSha256Bytes F prk [] bufPad2 with hhmBs2Def
  have hhmBs2Len : hmBs2.length = 144 := hmacSha256Bytes_length F prk [] bufPad2 hbufPad2
  clear_value hmBs2
  rw [split_hmac144_9_single (e.ab 0 + 3200#64) hmBs2 hhmBs2Len,
      split_okm96 (e.ab 0 + 4768#64) okm hokmLen]
  simp only [bv64_add_add, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
          ptsTo secBuf .full secrets ∗ Frame) ∗
        (m.Block secBuf 192 ∗ m.Heap pa sa) ∗ _) ?_
  generalize hFhold : (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
    ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
    ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
    ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
    ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
    ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
    ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
    ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
    ptsTo secBuf .full secrets ∗ Frame) = Fhold
  have hFrameForget' : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
      (Fhold ∗
        ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)))) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt) := by
    rw [← hFhold, hhmBsDef, hhmBs2Def]
    refine Entails.trans ?_ (hFrameForget bufPad bufPad2)
    sep_perm
  apply arm64_wpOps_padEnv 81
  · simp
  dsimp only [List.drop]
  refine Entails.trans ?_ (pqxdh_b67_after_expand e sretBs secBuf secPreLen secrets okm hmBs hmBs2 pa sa
    (word128OfBytesLE (leBytes64 ro362 ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) 0)
    (word128OfBytesLE (prk.drop 16) 0)
    Fhold _ hokmEq hsecNe hsecBnd hFrameForget' hOkPost)
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem pqxdh_b67_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPre ss : List (BitVec 8)) (pa sa : Nat)
    (Frame : SepProp)
    (hsecPreLen : secPre.length = 128 ∨ secPre.length = 160)
    (hssLen : ss.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExtract : e.ext.calls 13 9 (hkdfExtractV4Spec F m.Heap (e.ab 0 + 32#64) 0#64 secBuf .full .full
      none (secPre ++ ss) pa sa))
    (hExpand : e.ext.calls 15 10 (hkdfExpandV4Spec F m.Heap (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4768#64)
      .full .full .discarded (hkdfExtractRawBytes F none (secPre ++ ss)) pqxdhInfoBytes 96 pa sa))
    (hFrameForget : ∀ (bufPad bufPad2 : List (BitVec 8)),
      let prk := hkdfExtractRawBytes F none (secPre ++ ss)
      let hmBs := hmacSha256Bytes F prk [] bufPad
      let hmBs2 := hmacSha256Bytes F prk [] bufPad2
      let okm := hkdfExpand F prk pqxdhInfoBytes 96
      (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
        (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
          ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
          ptsTo secBuf .full (secPre ++ ss) ∗ Frame)) ⊢
        |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsToUninit (e.ab 0 + 32#64) 176 ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
      ptsToUninit (e.ab 0 + 4800#64) 16 ∗ ptsToUninit (e.ab 0 + 4816#64) 16 ∗
      ptsToUninit (e.ab 0 + 4832#64) 16 ∗ ptsToUninit (e.ab 0 + 4848#64) 16 ∗
      ptsTo secBuf .full (secPre ++ ss) ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      Frame) ⊢
    e.mc.wpBlk 67
      [Val.int .w64 e.sretPtr, Val.int .w64 192#64, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 (e.ab 0 + 32#64), Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 secPre.length)] := by
  set secrets := secPre ++ ss
  set prk := hkdfExtractRawBytes F none secrets
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  set ro362 := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  have hsecLenLe : secPre.length ≤ 160 := by omega
  have hsecretsLen : secrets.length = secPre.length + 32 := by simp [secrets, hssLen]
  have hprkLen : prk.length = 32 := hkdfExtractRawBytes_length F none secrets
  have hprkEq : prk = hkdfExtract F none secrets := by
    have h1 := LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdfExtractRawBytes_eq_hkdfExtract F none (by simp) secrets
    rw [show prk = hkdfExtractRawBytes F none secrets from rfl, h1]; rfl
  have hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96 := by rw [← hprkEq]
  have hokmLen : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  have h_ab32_al4 : (e.ab 0 + 32#64).toNat % 4 = 0 := by
    have h16 := bv64_ab0_align16 (e.ab 0) 32 e.hab_bnd e.hab_mod16 rfl (by omega)
    omega
  have h_ab32_176 : (e.ab 0 + 32#64).toNat + 176 ≤ 2 ^ 64 := e.ab0_bnd 32 176 (by omega)
  have h_sec_bnd : secBuf.toNat + secrets.length ≤ 2 ^ 64 := by omega
  have h_sec_lt : secrets.length < 2 ^ 59 := by omega
  have h_sec_len_bv : BitVec.ofNat 64 secPre.length + 32#64 = BitVec.ofNat 64 secrets.length := by
    rw [hsecretsLen]; rcases hsecPreLen with h | h <;> rw [h] <;> decide +kernel
  prog_steps_block
  rename_i xUndef hxUndef
  obtain ⟨uUndef, rfl⟩ := val_eq_int_w64 hxUndef
  rw [h_sec_len_bv]
  refine Entails.trans (by dsimp only [HkdfSaltMem]; sep_perm :
    _ ⊢ HkdfSaltMem 0#64 .full none ∗ m.Heap pa sa ∗ _) ?_
  prog_ext_call! hExtract => _re
  dsimp only [PqxdhV5Env.mc]
  apply arm64_wpOps_padEnv 23
  · simp
  dsimp only [List.drop]
  refine Entails.trans ?_ (pqxdh_b67_mid e sretBs hsretBs secBuf secPre.length secrets prk okm pa sa Frame _
    hprkLen hokmEq rfl hokmLen hsecNe hsecBnd hro362Bnd hExpand hFrameForget hOkPost)
  simp only [bv64_add_add, BitVec.reduceAdd, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  sep_perm

private theorem pqxdh_b67_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPre ss : List (BitVec 8)) (pa sa : Nat)
    (hsecPreLen : secPre.length = 128 ∨ secPre.length = 160)
    (hssLen : ss.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExtract : e.ext.calls 13 9 (hkdfExtractV4Spec F m.Heap (e.ab 0 + 32#64) 0#64 secBuf .full .full
      none (secPre ++ ss) pa sa))
    (hExpand : e.ext.calls 15 10 (hkdfExpandV4Spec F m.Heap (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4768#64)
      .full .full .discarded (hkdfExtractRawBytes F none (secPre ++ ss)) pqxdhInfoBytes 96 pa sa))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
      ptsToUninit (e.ab 0 + 32#64) 176 ∗ ptsToUninit (e.ab 0 + 208#64) 2992 ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
      ptsToUninit (e.ab 0 + 4800#64) 16 ∗ ptsToUninit (e.ab 0 + 4816#64) 16 ∗
      ptsToUninit (e.ab 0 + 4832#64) 16 ∗ ptsToUninit (e.ab 0 + 4848#64) 16 ∗
      ptsTo secBuf .full (secPre ++ ss) ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (192 - (secPre.length + 32)) ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes) ⊢
    e.mc.wpBlk 67
      [Val.int .w64 e.sretPtr, Val.int .w64 192#64, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 (e.ab 0 + 32#64), Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 secPre.length)] := by
  let Frame : SepProp :=
    ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
    ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
    ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
    ptsToUninit (e.ab 0 + 208#64) 2992 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 ∗
    ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (192 - (secPre.length + 32)) ∗
    e.paramsAndCt
  refine Entails.trans (by dsimp only [Frame]; sep_perm)
    (pqxdh_b67_core e sretBs hsretBs secBuf secPre ss pa sa Frame hsecPreLen hssLen
      hsecNe hsecBnd hro362Bnd hExtract hExpand (fun bufPad bufPad2 => ?_) hOkPost)
  refine Entails.trans (by dsimp only [Frame]; sep_perm)
    (pqxdh_b67_forget_frame (e.ab 0) secBuf secPre (secPre ++ ss)
      (hmacSha256Bytes F (hkdfExtractRawBytes F none (secPre ++ ss)) [] bufPad)
      (hmacSha256Bytes F (hkdfExtractRawBytes F none (secPre ++ ss)) [] bufPad2)
      (hkdfExpand F (hkdfExtractRawBytes F none (secPre ++ ss)) pqxdhInfoBytes 96)
      e.paramsAndCt (by omega) (by simp [hssLen]))

private theorem pqxdh_b42_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} (e : PqxdhV5Env onExit pl F kyberDecaps m)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf ssBuf : BitVec 64) (secPre ss : List (BitVec 8)) (pa sa : Nat)
    (hsecPreLen : secPre.length = 128 ∨ secPre.length = 160)
    (hssLen : ss.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hssNe : ssBuf ≠ 0#64) (_hssBnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExtract : e.ext.calls 13 9 (hkdfExtractV4Spec F m.Heap (e.ab 0 + 32#64) 0#64 secBuf .full .full
      none (secPre ++ ss) pa sa))
    (hExpand : e.ext.calls 15 10 (hkdfExpandV4Spec F m.Heap (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4768#64)
      .full .full .discarded (hkdfExtractRawBytes F none (secPre ++ ss)) pqxdhInfoBytes 96 pa sa))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
      ptsToUninit (e.ab 0 + 32#64) 4736 ∗
      ptsTo (e.ab 0 + 4768#64) .full ss ∗
      ptsToUninit (e.ab 0 + 4800#64) 64 ∗
      ptsToUninit ssBuf 32 ∗ m.Block ssBuf 32 ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes) ⊢
    e.mc.wpBlk 42 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hsecLenLe : secPre.length ≤ 160 := by omega
  have hssSplit : ptsTo (e.ab 0 + 4768#64) .full ss ⊢
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16)) := by
    conv_lhs =>
      rw [← leBytes128_pair_of_len32 hssLen,
          ptsTo_append (addr := e.ab 0 + 4768#64) (by simp [AtomSep.Pure.leBytes128_length]),
          AtomSep.Pure.leBytes128_length, bv64_add_add]
    exact Entails.rfl
  have hssBufSp : ptsToUninit ssBuf 32 ⊢ ptsToUninit ssBuf 16 ∗ ptsToUninit (ssBuf + 16#64) 16 :=
    uninit_split ssBuf 16 16 (by omega)
  have hsecTailSp : ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ⊢
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) 16 ∗
      ptsToUninit ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) 16 ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (192 - (secPre.length + 32)) := by
    have s1 := uninit_split (secBuf + BitVec.ofNat 64 secPre.length) 16 (192 - secPre.length - 16) (by omega)
    have s2 := uninit_split ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) 16 (192 - (secPre.length + 32)) (by omega)
    rw [show 16 + (192 - secPre.length - 16) = 192 - secPre.length by omega] at s1
    rw [show 16 + (192 - (secPre.length + 32)) = 192 - secPre.length - 16 by omega] at s2
    rw [show ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) + 16#64 =
          secBuf + BitVec.ofNat 64 (secPre.length + 32) by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        rcases hsecPreLen with h | h <;> rw [h] <;> rfl] at s2
    exact Entails.trans s1 (sepConj_mono_right _ s2)
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4736 ⊢
      ptsToUninit (e.ab 0 + 32#64) 176 ∗ ptsToUninit (e.ab 0 + 208#64) 2992 ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 176 4560 (by omega)
    have s2 := uninit_split (e.ab 0 + 208#64) 2992 1568 (by omega)
    have s3 := uninit_split (e.ab 0 + 3200#64) 144 1424 (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd] at s1 s2 s3
    exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _ s3)))
  have h4800Sp := uninit_split_16x4 (e.ab 0 + 4800#64)
  simp only [bv64_add_add, BitVec.reduceAdd] at h4800Sp
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (e.ab 0 + 4768#64) .full ss ∗ ptsToUninit ssBuf 32 ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
      ptsToUninit (e.ab 0 + 32#64) 4736 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 ∗ _) ?_
  refine Entails.trans (sepConj_mono hssSplit (sepConj_mono hssBufSp
    (sepConj_mono hsecTailSp (sepConj_mono hscrSp (sepConj_mono_left _ h4800Sp))))) ?_
  prog_steps_block
  have hB42Cond : (192#64 - BitVec.ofNat 64 secPre.length).ule 31#64 = false := by
    rcases hsecPreLen with h | h <;> rw [h] <;> decide +kernel
  simp only [hB42Cond, Bool.false_eq_true, ite_false]
  prog_steps_block
  have hssBufJoin : (ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
      ptsTo ssBuf .full ss := by
    conv_rhs =>
      rw [← leBytes128_pair_of_len32 hssLen,
          ptsTo_append (addr := ssBuf) (by simp [AtomSep.Pure.leBytes128_length]),
          AtomSep.Pure.leBytes128_length]
    exact Entails.rfl
  have hsecJoin : (ptsTo secBuf .full secPre ∗
      ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
      ptsTo secBuf .full (secPre ++ ss) := by
    have hss2 : (ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
        ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full ss := by
      conv_rhs =>
        rw [← leBytes128_pair_of_len32 hssLen,
            ptsTo_append (addr := secBuf + BitVec.ofNat 64 secPre.length) (by simp [AtomSep.Pure.leBytes128_length]),
            AtomSep.Pure.leBytes128_length]
      exact Entails.rfl
    refine Entails.trans (sepConj_mono_right _ hss2) ?_
    rw [ptsTo_append (addr := secBuf) (by omega)]
    exact Entails.rfl
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
          ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ∗
        (ptsTo secBuf .full secPre ∗
          ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
          ptsTo ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ∗ _) ?_
  refine Entails.trans (sepConj_mono hssBufJoin (sepConj_mono_left _ hsecJoin)) ?_
  prog_ext_call! (e.hBase (pqxdhBaseExt_calls_dealloc pl m ssBuf 32 pa sa)) => _
  refine Entails.trans ?_ (pqxdh_b67_to_ret e sretBs hsretBs secBuf secPre ss pa sa
    hsecPreLen hssLen hsecNe hsecBnd hro362Bnd hExtract hExpand hOkPost)
  sep_perm

private theorem intro_ro_cst32 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8)) := by
  have h1 : ctx ⊢ ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel)
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel)))
  have h2 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ h1)
  refine Entails.trans h2 (sepConj_mono_right _ ?_)
  have h3 : ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes ⊢
      ⌜(pl.atomAddr cst32Atom.id).toNat + cst32Atom.bytes.length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes :=
    Entails.trans (by sep_cancel : _ ⊢ _ ∗ _) (sepConj_mono_left _ (ptsTo_va_bound (by decide +kernel)))
  refine Entails.trans h3 (pure_sepConj_elim_left fun hbnd => pure_sepConj_intro_left ?_ ?_)
  · have hlen : cst32Atom.bytes.length = 32 := by decide +kernel
    rw [hlen] at hbnd; dsimp only [Arm64.USER_VA_LIMIT] at hbnd; omega
  · rw [show cst32Atom.bytes = List.replicate 32 0#8 by decide +kernel]
    exact Entails.rfl

private theorem calc_agr_clamp_lo (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 b &&& 1065151889656#64))) = b &&& 0xf8#8 := by
  revert b; decide +kernel

private theorem calc_agr_clamp_hi (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
        BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide +kernel

private theorem calc_agr_clamp_writeSlice (pad sk : List (BitVec 8))
    (hpad : pad.length = 32) (hsk : sk.length = 32) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice pad 1 (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice sk 1 16) 0)))
          15 (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice sk 15 16) 0)))
        0 [sk.getD 0 0#8 &&& 0xf8#8])
      31 [(sk.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes sk := by
  have hr1 : (AtomSep.Pure.readSlice sk 1 16).length = 16 := by
    simp [AtomSep.Pure.readSlice, hsk]
  have hr15 : (AtomSep.Pure.readSlice sk 15 16).length = 16 := by
    simp [AtomSep.Pure.readSlice, hsk]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ _),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ _)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hr1), List.take_of_length_le (Nat.le_of_eq hr15)]
  unfold clampScalarBytes
  apply List.ext_getElem
  · simp [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice, hpad, hsk]
  · intro i hi1 hi2
    have hi32 : i < 32 := by simp [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice, hpad, hsk] at hi1; exact hi1
    simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD]
    rcases sk with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
      _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
      _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
      _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hsk
    rcases pad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7,
      _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | ⟨p11, _ | ⟨p12, _ | ⟨p13, _ | ⟨p14, _ | ⟨p15,
      _ | ⟨p16, _ | ⟨p17, _ | ⟨p18, _ | ⟨p19, _ | ⟨p20, _ | ⟨p21, _ | ⟨p22, _ | ⟨p23,
      _ | ⟨p24, _ | ⟨p25, _ | ⟨p26, _ | ⟨p27, _ | ⟨p28, _ | ⟨p29, _ | ⟨p30, _ | ⟨p31,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hpad
    interval_cases i <;> rfl

/-- Self-contained placement-generic verification of `<PrivateKey>::calculate_agreement`
requiring only `ProtocolPlacementCore pl` (via `hpl.runtime : RuntimePlacement pl`) and
polymorphic `{heap : Nat → Nat → SepProp}`. -/
private theorem calc_agreement_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {F : ShaCompress}
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
      (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail) := by
  rw [show pl.symAddr privateKeyCalculateAgreementSym =
      pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id
    from hpl.sym_36]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hctEqCode : ctx ⊢ CodeAtomLoaded ctEqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ∀ off,
      pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id off = none :=
    fun off => hpl.no_veneers _ off
  have hskLen : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hpkLen : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hclampLen : (clampScalarBytes sk.bytes.toList).length = 32 := by
    simp [clampScalarBytes, hskLen]
  have hdhEq : x25519 (clampScalarBytes sk.bytes.toList) pk.bytes.toList =
      (x25519Ref sk.bytes pk.bytes).toList := by
    rw [x25519_clampScalarBytes hskLen, ← x25519Ref_toList]
  have hdhLen : (x25519Ref sk.bytes pk.bytes).toList.length = 32 :=
    (x25519Ref sk.bytes pk.bytes).toList_length
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [privateKeyCalculateAgreementSpec]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb0.x8 = sretPtr ∧ rb0.x0 = skPtr ∧ rb0.x1 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4256 + m.mallocStackNeed) ∗
        ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗
        m.Heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0, hx1, hsret24, hpa32, hsa32⟩ => ?_
  unfold PrivateKeyAt PublicKeyAt
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ⌜pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (4256 + m.mallocStackNeed) ∗
      ptsToUninit sretPtr 24 ∗ ptsTo skPtr dqSk sk.bytes.toList ∗
      ptsTo pkPtr dqPk pk.bytes.toList ∗ m.Heap physAvail slotsAvail) ?_
  refine Reaches.pure_left fun hskBnd => Reaches.pure_left fun hpkBnd => ?_
  have hven54 : pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x54 = none := hpl.no_veneers _ _
  have hven64 : pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x64 = none := hpl.no_veneers _ _
  have hven74 : pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x74 = none := hpl.no_veneers _ _
  have hven90 : pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x90 = none := hpl.no_veneers _ _
  have hven9c : pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x9c = none := hpl.no_veneers _ _
  have hvenc0 : pl.veneerAt rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0xc0 = none := hpl.no_veneers _ _
  refine Reaches.mono_pre (sepConj_mono_left _ (Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hcode))) ?_
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ctx ∗ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom pl ∗
      regsOwn rb0 ∗ StackBelow rb0.sp (4256 + m.mallocStackNeed) ∗
      ptsToUninit sretPtr 24 ∗ ptsTo skPtr dqSk sk.bytes.toList ∗
      ptsTo pkPtr dqPk pk.bytes.toList ∗ m.Heap physAvail slotsAvail) ?_
  sym_stack_alloc 0xa0
  set sp1 := rb0.sp - 0xa0#64
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsToUninit sp1 160 ∗ _) ?_
  refine Reaches.mono_pre (sepConj_mono_left _ (AtomSep.assert_pure_left (AtomSep.ptsToUninit_va_bound (by omega)))) ?_
  refine Reaches.mono_pre (by rw [sepConj_assoc]; exact Entails.rfl) ?_
  refine Reaches.pure_left fun hsp1Va => ?_
  have hsp1Bnd : sp1.toNat + 160 ≤ 2 ^ 64 := by dsimp only [Arm64.USER_VA_LIMIT] at hsp1Va; omega
  have hsp1_32 : sp1.toNat + 32 ≤ 2 ^ 64 := by omega
  have hsp1_60 : (sp1 + 0x60#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hsp1_40 : (sp1 + 0x40#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hsp1_20 : (sp1 + 0x20#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  stack_frame split sp1 [32, 32, 32, 32, 32]
  -- Materialize `sp1 + 0..32` so overlapping `stur`/`strb` clamping stores operate on `ptsTo`
  refine Reaches.materialize_uninit sp1 32 fun padSk hpadSk => ?_
  sym_steps! to 0x54
  -- Rewrite clamped 32B buffer at `sp1` to `clampScalarBytes sk.bytes.toList` and copied `pk` at `sp1 + 0x60`
  have hread0 : (AtomSep.Pure.readSlice sk.bytes.toList 0 1).getD 0 0#8 = sk.bytes.toList.getD 0 0#8 := by
    simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, hskLen]
  have hread31 : (AtomSep.Pure.readSlice sk.bytes.toList 31 1).getD 0 0#8 = sk.bytes.toList.getD 31 0#8 := by
    simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, hskLen]
  have hclamp : AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice padSk 1 (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice sk.bytes.toList 1 16) 0)))
          15 (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice sk.bytes.toList 15 16) 0)))
        0 [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice sk.bytes.toList 0 1).getD 0 0#8) &&& 1065151889656#64)))])
      31 [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) ||| BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice sk.bytes.toList 31 1).getD 0 0#8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1))))] =
      clampScalarBytes sk.bytes.toList := by
    rw [hread0, hread31, calc_agr_clamp_lo, calc_agr_clamp_hi]
    exact calc_agr_clamp_writeSlice padSk sk.bytes.toList hpadSk hskLen
  sep_rw [congrArg (ptsTo sp1 .full) hclamp, congrArg (ptsTo (sp1 + 96#64) .full) (leBytes128_pair_of_len32 hpkLen)]
  sym_call (hextCrypto.x25519_dh_ok sp1 (sp1 + 0x60#64) (sp1 + 0x40#64) .full .full
    (clampScalarBytes sk.bytes.toList) pk.bytes.toList)
  sep_rw [show ptsTo (sp1 + 0x40#64) .full (x25519 (clampScalarBytes sk.bytes.toList) pk.bytes.toList) =
    ptsTo (sp1 + 0x40#64) .full (x25519Ref sk.bytes pk.bytes).toList by rw [hdhEq]]
  sym_steps! to 0x64
  sym_call (hextCrypto.x25519_shared_drop_ok (sp1 + 0x40#64) (x25519Ref sk.bytes pk.bytes).toList)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ _) ?_
  refine Reaches.mono_pre (sepConj_mono_left _ (intro_ro_cst32 hro)) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine Reaches.pure_left fun hcst32Bnd => ?_
  sym_steps! to 0x74
  sep_rw [congrArg (ptsTo (sp1 + 32#64) .full) (leBytes128_pair_of_len32 hdhLen)]
  sym_call (ct_eq_32_atom_ok (sp1 + 0x20#64) (pl.atomAddr cst32Atom.id) .full .discarded
    (x25519Ref sk.bytes pk.bytes).toList (List.replicate 32 0#8) hpl hctEqCode
    hextSupp.subtle_black_box_dalek_ok)
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb_ret.x0 = (if ((x25519Ref sk.bytes pk.bytes).toList ==
        [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
         0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) = true
      then 1#64 else 0#64)⌝ ∗ _) ?_
  refine Reaches.pure_left fun hctRet => ?_
  rw [show ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
            0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)) =
      List.replicate 32 0#8 from rfl] at hctRet
  sym_steps! to 0x7c
  sym_branch hbr
  · -- Taken (`0x90`): `dh != zeros32` -> allocate 32B box and write `Ok(box)`
    have hdhNe : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false := by
      rw [hctRet] at hbr
      cases h : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) with
      | false => rfl
      | true => rw [h] at hbr; simp only [ite_true] at hbr; revert hbr; decide +kernel
    sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
    sym_steps! to 0x9c
    sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
    set allocPtr := rb_ret.x0
    refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat % 16 = 0 ∧ allocPtr.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧
            allocPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hptrNe, _, _, hptrBnd⟩ => ?_
    sym_branch hnull
    · exfalso; simp [hptrNe] at hnull
    · sym_steps! to 0xc0
      sym_call (hextCrypto.x25519_static_drop_ok sp1 (clampScalarBytes sk.bytes.toList))
      sym_steps! to 0xcc
      sym_stack_free
      sym_step
      sym_step
      sym_ret!
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      dsimp only [CurveAgreementResultOwn, RustBoxSliceOwn]
      simp only [hdhNe, ite_false, show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
        show (32#64 : BitVec 64).toNat = 32 from rfl, hdhLen, show (32 : Nat) ≠ 0 by omega, ite_true, hx8]
      have hsp16 : ptsTo (sretPtr + 8#64) .full (leBytes64 allocPtr ++ leBytes64 32#64) ⊢
          ptsToU64 (sretPtr + 8#64) .full allocPtr ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full 32#64 := by
        rw [ptsTo_append (addr := sretPtr + 8#64) (by simp)]
        dsimp only [ptsToU64]; simp only [AtomSep.Pure.leBytes64_length]; exact Entails.rfl
      have hdhPair : ptsTo allocPtr .full
          (leBytes128 (word128OfBytesLE (x25519Ref sk.bytes pk.bytes).toList 0) ++
           leBytes128 (word128OfBytesLE (x25519Ref sk.bytes pk.bytes).toList 16)) =
          ptsTo allocPtr .full (x25519Ref sk.bytes pk.bytes).toList :=
        congrArg (ptsTo allocPtr .full) (leBytes128_pair_of_len32 hdhLen)
      rw [hdhPair]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (sretPtr + 8#64) .full (leBytes64 allocPtr ++ leBytes64 32#64) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hsp16) ?_
      refine pure_sepConj_intro_left hsret24 ?_
      have hbox : (ptsToU64 (sretPtr + 8#64) .full allocPtr ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full 32#64 ∗
          ptsTo allocPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ m.Block allocPtr 32) ⊢
          (∃ₛ bufPtr, ⌜(sretPtr + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 32 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full 32#64 ∗
            ptsTo bufPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ m.Block bufPtr 32) := by
        refine Entails.trans ?_ (sepExists_intro _ allocPtr)
        have hsr8 : (sretPtr + 8#64).toNat + 16 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        exact pure_sepConj_intro_left ⟨hsr8, by omega, hptrNe, hptrBnd⟩ Entails.rfl
      refine Entails.trans (by dsimp only [ptsToU64]; sep_cancel :
        _ ⊢ ptsToU64 sretPtr .full 0#64 ∗
          (ptsToU64 (sretPtr + 8#64) .full allocPtr ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full 32#64 ∗
            ptsTo allocPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ m.Block allocPtr 32) ∗
          m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _ hbox)
  · -- Fallthrough (`0x80`): `dh == zeros32` -> write `Err(InvalidKeyAgreement)`
    have hdhZero : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = true := by
      rw [hctRet] at hbr
      cases h : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) with
      | true => rfl
      | false => rw [h] at hbr; simp only [Bool.false_eq_true, ite_false] at hbr; revert hbr; decide +kernel
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsToUninit sretPtr 24 ∗ _) ?_
    refine Reaches.materialize_uninit sretPtr 24 fun srBs hsrBs => ?_
    sym_steps! to 0xc0
    sym_call (hextCrypto.x25519_static_drop_ok sp1 (clampScalarBytes sk.bytes.toList))
    sym_steps! to 0xcc
    sym_stack_free
    sym_step
    sym_step
    sym_ret!
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    dsimp only [CurveAgreementResultOwn]
    simp only [hdhZero, ite_true]
    have hwrErr : AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice srBs 8 [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64))])
        0 (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
        leBytes64 1#64 ++ (3#8 :: srBs.drop 9) := by
      simp only [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
      unfold AtomSep.Pure.writeSlice
      simp [hsrBs, AtomSep.Pure.leBytes64_length]
    rw [hwrErr]
    have hspErr : ptsTo sretPtr .full (leBytes64 1#64 ++ (3#8 :: srBs.drop 9)) ⊢
        ptsToU64 sretPtr .full 1#64 ∗ ptsTo (sretPtr + 8#64) .full (3#8 :: srBs.drop 9) := by
      rw [ptsTo_append (addr := sretPtr) (by simp [hsrBs])]
      dsimp only [ptsToU64]; simp only [AtomSep.Pure.leBytes64_length]; exact Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo sretPtr .full (leBytes64 1#64 ++ (3#8 :: srBs.drop 9)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hspErr) ?_
    refine Entails.trans ?_ (sepExists_intro _ (srBs.drop 9))
    refine pure_sepConj_intro_left ⟨hsret24, by simp [hsrBs]⟩ ?_
    sep_cancel

private theorem pqxdhAccept_l2_allocas : pqxdhAccept_l2.allocas = [{ size := 4864, align := 16 }] := by
  decide +kernel

private theorem pqxdhAccept_l2_entry : pqxdhAccept_l2.entry = 0 := by
  decide +kernel

private theorem ab0_mod16_of_pqxdh_layout {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hsp0, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-4944)).toNat % 16 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have h4944 : ((-4944 : Int) % (2 ^ 64 : Int)).toNat % 16 = 0 := by decide +kernel
  omega

private theorem abiCallOk_pqxdh_sym_of_atom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {spec : AbiSpec} (hpl : ProtocolPlacementCore pl)
    (h : AbiCallOk onExit (pl.atomAddr pqxdhAcceptAtom.id) ctx spec) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx spec := by
  rwa [show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51]

section PqxdhAcceptOfCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  (hplCanon : ProtocolPqxdhCanonPlacement pl)
  (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
  (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
  (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
  (hcore : ctx ⊢ ProtocolCoreCtx pl)
  (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
  (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
  (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
  (hro : ctx ⊢ ProtocolMergedRoCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
  (hcanon : ∀ pkPtr dq pk,
    AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
      (publicKeyIsCanonicalSpec pkPtr dq pk))

include Rep hpNeed hsNeed hstack hpl hplCanon hextCrypto hextSupp hacc
  hcore hcrypto halloc_ctx hcanonCtx hro hrt hm hmemset hcanon

theorem pqxdh_accept_atom_of_ctx_ok :
    AbiCallOk onExit (pl.atomAddr pqxdhAcceptAtom.id) ctx
      (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpec]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hterm, Nat.le_trans hpNeed hpa, Nat.le_trans hsNeed hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpec]
      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  have hExt : Arm64ExtSound onExit ctx (pqxdhTermExt pl F kyberDecaps m) (pqxdhStackOf m) .sysv :=
    pqxdhTermExt_sound m hpl hplCanon hextCrypto hextSupp hcrypto halloc_ctx hcanonCtx hrt hm hmemset hcanon
      (fun srPtr skPtr pkPtr dqSk dqPk sk pk pa sa =>
        calc_agreement_sym_ok m srPtr skPtr pkPtr dqSk dqPk sk pk pa sa hpl hextCrypto hextSupp hcore hro hrt hm)
  have hLinked : Arm64ProgLinked onExit ctx pqxdhProg (pqxdhTermExt pl F kyberDecaps m) (pqxdhStackOf m) .sysv :=
    pqxdhProg_linked m rfl rfl hpl hacc hExt
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [par] =>
      ⌜sret = sretPtr ∧ par = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
        (pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
          Kyber1024DecapsTerminates kpkSec) ∧
        pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 104 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ (pa sa : Nat),
      ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn m.Block sretPtr .full
        (pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa
  refine abiCallOk_of_wpProgCall_sret_first (P := pqxdhProg) (ext := pqxdhTermExt pl F kyberDecaps m)
    (tp := 0#64) (stackOf := pqxdhStackOf m) (sym := 16) (ccId := 0) (cc := pqxdhAccept_cc) (nArgs := 1)
    hLinked (by change pqxdhAccept_ccTable.lookup 0 = some _; decide +kernel) (Nat.le_refl _)
    preFn postFn
    (fun rb => by dsimp only [pqxdhAcceptSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [pqxdhAcceptSpec, postFn]; exact Entails.rfl)
    (fun sret xs hxs => ?_)
  rcases xs with _ | ⟨par, _ | _⟩ <;> simp only [List.length_nil, List.length_cons, Nat.reduceEqDiff] at hxs
  dsimp only [preFn]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜sret = sretPtr ∧ par = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
      (ctx ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)) ?_
  refine pure_sepConj_elim_left fun ⟨hsretEq, hparEq, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
  subst sret; subst par
  have hro362Ctx : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl :=
    Entails.trans hacc (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (intro_ro_400 hacc)
    (sepConj_mono_left _ (Entails.trans (intro_ro_cst16_4d0 hcanonCtx)
      (sepConj_mono_left _ (intro_ro_pqxdhInfo_of_ro hro362Ctx)))))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 104 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap physAvail slotsAvail ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      ctx) ?_
  refine pure_sepConj_elim_left fun hRo400Bnd =>
    pure_sepConj_elim_left fun hRo4d0Bnd =>
    pure_sepConj_elim_left fun hRo362Bnd => ?_
  -- Materialize `ptsToUninit sretPtr 104` BEFORE `prog_inline` (via `wpProgCall_bupd`)
  prog_materialize sretPtr
  intro sretBs hsretBs
  prog_inline
  intro ab hab
  have hab_mod16 := ab0_mod16_of_pqxdh_layout hab
  conv_lhs =>
    rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pqxdhAccept_l2.allocas ab =
        ⌜(ab 0).toNat + 4864 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4864 ∗ emp by
      dsimp only [midAllocaRes]; rw [pqxdhAccept_l2_allocas]
      dsimp only [ProofLib.Core.V5.midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep]]
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [pqxdhAccept_l2_entry]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 4864 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.assert_pure_left (AtomSep.ptsToUninit_va_bound (by omega)))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  let e : PqxdhV5Env onExit pl F kyberDecaps m :=
    { ext := pqxdhTermExt pl F kyberDecaps m
      ab := ab
      sretPtr := sretPtr
      paramsPtr := paramsPtr
      ctBoxPtr := ctBoxPtr
      dqP := dqP
      dqCt := dqCt
      ourIk := ourIk
      ourIdSk := ourIdSk
      ourSpkKp := ourSpkKp
      theirIk := theirIk
      theirEk := theirEk
      kpkPub := kpkPub
      kpkSec := kpkSec
      ctBs := ctBs
      ourOpkKp := ourOpkKp
      selfSess := selfSess
      physAvail := physAvail
      slotsAvail := slotsAvail
      physNeed := pqxdhAcceptPhysNeed
      slotsNeed := pqxdhAcceptSlotsNeed
      retPost := fun rs => matchGprList 0 rs fun _ => postFn sretPtr [paramsPtr]
      extra := ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes
      hSymAddr := rfl
      hBase := fun h => pqxdhTermExt_base pl F kyberDecaps m h
      hab_bnd := hab_bnd
      hab_mod16 := hab_mod16
      hsretAl := hsretAl
      hsret104 := hsret104
      hphysNeed := Nat.le_refl _
      hslotsNeed := Nat.le_refl _
      hphysAvail := hpa0
      hslotsAvail := hsa0
      hRo400Bnd := hRo400Bnd
      hRo4d0Bnd := hRo4d0Bnd
      hErrPost := fun err pa sa hpa hsa heval => by
        dsimp only [matchGprList, postFn]
        rw [heval]
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
        sep_cancel }
  refine Entails.trans (by dsimp only [e, PqxdhV5Env.paramsAndCt]; sep_cancel :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) ?_
  refine pqxdh_b0_to_b37 e sretBs hsretBs fun secBuf secPre pa sa hsecPreLen hpaSub hsaSub
      hpa32 hsa32 hsecNe hsecBnd hPreCt hOkCt => ?_
  refine pqxdh_b37_to_b41_decaps e sretBs hsretBs secBuf secPre pa sa (by omega)
    (by omega) (by omega) hpa32 hsa32 hsecNe hsecBnd hPreCt fun ctRest hct hctLen hkpkLen => ?_
  have ⟨hpreOk, hEvalOk⟩ := hOkCt ctRest hct hctLen
  refine Or.inl ⟨hterm_imp hpreOk, pqxdhTermExt_calls_decaps pl F kyberDecaps m
    (e.ab 0 + 32#64) (e.ab 0 + 3200#64) (e.ab 0 + 4768#64) .full .full kpkSec ctRest (hterm_imp hpreOk),
    fun ssBuf hssNe hssBnd => ?_⟩
  refine Entails.trans ?_ (pqxdh_b42_to_ret e sretBs hsretBs secBuf ssBuf secPre
    (kyberDecaps kpkSec ctRest) (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    hsecPreLen (hextCrypto.decaps_len kpkSec ctRest hkpkLen hctLen)
    hsecNe hsecBnd hssNe hssBnd hRo362Bnd
    (pqxdhTermExt_calls_hkdfExtract pl F kyberDecaps m (e.ab 0 + 32#64) 0#64 secBuf .full .full
      none (secPre ++ kyberDecaps kpkSec ctRest) (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    (pqxdhTermExt_calls_hkdfExpand pl F kyberDecaps m (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4768#64)
      .full .full .discarded (hkdfExtractRawBytes F none (secPre ++ kyberDecaps kpkSec ctRest))
      pqxdhInfoBytes 96 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    ?_)
  · dsimp only [e]; sep_perm
  · dsimp only [e, PqxdhV5Env.paramsAndCt, matchGprList, postFn]
    rw [hEvalOk]
    refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 32))
    refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 32))
    refine pure_sepConj_intro_left ⟨hpaSub, hsaSub⟩ ?_
    sep_perm

theorem pqxdh_accept_sym_of_ctx_ok :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  abiCallOk_pqxdh_sym_of_atom hpl
    (pqxdh_accept_atom_of_ctx_ok F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp hacc hcore hcrypto halloc_ctx hcanonCtx hro hrt hm hmemset hcanon)

end PqxdhAcceptOfCtx

abbrev pqxdh_accept_atom_ok :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {Rep} F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @pqxdh_accept_atom_of_ctx_ok onExit pl ctx _ Rep F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)

abbrev pqxdh_accept_sym_ok :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {Rep} F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @pqxdh_accept_sym_of_ctx_ok onExit pl ctx _ Rep F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
      hpl hplCanon hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)

/-! ## 4. Divergence / `SampleNttStuckPost` Propagation (`B0..B41` V5) -/

theorem pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {Rep : EdPointRep}
    {finalPost : BitVec 64 → SepProp}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail cap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hdecaps_stuck : ∀ (rbDec : MachineRegs) (ctRest : List (BitVec 8)) (Frame : SepProp),
      rbDec.sp.toNat % 16 = 0 →
      kpkSec.length = 3168 → ctRest.length = 1568 →
      ¬ Kyber1024DecapsTerminates kpkSec →
      Reaches onExit (pl.symAddr kyber1024DecapsulateSym)
        (ctx ∗ regsOwn rbDec ∗ StackBelow rbDec.sp (pqxdhAcceptSubStack m) ∗
          ptsTo rbDec.x0 .full kpkSec ∗ ptsTo rbDec.x1 .full ctRest ∗
          ptsToUninit rbDec.x8 32 ∗ Frame)
        finalPost)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 4944 + pqxdhAcceptSubStack m ≤ cap)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = paramsPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpreOk : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa0 : pqxdhAcceptPhysNeed ≤ physAvail) (hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr pqxdhAcceptAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail)
      finalPost := by
  let K : SepProp := ∀ₛ pc', finalPost pc' -∗ ExecAt onExit pc'
  let P0 : SepProp :=
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [P0]; sep_perm : _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P0)
    (reaches_of_abiCallOk_false_k (P := P0) (stackNeed := 4944 + pqxdhAcceptSubStack m) hsp0 hcap ?_)
  rw [hx8, hx0]
  have hExt : Arm64ExtSound onExit ctx (pqxdhStuckExt pl finalPost kpkSec m) (pqxdhStackOf m) .sysv :=
    pqxdhStuckExt_sound m kpkSec hpl hplCanon halloc_ctx hcanonCtx hrt hm hcanon
      (fun srPtr skPtr pkPtr dqSk dqPk sk pk pa sa =>
        calc_agreement_sym_ok m srPtr skPtr pkPtr dqSk dqPk sk pk pa sa hpl hextCrypto hextSupp hcore hro hrt hm)
      hdecaps_stuck
  have hLinked : Arm64ProgLinked onExit ctx pqxdhProg (pqxdhStuckExt pl finalPost kpkSec m) (pqxdhStackOf m) .sysv :=
    pqxdhProg_linked m rfl rfl hpl hacc hExt
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [par] => ⌜sret = sretPtr ∧ par = paramsPtr⌝ ∗ P0 ∗ K
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_sret_first (P := pqxdhProg) (ext := pqxdhStuckExt pl finalPost kpkSec m)
    (tp := 0#64) (stackOf := pqxdhStackOf m) (sym := 16) (ccId := 0) (cc := pqxdhAccept_cc) (nArgs := 1)
    hLinked (by change pqxdhAccept_ccTable.lookup 0 = some _; decide +kernel) (Nat.le_refl _)
    preFn postFn
    (fun rb => by change _ ⊢ ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr⌝ ∗ P0 ∗ K; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sret xs hxs => ?_)
  rcases xs with _ | ⟨par, _ | _⟩ <;> simp only [List.length_nil, List.length_cons, Nat.reduceEqDiff] at hxs
  dsimp only [preFn, P0]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜sret = sretPtr ∧ par = paramsPtr⌝ ∗
      (ctx ∗ ptsToUninit sretPtr 104 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail ∗ K)) ?_
  refine pure_sepConj_elim_left fun ⟨hsretEq, hparEq⟩ => ?_
  subst sret; subst par
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (intro_ro_400 hacc)
    (sepConj_mono_left _ (intro_ro_cst16_4d0 hcanonCtx)))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 104 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap physAvail slotsAvail ∗ K ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
      ctx) ?_
  refine pure_sepConj_elim_left fun hRo400Bnd => pure_sepConj_elim_left fun hRo4d0Bnd => ?_
  prog_materialize sretPtr
  intro sretBs hsretBs
  prog_inline
  intro ab hab
  have hab_mod16 := ab0_mod16_of_pqxdh_layout hab
  conv_lhs =>
    rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep pqxdhAccept_l2.allocas ab =
        ⌜(ab 0).toNat + 4864 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4864 ∗ emp by
      dsimp only [midAllocaRes]; rw [pqxdhAccept_l2_allocas]
      dsimp only [ProofLib.Core.V5.midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep]]
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [pqxdhAccept_l2_entry]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 4864 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.assert_pure_left (AtomSep.ptsToUninit_va_bound (by omega)))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  let e : PqxdhV5Env onExit pl F kyberDecaps m :=
    { ext := pqxdhStuckExt pl finalPost kpkSec m
      ab := ab
      sretPtr := sretPtr
      paramsPtr := paramsPtr
      ctBoxPtr := ctBoxPtr
      dqP := dqP
      dqCt := dqCt
      ourIk := ourIk
      ourIdSk := ourIdSk
      ourSpkKp := ourSpkKp
      theirIk := theirIk
      theirEk := theirEk
      kpkPub := kpkPub
      kpkSec := kpkSec
      ctBs := ctBs
      ourOpkKp := ourOpkKp
      selfSess := selfSess
      physAvail := physAvail
      slotsAvail := slotsAvail
      physNeed := pqxdhAcceptPhysNeed
      slotsNeed := pqxdhAcceptSlotsNeed
      retPost := fun rs => matchGprList 0 rs fun _ => postFn sretPtr [paramsPtr]
      extra := K
      hSymAddr := rfl
      hBase := fun h => pqxdhStuckExt_base pl finalPost kpkSec m h
      hab_bnd := hab_bnd
      hab_mod16 := hab_mod16
      hsretAl := hsretAl
      hsret104 := hsret104
      hphysNeed := Nat.le_refl _
      hslotsNeed := Nat.le_refl _
      hphysAvail := hpa0
      hslotsAvail := hsa0
      hRo400Bnd := hRo400Bnd
      hRo4d0Bnd := hRo4d0Bnd
      hErrPost := fun err _ _ _ _ heval =>
        absurd heval (pqxdhAcceptEval_ne_err_of_preDecapsOk F kyberDecaps
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp hpreOk err) }
  refine Entails.trans (by dsimp only [e, PqxdhV5Env.paramsAndCt]; sep_cancel :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) ?_
  refine pqxdh_b0_to_b37 e sretBs hsretBs fun secBuf secPre pa sa hsecPreLen _ _
      hpa32 hsa32 hsecNe hsecBnd hPreCt _ => ?_
  refine pqxdh_b37_to_b41_decaps e sretBs hsretBs secBuf secPre pa sa (by omega)
    (by omega) (by omega) hpa32 hsa32 hsecNe hsecBnd hPreCt fun ctRest _ _ _ => ?_
  exact Or.inr ⟨finalPost, hdiv, pqxdhStuckExt_calls_decaps pl finalPost kpkSec m ctRest
    (e.ab 0 + 32#64) (e.ab 0 + 3200#64) (e.ab 0 + 4768#64) hdiv, Entails.rfl⟩

abbrev pqxdh_accept_atom_stuck :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] {heap} {Rep} F kyberDecaps m rb0
      sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
      hpl hplCanon hextCrypto hextSupp (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
      hcore halloc_ctx hcanonCtx hro hrt hm hcanon =>
    @pqxdh_accept_atom_stuck_of_decaps_gen_of_ctx onExit pl ctx _ heap Rep (SampleNttStuckPost pl)
      F kyberDecaps m rb0 sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
      hpl hplCanon hextCrypto hextSupp (Entails.trans hrat protocolRatchetPqxdhCtx_to_pqxdhAccept)
      hcore halloc_ctx hcanonCtx hro hrt hm hcanon
      (fun rbDec _ _ _ hkLen _ hdiv' => by
        refine Reaches.mono_pre ?_
          (Reaches.refl_post onExit (pl.symAddr kyber1024DecapsulateSym) (SampleNttStuckPost pl))
        unfold SampleNttStuckPost
        refine Entails.trans ?_ (sepExists_intro _ rbDec)
        refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
        refine Entails.trans ?_ (sepExists_intro _ kpkSec)
        refine Entails.trans ?_ (sepExists_intro _ emp)
        refine pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hkLen, hdiv'⟩)) ?_; sep_cancel)

abbrev pqxdh_accept_sym_stuck :=
  fun {onExit} {pl : LinkPlacement} {ctx} [SepPersistent ctx] {heap} {Rep} F kyberDecaps m rb0
      sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
      (hpl : ProtocolPlacementCore pl) hplCanon hextCrypto hextSupp hrat hcore halloc_ctx hcanonCtx hro hrt hm hcanon
      hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0 =>
    (show pl.symAddr pqxdhAcceptSym = pl.atomAddr pqxdhAcceptAtom.id from hpl.sym_51).symm ▸
      (@pqxdh_accept_atom_stuck onExit pl ctx _ heap Rep F kyberDecaps m rb0
        sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail cap
        hpl hplCanon hextCrypto hextSupp hrat hcore halloc_ctx hcanonCtx hro hrt hm hcanon
        hsp0 hcap hx8 hx0 hsretAl hsret104 hpreOk hdiv hpa0 hsa0)

end LibsignalBinary.Proofs.Protocol.Pqxdh3
