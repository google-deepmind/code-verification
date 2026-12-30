/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.V5Patch
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# ProofLib V5 Reusable `<Pqxdh as Handshake>::accept` Tail, DH2/DH3 Stage & Helpers

Context-minimal (zero `ProtocolPlacementCore` / `Protocol*Ctx`) ProofLib V5 callee
environment (`pqxdhMutExt`), shared separation-logic and V5 ABI helpers,
`PqxdhV5MutEnv` parameterized by arbitrary `acceptRes` and `secCap ∈ {192, 160}`,
unified `pqxdh_v5_lift_accept_ok` (over `MidProg.empty` + `machEnvCtx`), shared
V5 error/dealloc/CT/ML-KEM/HKDF tail blocks (`B6`, `B15`, `B32`, `B37..B45`,
`B56..B59`, `B67`) with `V5Patch.wpBlockTerm_map_fn` transfer (`pqxdh_v5_tail_transfer`),
and block-matching-generic `B1..B2`, `B2..B9`, `B9..B14`, `B14..B28`, `B31..B37`
stage lemmas reused by `Bug02Accept`, `Bug03And31Accept`, and `SmallSubgroupAccept`.

Preserves `pqxdhPatchPreDecapsOk` and `pqxdhPatchAcceptEval` verbatim for
`PrekeyRecvDom`, `PrekeyRecvLeaf`, and `RecvMutPure`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow bupd_frame_l bupd_frame_r bupd_intro bupd_mono bupd_sepConj
  emp emp_sepConj pers_dup ptsTo ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsToUninit_add ptsToUninit_zero ptsTo_append ptsTo_uninit_of_full
  ptsTo_va_bound pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_left sepConj_emp sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro sepImp_elim sepImp_intro
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded CallSig FnSpecAt atomVeneersLoaded_of_noVeneers
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.V5Patch (
  v4TermSuccs wpBlockTerm_map_fn
)
open CryptoGames.HKDF (hkdf hkdfExpand hkdfExtract)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp (
  pqxdhAccept_cc pqxdhAccept_ccTable pqxdhAccept_hints pqxdhAccept_l2
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn VecAppendBudgetOk vecAppendCapAfter vecAppendElementsAtom
  vecAppendElementsSpec vecAppendPhysAfter vecAppendSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractAtom hkdfExtractRawBytes
  hkdfExtractRawBytes_length hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt
  PrivateKeyAt PublicKeyAt RustBoxSliceOwn RustVecU8Own SignalProtocolErrorOwn
  SignalProtocolErrorValOwn SpeMatchesModel SpeRuntimeVal isSpeCopyTag
  speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  HandshakeKeysAt OptKeyPairAt RecipientParamsOwn hkdfExpand_96_length
  pqxdhDeriveKeys pqxdhInfoBytes publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32 split_bytes96
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId CallConvTable Op SymId Term V4Block
  V4CallSpec V4Fn Val wpBlockStep wpBlockTerm wpBlockTerm_unfold wpFnTerm
  wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidrWith Arm64AtomCalleeDesc Arm64CallCfg
  Arm64EnvCtx Arm64Loc FrameChunksAbLayout aapcs64CallConv aapcs64Sret
  abiCallOk_of_abiLowerSoundTermNoTpidrWith
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith arm64V4Arch callConvToCallSig?
  checkArm64AtomNoTpidr
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  MidBlockCtx MidProg midAllocaRes progArch wpFnTerm_midArch_to_env
  wpProgCall
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ExtSound_withCallFam_sret arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty machEnvCtx machEnvCtx_fnSpecAt matchGprList
  midAllocaRes_arm64_eq mkV4SretFirstSpec mkV4SretSpec prog_link_sound
)
open VerifiedLibraries.Common (edSmul fpInv recoverXEven)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

attribute [local irreducible] fpInv recoverXEven edSmul

public section

/-! ## 1. Parameterized Pre-Decaps & Eval for `Bug03` / `Bug31` (Verbatim Pure Exports) -/

/-- Pre-decapsulation predicate parameterized by `checkIk` (`Bug03`: checks
`theirIk` instead of `theirEk`) and `dh4Ik` (`Bug31`: uses `theirIk` instead
of `theirEk` in DH4). -/
@[expose] def pqxdhPatchPreDecapsOk (checkIk dh4Ik : Bool)
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Bool :=
  let canPk := if checkIk then theirIk.publicKey else theirEk
  let dh4Pk := if dh4Ik then theirIk.publicKey else theirEk
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
  let z32 := List.replicate 32 0#8
  let dh4Ok := match ourOpkKp with
    | none => true
    | some opk => (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList != z32
  publicKeyIsCanonicalPure canPk &&
  (dh1 != z32) && (dh2 != z32) && (dh3 != z32) && dh4Ok &&
  (ctBs.head? == some 8#8) && (ctBs.length == 1569)

/-- Pure `<Pqxdh as Handshake>::accept` evaluator parameterized by `checkIk`
(`Bug03`) and `dh4Ik` (`Bug31`). -/
@[expose] def pqxdhPatchAcceptEval (checkIk dh4Ik : Bool) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let canPk := if checkIk then theirIk.publicKey else theirEk
  let dh4Pk := if dh4Ik then theirIk.publicKey else theirEk
  if !publicKeyIsCanonicalPure canPk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let z32 := List.replicate 32 0#8
    let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == z32 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      if dh2 == z32 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == z32 then .error .invalidKeyAgreement
        else
          let base := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
          let secPre? : Option (List (BitVec 8)) := match ourOpkKp with
            | none => some base
            | some opk =>
              let dh4 := (x25519Ref opk.privateKey.bytes dh4Pk.bytes).toList
              if dh4 == z32 then none else some (base ++ dh4)
          match secPre? with
          | none => .error .invalidKeyAgreement
          | some secPre =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
              else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps kpkSec ctRest))

/-! ## 2. ProofLib V5 External Callee Specs, Context-Minimal `Arm64EnvCtx` & Linking -/

@[expose] def isCanonV4Spec (ccId : CallConvId) (pkPtr : BitVec 64) (dq : Dfrac)
    (pk : PublicKey) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 1
    (fun xs => match xs with
      | [x0] => ⌜x0 = pkPtr ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ PublicKeyAt pkPtr dq pk
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ⌜r0.truncate 32 = (if publicKeyIsCanonicalPure pk then 1#32 else 0#32)⌝ ∗
        PublicKeyAt pkPtr dq pk
      | _ => ⌜False⌝)

@[expose] def noAllocShimV4Spec (ccId : CallConvId) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 0 0 (fun _ => emp) (fun _ _ => emp)

@[expose] def rdlAllocV4Spec (ccId : CallConvId)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1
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

@[expose] def calcAgrV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ccId : CallConvId) (m : MallocngIface onExit pl)
    (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4SretSpec ccId 2
    (fun x8 xs => match xs with
      | [x0, x1] =>
        ⌜x8 = sretPtr ∧ x0 = skPtr ∧ x1 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗
        ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗
        m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗
      CurveAgreementResultOwn m.Heap m.Block pa sa sretPtr sk pk)

@[expose] def memcpyV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8))
    (n : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
        ⌜len.toNat = n ∧ srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

@[expose] def deallocV4Spec (ccId : CallConvId)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 0
    (fun xs => match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => heap pa sa)

@[expose] def vecAppendV4Spec (ccId : CallConvId)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs other : List (BitVec 8))
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = selfPtr ∧ x1 = otherPtr ∧ x2 = BitVec.ofNat 64 other.length ∧
          other.length < 2 ^ 63 ∧ otherPtr.toNat + other.length ≤ 2 ^ 64 ∧
          bs.length + other.length ≤ cap⌝ ∗
        RustVecU8CapOwn block selfPtr .full cap bs ∗ ptsTo otherPtr dq other ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      RustVecU8CapOwn block selfPtr .full (vecAppendCapAfter cap bs.length other.length)
        (bs ++ other) ∗
      ptsTo otherPtr dq other ∗
      heap (vecAppendPhysAfter cap bs.length other.length pa)
        (vecAppendSlotsAfter cap bs.length other.length sa))

@[expose] def decapsTermV4Spec (ccId : CallConvId)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec ccId 2
    (fun x8 xs => match xs with
      | [x0, x1] =>
        ⌜x0 = dkPtr ∧ x1 = ctPtr ∧ x8 = sretPtr ∧
          dk.length = 3168 ∧ ct.length = 1568 ∧
          dkPtr.toNat + 3168 ≤ 2 ^ 64 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 ∧
          sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsTo sretPtr .full (kyberDecaps dk ct))

@[expose] def hkdfExtractV4Spec (ccId : CallConvId) (F : ShaCompress)
    (heap : Nat → Nat → SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 5 1
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
        ⌜x0 = outPtr ∧ HkdfSaltRegs x1 x2 saltPtr salt? ∧
          x3 = ikmPtr ∧ x4 = BitVec.ofNat 64 ikm.length ∧
          outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
          ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
        ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr dqSalt salt? ∗
        ptsTo ikmPtr dqIkm ikm ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let prk := hkdfExtractRawBytes F salt? ikm
      ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
      HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ heap pa sa)

@[expose] def hkdfExpandV4Spec (ccId : CallConvId) (F : ShaCompress)
    (heap : Nat → Nat → SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8))
    (okmLen pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 4 1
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
      ptsTo infoPtr dqInfo info ∗ ptsTo okmPtr .full (hkdfExpand F prk info okmLen) ∗
      heap pa sa)

/-- Symbol address table matching `GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp`
(`SymId 0..15`), requiring zero `ProtocolPlacementCore` / `Protocol*Ctx`. -/
@[expose] def pqxdhMutSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr publicKeyIsCanonicalSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr privateKeyCalculateAgreementSym
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr rustDeallocSym
  | 6 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id
  | 7 => pl.atomAddr cst16_off4d0Atom.id
  | 8 => pl.atomAddr vecAppendElementsAtom.id
  | 9 => pl.symAddr kyber1024DecapsulateSym
  | 10 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 11 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 12 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
  | 13 => pl.atomAddr hkdfExtractAtom.id
  | 14 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  | 15 => pl.atomAddr hkdfExpandMultiInfoAtom.id
  | _ => 0#64

/-- Uniform callee stack bound `pqxdhAcceptSubStack m` for every external callee of
`Pqxdh::accept`. -/
@[expose] def pqxdhMutStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat :=
  fun _ => pqxdhAcceptSubStack m

/-- Context-minimal V5 `Arm64EnvCtx` for `ProtoV5PqxdhAcceptDecomp` (and 1-byte/block-compatible
mutants `Bug03`, `Bug31`, `Bug02`). -/
@[expose] def pqxdhMutExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  let e0 : Arm64EnvCtx := Arm64EnvCtx.empty (pqxdhMutSymAddr pl) pqxdhAccept_ccTable
  let e1 := e0.withCallFam 0 1 (fun (p : BitVec 64 × Dfrac × PublicKey) =>
    isCanonV4Spec 1 p.1 p.2.1 p.2.2)
  let e2 := e1.withCall 1 2 (noAllocShimV4Spec 2)
  let e3 := e2.withCallFam 2 3 (fun (p : Nat × Nat) =>
    rdlAllocV4Spec 3 m.Heap m.Block p.1 p.2)
  let e4 := e3.withCallFam 3 4
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × PrivateKey × PublicKey × Nat × Nat) =>
      calcAgrV4Spec 4 m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  let e5 := e4.withCallFam 4 5 (fun (p : Dfrac × List (BitVec 8) × Nat) =>
    memcpyV4Spec 5 p.1 p.2.1 p.2.2)
  let e6 := e5.withCallFam 5 6 (fun (p : BitVec 64 × Nat × Nat × Nat) =>
    deallocV4Spec 6 m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2)
  let e7 := e6.withCallFam 8 5
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × Nat × List (BitVec 8) × List (BitVec 8) × Nat × Nat) =>
      vecAppendV4Spec 5 m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
  let e8 := e7.withCallFam 9 4
    (fun (p : { q : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) //
        Kyber1024DecapsTerminates q.2.2.2.2.2.1 }) =>
      decapsTermV4Spec 4 kyberDecaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
        p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  let e9 := e8.withCallFam 13 9
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Option (List (BitVec 8)) × List (BitVec 8) × Nat × Nat) =>
      hkdfExtractV4Spec 9 F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  e9.withCallFam 15 10
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) × Nat × Nat × Nat) =>
      hkdfExpandV4Spec 10 F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)

/-- Context-minimal `Arm64ExtSound` for `pqxdhMutExt`, taking ONLY individual `AbiCallOk`
hypotheses (zero `ProtocolPlacementCore` / `Protocol*Ctx` dependencies). -/
theorem pqxdhMutExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    (hnoAlloc :
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hagree : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexpand : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hextract : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfPtr otherPtr dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))) :
    Arm64ExtSound onExit ctx (pqxdhMutExt pl F kyberDecaps m) (pqxdhMutStackOf m) .sysv := by
  dsimp only [pqxdhMutExt, isCanonV4Spec, noAllocShimV4Spec, rdlAllocV4Spec,
    calcAgrV4Spec, memcpyV4Spec, deallocV4Spec, vecAppendV4Spec, decapsTermV4Spec,
    hkdfExtractV4Spec, hkdfExpandV4Spec]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 10 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hexpand p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [hkdfExpandMultiInfoSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 9 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hextract p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [hkdfExtractSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_sret ?_
    (by change pqxdhAccept_ccTable.lookup 4 = some _; decide +kernel) ?_
    (fun p _ => by
      dsimp only [kyberDecapsTermCallSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hdk, hct, hb1, hb2, hb3⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, hdk, hct, p.property, hb1, hb2, hb3⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hdecaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
      p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  swap
  · intro _; simp only [kyberDecapsTermCallSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 5 = some _; decide +kernel) ?_
    (fun _ _ => by
      dsimp only [vecAppendElementsSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hlt, hbnd, hfit⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hlt, hbnd, by unfold VecAppendBudgetOk; simp [hfit]⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => happend p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [vecAppendElementsSpec, pqxdhMutStackOf, pqxdhAcceptSubStack, Nat.max_def]
    split_ifs <;> omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 6 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hdealloc p.1 p.2.1 p.2.2.1 p.2.2.2)
  swap
  · intro _; simp only [freeBlockNoRefundSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 5 = some _; decide +kernel) ?_
    (fun _ _ => by
      dsimp only [memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hn, hlen, hdb, hsb⟩ => ?_
      rw [← hn] at hlen hdb hsb ⊢
      exact pure_sepConj_intro_left ⟨hlen, hdb, hsb⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hmemcpy p.1 p.2.1)
  swap
  · intro _; simp only [memcpyUninitSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_sret ?_
    (by change pqxdhAccept_ccTable.lookup 4 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hagree p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [privateKeyCalculateAgreementSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 3 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => halloc p.1 p.2)
  swap
  · intro _; simp only [rdlAllocSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 2 = some _; decide +kernel) ?_
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    hnoAlloc
  swap
  · simp only [rustNoAllocShimSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change pqxdhAccept_ccTable.lookup 1 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hcanon p.1 p.2.1 p.2.2)
  swap
  · intro _; simp only [publicKeyIsCanonicalSpec, pqxdhMutStackOf, pqxdhAcceptSubStack]; omega
  exact arm64ExtSound_empty (pqxdhMutSymAddr pl) pqxdhAccept_ccTable (pqxdhMutStackOf m)

theorem pqxdhMutExt_calls_isCanon (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    (pqxdhMutExt pl F kyberDecaps m).calls 0 1 (isCanonV4Spec 1 pkPtr dq pk) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨pkPtr, dq, pk⟩, rfl⟩)))))))))

theorem pqxdhMutExt_calls_noAllocShim (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl) :
    (pqxdhMutExt pl F kyberDecaps m).calls 1 2 (noAllocShimV4Spec 2) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))))))

theorem pqxdhMutExt_calls_rdlAlloc (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl) (pa sa : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 2 3 (rdlAllocV4Spec 3 m.Heap m.Block pa sa) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨pa, sa⟩, rfl⟩)))))))

theorem pqxdhMutExt_calls_calcAgr (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 3 4
      (calcAgrV4Spec 4 m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa⟩, rfl⟩))))))

theorem pqxdhMutExt_calls_memcpy (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 4 5 (memcpyV4Spec 5 dq srcBs n) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨dq, srcBs, n⟩, rfl⟩)))))

theorem pqxdhMutExt_calls_dealloc (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 5 6 (deallocV4Spec 6 m.Heap m.Block ptr req pa sa) :=
  .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨ptr, req, pa, sa⟩, rfl⟩))))

theorem pqxdhMutExt_calls_vecAppend (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (vecPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (cap : Nat)
    (elems srcBs : List (BitVec 8)) (pa sa : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 8 5
      (vecAppendV4Spec 5 m.Heap m.Block vecPtr srcPtr dqSrc cap elems srcBs pa sa) :=
  .inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨vecPtr, srcPtr, dqSrc, cap, elems, srcBs, pa, sa⟩, rfl⟩)))

theorem pqxdhMutExt_calls_decaps (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8))
    (hTerm : Kyber1024DecapsTerminates dk) :
    (pqxdhMutExt pl F kyberDecaps m).calls 9 4
      (decapsTermV4Spec 4 kyberDecaps dkPtr ctPtr sretPtr dqDk dqCt dk ct) :=
  .inr (.inr (.inl ⟨rfl, rfl, ⟨⟨dkPtr, ctPtr, sretPtr, dqDk, dqCt, dk, ct⟩, hTerm⟩, rfl⟩))

theorem pqxdhMutExt_calls_hkdfExtract (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 13 9
      (hkdfExtractV4Spec 9 F m.Heap outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm pa sa) :=
  .inr (.inl ⟨rfl, rfl, ⟨outPtr, saltPtr, ikmPtr, dqSalt, dqIkm, salt?, ikm, pa, sa⟩, rfl⟩)

theorem pqxdhMutExt_calls_hkdfExpand (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen pa sa : Nat) :
    (pqxdhMutExt pl F kyberDecaps m).calls 15 10
      (hkdfExpandV4Spec 10 F m.Heap hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo
        prk info okmLen pa sa) :=
  .inl ⟨rfl, rfl, ⟨hkdfPtr, infoCellPtr, infoPtr, okmPtr, dqHkdf, dqCell, dqInfo,
    prk, info, okmLen, pa, sa⟩, rfl⟩

/-- Certifies `Arm64AbiLowerSoundTermNoTpidrWith` on `machEnvCtx` for ANY patched `atom'` and
`fn'` certified against `pqxdhAccept_ccTable` and `pqxdhAccept_hints` via
`V5Patch.checkArm64AtomNoTpidr_patch_block`, lifting cleanly to `raiseFn .erased fn' {}` via
`V5Patch.abiLowerSoundTermNoTpidrWith_raiseFn`. -/
theorem pqxdhMut_lowerSound_of_check {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (fn : V4Fn) (m : MallocngIface onExit pl)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hcc : fn.cc = 0)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoVen : ∀ off, pl.veneerAt atom.id off = none)
    (hchk : checkArm64AtomNoTpidr atom pqxdhAccept_ccTable pqxdhAccept_hints fn = true)
    (hNoJump26 : atom.relocs.all (fun r => r.kind != .jump26) = true)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fn = true := by decide +kernel) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx
      (machEnvCtx onExit ctx (pqxdhMutExt pl F kyberDecaps m) (pqxdhMutStackOf m) .sysv)
      pqxdhAccept_cc (4944 + pqxdhAcceptSubStack m) .sysv
      (FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks) fn := by
  have hven : ctx ⊢ AtomVeneersLoaded atom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hnoVen)
  have hPair : ProofLib.Arm64.V4.checkArm64Atom atom pqxdhAccept_ccTable pqxdhAccept_hints fn = true ∧
      ProofLib.Arm64.V4.checkAtomNoTpidr atom pqxdhAccept_hints = true := by
    unfold checkArm64AtomNoTpidr at hchk; exact (Bool.and_eq_true _ _).mp hchk
  have hframeEq : pqxdhAccept_hints.frameSize + pqxdhAcceptSubStack m = 4944 + pqxdhAcceptSubStack m := rfl
  rw [← hframeEq]
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit atom pl ctx
    pqxdhAccept_ccTable pqxdhAccept_cc pqxdhAccept_hints fn
    (machEnvCtx onExit ctx (pqxdhMutExt pl F kyberDecaps m) (pqxdhMutStackOf m) .sysv)
    (pqxdhAcceptSubStack m) (fun d => pqxdhMutStackOf m d.sym)
    (by rw [hcc]; rfl)
    (by intro l hl; dsimp only [Arm64Loc.aapcs64Preserved, pqxdhAccept_cc] at hl ⊢; simp_all)
    hcode hven hPair.1 hPair.2
    (fun _ _ => Nat.le_refl _)
    (hCalls := ?_) (hDataRefs := ?_) (hSyms := ?_) (hTailTop := Or.inr (Or.inl hNoJump26))
    (hNoStxr := hNoStxr)
  · intro desc calleeCc sig spec hmem hlk hsig hcall
    dsimp only [pqxdhAccept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_⟩ <;>
      · have hFn := machEnvCtx_fnSpecAt (ext := pqxdhMutExt pl F kyberDecaps m)
          (stackOf := pqxdhMutStackOf m) (flavor := .sysv) hlk hsig hcall
        convert hFn using 2
        simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, pqxdhMutExt,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
  · intro desc hmem
    dsimp only [pqxdhAccept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simp only [machEnvCtx, pqxdhMutExt,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro desc hmem
    dsimp only [pqxdhAccept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      (simp only [machEnvCtx, pqxdhMutExt,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)

/-! ## 3. Shared `.rodata`, Byte-Chunk, Alignment, Packing & Layout Helpers -/

private theorem roData_loaded_extract (pl : LinkPlacement) (a : ObjDataAtom)
    (n : Nat) (hsz : a.size = n) (hnr : a.relocs = []) (hbl : a.bytes.length = a.size) :
    RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + n ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a.id) .discarded a.bytes := by
  have hp : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + n ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl) (by
      rw [← sepConj_emp ⌜_⌝]
      exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
        rw [pure_eq_emp (by omega)]; exact Entails.rfl)
  exact Entails.trans (AtomSep.assert_pure_left hp)
    (sepConj_mono_right _ (roDataAtomLoaded_noRelocs hnr hbl))

theorem cst16_off4d0_bytes_eq :
    leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64 := by
  decide +kernel

theorem lanon_400_bytes_len :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.length = 28 := by
  decide +kernel

theorem lanon_400_split_0 :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 0) ++
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 16 := by
  decide +kernel

theorem lanon_400_split_12 :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes =
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 12 ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 12) := by
  decide +kernel

theorem lanon_400_overlap_eq :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes =
      (leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 0)).take 12 ++
      leBytes128 (word128OfBytesLE lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes 12) := by
  decide +kernel

theorem intro_ro_invalidBaseKey_atoms {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro400 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64 ∧
        (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id)
          .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
          (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) := by
  have hb1 := roData_loaded_extract pl lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom 28 rfl rfl rfl
  have hb2 := roData_loaded_extract pl cst16_off4d0Atom 16 rfl rfl rfl
  rw [show cst16_off4d0Atom.bytes = leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) by
    decide +kernel] at hb2
  have h12 := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono (Entails.trans hro400 hb1) (Entails.trans hro4d0 hb2))
  refine Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans h12 ?_))
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun h1 => ?_
  rw [AtomSep.sepConj_comm (ptsTo _ _ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun h2 => ?_
  exact pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_perm)

theorem intro_ro_pqxdhInfo_atom {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hro362 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) := by
  have hb := roData_loaded_extract pl lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom 46 rfl rfl rfl
  rw [show lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.bytes = pqxdhInfoBytes by decide +kernel] at hb
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro362 hb))

theorem sepExists_elim_left {α : Sort _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q :=
  sepImp_elim (sepExists_elim fun x => sepImp_intro (h x))

theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  bv_solve

theorem bv64_add_add (x c1 c2 : BitVec 64) : (x + c1) + c2 = x + (c1 + c2) :=
  BitVec.add_assoc x c1 c2

theorem bv64_add1_bnd (x : BitVec 64) (n : Nat) (hn : 1 ≤ n)
    (h : x.toNat + n ≤ 2 ^ 64) : (x + 1#64).toNat + (n - 1) ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem bv64_ab0_align16 (a : BitVec 64) (off : Nat)
    (h1 : a.toNat + 4864 ≤ Arm64.USER_VA_LIMIT) (h2 : a.toNat % 16 = 0)
    (hoff16 : off % 16 = 0) (hoff : off ≤ 4864) :
    (a + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  dsimp only [Arm64.USER_VA_LIMIT] at h1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1' : off < 2 ^ 64 := by omega
  have h2' : a.toNat + off < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2']
  omega

theorem bv64_and1_of_trunc32 (x : BitVec 64) (b : Bool)
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    ((x &&& 1#64) == 0#64) = !b := by
  cases b <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  · simp only [beq_iff_eq]; bv_solve
  · simp only [beq_eq_false_iff_ne]; bv_solve

theorem val_eq_int_w64 {v : Val} (h : v.ty = .int .w64) :
    ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x =>
    have hw : w = .w64 := by simpa [Val.ty] using h
    subst hw; exact ⟨x, rfl⟩
  | v128 _ => simp [Val.ty] at h
  | bool _ => simp [Val.ty] at h

theorem ff32_eq_qpair :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 = List.replicate 32 0xff#8 := by
  decide +kernel

theorem malloc28_le_pqxdhAcceptNeed :
    mallocPhysCost 28 ≤ pqxdhAcceptPhysNeed ∧ mallocSlotsCost 28 ≤ pqxdhAcceptSlotsNeed := by
  decide +kernel

theorem ab0_mod16_of_pqxdh_layout {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout pqxdhAccept_hints.frameSize pqxdhAccept_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hsp0, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-4944)).toNat % 16 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have h4944 : ((-4944 : Int) % (2 ^ 64 : Int)).toNat % 16 = 0 := by decide +kernel
  omega

theorem forget_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

theorem uninit_merge (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) := by
  rw [← ptsToUninit_add h]; exact Entails.rfl

theorem uninit_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) ⊢ (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) := by
  rw [ptsToUninit_add h]; exact Entails.rfl

theorem ptsTo_cons_eq {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {tl : List (BitVec 8)}
    (h : tl.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (b :: tl) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq tl) := by
  simpa [ptsToU8] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := tl) (by simp; omega)

theorem pqxdh_split_cons (addr : BitVec 64) (dq : Dfrac) (b0 : BitVec 8)
    (rest : List (BitVec 8)) (hbnd : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b0 :: rest) =
      (ptsToU8 addr dq b0 ∗ ptsTo (addr + 1#64) dq rest) :=
  ptsTo_cons_eq hbnd

theorem pqxdh_split_cons2 (addr : BitVec 64) (dq : Dfrac) (b0 b1 : BitVec 8)
    (rest : List (BitVec 8)) (hbnd : rest.length + 2 ≤ 2 ^ 64) :
    ptsTo addr dq (b0 :: b1 :: rest) =
      (ptsToU8 addr dq b0 ∗ ptsToU8 (addr + 1#64) dq b1 ∗
        ptsTo (addr + 2#64) dq rest) := by
  rw [pqxdh_split_cons addr dq b0 (b1 :: rest) (by simp; omega),
      pqxdh_split_cons (addr + 1#64) dq b1 rest (by omega),
      show (addr + 1#64) + 1#64 = addr + 2#64 by bv_omega]

theorem ptsTo_split_n (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo addr .full bs ⊢
      ptsTo addr .full (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) .full (bs.drop n) := by
  rw [AtomSep.ptsTo_split_at hn hbs]; exact Entails.rfl

theorem ptsTo_as_u32 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 4) :
    ptsTo addr .full bs ⊢ ptsToU32 addr .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

theorem ptsTo_as_u64 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo addr .full bs ⊢ ptsToU64 addr .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

theorem ptsTo_as_u128 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo addr .full bs ⊢ ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

theorem ptsTo_as_u8 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 1) :
    ptsTo addr .full bs ⊢ ptsToU8 addr .full (bs.head (by intro he; simp [he] at h)) := by
  cases bs with
  | nil => simp at h
  | cons b tl =>
    cases tl with
    | nil => dsimp only [ptsToU8]; exact Entails.rfl
    | cons _ _ => simp at h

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
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  repeat (rw [ptsTo_append (by simp [hl16]), hl16])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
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

theorem uninit_split_16x4 (p : BitVec 64) :
    ptsToUninit p 64 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
      ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 := by
  have s1 := uninit_split p 16 48 (by omega)
  have s2 := uninit_split (p + 16#64) 16 32 (by omega)
  have s3 := uninit_split (p + 32#64) 16 16 (by omega)
  rw [bv64_add_add] at s2 s3
  exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _ s3)))

theorem uninit_split_16x9 (p : BitVec 64) :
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

theorem forget_16x6 (p : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 128) :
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

theorem join_u64_pair_to_u128 (p w0 w1 : BitVec 64) :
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

theorem join_zero128_x6 (p : BitVec 64) :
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

theorem ptsToU64_split_lo32 (p w : BitVec 64) :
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

theorem forget_dh_sret24 (p w0 w1 w2 : BitVec 64) :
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

theorem forget_dh_sret24_lo32 (p w0 w1 w2 : BitVec 64) :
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

theorem forget_b0_stack (a : BitVec 64) :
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

theorem split_dh_err_pad15 (base : BitVec 64) (pad15 : List (BitVec 8))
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

theorem trunc32_and_ff_of_head3 (rest : List (BitVec 8)) (h : rest.length = 7) :
    (BitVec.truncate 32 (word64OfBytesLE (3#8 :: rest) 0) &&& 255#32) = 3#32 := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;> try omega
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  bv_solve

theorem ptsTo_sret_split_b56 (sretPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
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
  simp only [List.drop_drop, bv64_add_add, BitVec.reduceAdd] at h2 h3 h4 h5 h6
  refine Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _
      (Entails.trans h5 (sepConj_mono_right _ h6)))))))))) ?_
  exact sepConj_mono (ptsTo_as_u32 _ _ (by simp [hbs]))
    (sepConj_mono_right _ (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
      (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
        (sepConj_mono_left _ (ptsTo_as_u64 _ _ (by simp [hbs]))))))

theorem ptsTo_sret_split_dh (sretPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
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
  simp only [List.drop_drop, bv64_add_add, BitVec.reduceAdd] at h2 h3 h4 h5
  refine Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _ h5)))))))) ?_
  exact sepConj_mono (ptsTo_as_u32 _ _ (by simp [hbs]))
    (sepConj_mono_right _ (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
      (sepConj_mono_left _ (ptsTo_as_u64 _ _ (by simp [hbs])))))

theorem ptsTo_sret_split_b7 (sretPtr : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 104) :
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
  simp only [List.drop_drop, bv64_add_add, BitVec.reduceAdd] at h2 h3 h4 h5 h6 h7
  refine Entails.trans (Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
    (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _
      (Entails.trans h5 (sepConj_mono_right _ (Entails.trans h6 (sepConj_mono_right _ h7)))))))))))) ?_
  exact sepConj_mono (ptsTo_as_u32 _ _ (by simp [hbs]))
    (sepConj_mono_right _ (sepConj_mono (ptsTo_as_u128 _ _ (by simp [hbs]))
      (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
        (sepConj_mono (ptsTo_as_u64 _ _ (by simp [hbs]))
          (sepConj_mono_left _ (ptsTo_as_u8 _ _ (by simp [hbs])))))))

theorem ptsTo_sret_split_ok (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 104) :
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

theorem pack_sret_ok (mBlock : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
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

theorem pack_pqxdh_copy_err (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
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

theorem pack_pqxdh_not_canon_err (block : BitVec 64 → Nat → SepProp)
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
    simp only [Nat.sub_self, show ¬(28 = 0) by decide +kernel, ↓reduceIte, ptsToUninit_zero]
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
    (sepConj_mono_right _ (sepConj_mono hvec hcons))))

theorem pack_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    ptsTo secBuf .full (List.replicate 32 0xff#8) := by
  rw [← ff32_eq_qpair, ptsTo_append (addr := secBuf) (by simp [AtomSep.Pure.leBytes128_length]),
      AtomSep.Pure.leBytes128_length]
  exact Entails.rfl

theorem forget_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    |==> ptsToUninit secBuf 32 :=
  Entails.trans
    (ProofLib.Arm64.V5.bupd_pair
      (forget_ptsTo secBuf _ 16 (AtomSep.Pure.leBytes128_length _))
      (forget_ptsTo (secBuf + 16#64) _ 16 (AtomSep.Pure.leBytes128_length _)))
    (bupd_mono (uninit_merge secBuf 16 16 (by decide +kernel)))

theorem merge_sec_32 (secBuf : BitVec 64) (a b : List (BitVec 8))
    (ha : a.length ≤ 128) (hb : b.length = 32) :
    (ptsTo secBuf .full a ∗ ptsTo (secBuf + BitVec.ofNat 64 a.length) .full b) ⊢
    ptsTo secBuf .full (a ++ b) := by
  rw [ptsTo_append (by omega)]; exact Entails.rfl

theorem pqxdh_repack_params_outer (mBlock : BitVec 64 → Nat → SepProp)
    (paramsPtr ctBoxPtr : BitVec 64) (dqP : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec pad6 : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (hpar304 : paramsPtr.toNat + 304 ≤ 2 ^ 64) (hpad6 : pad6.length = 6) :
    (IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
      KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
      IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
      PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
      KemKeyPairOwn mBlock (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
      ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
      OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
      ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
    RecipientParamsOwn mBlock paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  dsimp only [RecipientParamsOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad6)
  exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl

theorem pqxdh_repack_box (mBlock : BitVec 64 → Nat → SepProp)
    (boxPtr bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : boxPtr.toNat + 16 ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hnz : bs.length ≠ 0) :
    (ptsToU64 boxPtr dq bufPtr ∗
      ptsToU64 (boxPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗
      (if dq = .full then mBlock bufPtr bs.length else emp)) ⊢
    RustBoxSliceOwn mBlock boxPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hnz, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨h16, hlt, hne, hbnd⟩ (by sep_perm)

theorem pqxdh_repack_kem (mBlock : BitVec 64 → Nat → SepProp)
    (kemPtr : BitVec 64) (dq : Dfrac) (kpkPub kpkSec : List (BitVec 8))
    (h32 : kemPtr.toNat + 32 ≤ 2 ^ 64) (hpub : kpkPub.length = 1568)
    (hsec : kpkSec.length = 3168) :
    (RustBoxSliceOwn mBlock kemPtr dq kpkPub ∗
      RustBoxSliceOwn mBlock (kemPtr + 16#64) dq kpkSec) ⊢
    KemKeyPairOwn mBlock kemPtr dq kpkPub kpkSec := by
  dsimp only [KemKeyPairOwn]
  exact pure_sepConj_intro_left ⟨h32, hpub, hsec⟩ Entails.rfl

theorem pqxdh_b67_split_prk (base : BitVec 64) (prk : List (BitVec 8)) (hprkLen : prk.length = 32) :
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

theorem pqxdh_b67_repack_hmac (F : ShaCompress) (base : BitVec 64)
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

theorem pqxdh_b67_forget_frame (base secBuf : BitVec 64) (secCap : Nat)
    (secPre secrets hmBs hmBs2 okm : List (BitVec 8)) (P : SepProp)
    (hsecCap : secCap = 192 ∨ secCap = 160)
    (hsecLenLe : secPre.length + 32 ≤ secCap) (hsecretsLen : secrets.length = secPre.length + 32) :
    (ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 3200#64) 96 ∗
      (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full (BitVec.ofNat 64 secCap) ∗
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
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (secCap - (secPre.length + 32)) ∗
        P)) ⊢
      |==> (ptsToUninit base 4864 ∗ ptsToUninit secBuf secCap ∗ P) := by
  have hsecForget : (ptsTo secBuf .full secrets ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (secCap - (secPre.length + 32))) ⊢
      |==> ptsToUninit secBuf secCap := by
    have hf := forget_ptsTo secBuf secrets (secPre.length + 32) (by omega)
    refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hm := uninit_merge secBuf (secPre.length + 32) (secCap - (secPre.length + 32))
      (by rcases hsecCap with hc | hc <;> omega)
    rwa [show (secPre.length + 32) + (secCap - (secPre.length + 32)) = secCap by omega] at hm
  have habHdrForget : (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full (BitVec.ofNat 64 secCap) ∗
      ptsToU64 (base + 16#64) .full secBuf ∗
      ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 secPre.length)) ⊢ |==> ptsToUninit base 32 := by
    have f1 := forget_dh_sret24 (base + 8#64) (BitVec.ofNat 64 secCap) secBuf (BitVec.ofNat 64 secPre.length)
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
    _ ⊢ (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full (BitVec.ofNat 64 secCap) ∗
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
          ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (secCap - (secPre.length + 32))) ∗
        (ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 208#64) 2992 ∗
          ptsToUninit (base + 3200#64) 96 ∗ ptsToUninit (base + 3344#64) 1424 ∗ P)) ?_
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair habHdrForget
    (ProofLib.Arm64.V5.bupd_pair h128Forget
      (ProofLib.Arm64.V5.bupd_pair h3296Forget
        (ProofLib.Arm64.V5.bupd_pair h4768Forget
          (ProofLib.Arm64.V5.bupd_pair hsecForget (bupd_intro _)))))) (bupd_mono ?_)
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

/-! ## 4. `PqxdhV5MutEnv`, `MidProg.empty` Bridge & Unified `pqxdh_v5_lift_accept_ok` -/

/-- Bridges `wpFnTerm` over `progArch arm64V4Arch .erased MidProg.empty ext` to
`wpFnTerm arm64V4Arch .erased (machEnvCtx ...)` given `Arm64ExtSound`. -/
theorem wpFnTerm_arm64_of_progArch_empty
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat}
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (args : List Val) :
    wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } fn ab post tailPost (fun o _ => onExit o) args ⊢
    wpFnTerm arm64V4Arch .erased (machEnvCtx onExit ctx ext stackOf .sysv) { tlsBase := tp }
      fn ab post tailPost (fun o _ => onExit o) args :=
  wpFnTerm_midArch_to_env arm64V4Arch .erased
    (wpProgCall arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
    ext (machEnvCtx onExit ctx ext stackOf .sysv) { tlsBase := tp } fn ab post tailPost
    (fun o _ => onExit o) rfl
    (fun sym cc spec hSpec vs =>
      Entails.trans (hSpec vs) (prog_link_sound (arm64ProgLinked_empty hExt) sym cc vs (spec.post vs)))
    (fun _ _ _ h => h) args

/-- Context-minimal V5 block-proof environment for `<Pqxdh as Handshake>::accept` mutants,
parameterized by arbitrary `acceptRes` and `secCap ∈ {192, 160}` with zero
`ProtocolPlacementCore` / `Protocol*Ctx` dependencies. -/
structure PqxdhV5MutEnv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (acceptRes :
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))) where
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
  secCap : Nat
  hsecCap : secCap = 192 ∨ secCap = 160
  retPost : List Val → SepProp
  extra : SepProp
  hSymAddr : ext.symAddr = pqxdhMutSymAddr pl
  hExtCalls : ∀ {sym cc spec}, (pqxdhMutExt pl F kyberDecaps m).calls sym cc spec → ext.calls sym cc spec
  hab_bnd : (ab 0).toNat + 4864 ≤ Arm64.USER_VA_LIMIT
  hab_mod16 : (ab 0).toNat % 16 = 0
  hsretAl : sretPtr.toNat % 8 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hpa0 : pqxdhAcceptPhysNeed ≤ physAvail
  hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail
  hErrPost : ∀ (err : SignalProtocolError) (pa sa : Nat),
    acceptRes = .error err →
    physAvail - pqxdhAcceptPhysNeed ≤ pa →
    slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
    (RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
      m.Heap pa sa ∗ extra) ⊢ retPost []
  hOkPost : ∀ (sec : List (BitVec 8)) (pa sa : Nat),
    acceptRes = .ok (pqxdhDeriveKeys F sec) →
    physAvail - pqxdhAcceptPhysNeed ≤ pa →
    slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
    (PqxdhAcceptResultOwn m.Block sretPtr .full (.ok (pqxdhDeriveKeys F sec)) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa) ⊢ retPost []

section MutEnvHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
  {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}

/-- `MidBlockCtx` over `MidProg.empty` for any `fn : V4Fn` (defaulting to `pqxdhAccept_l2`).
Because `prog := MidProg.empty` is independent of `fn`, `V5Patch.wpBlockTerm_map_fn` transfers
directly between `e.mc` and `e.mc fn'`. -/
abbrev PqxdhV5MutEnv.mc
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) (fn : V4Fn := pqxdhAccept_l2) :
    MidBlockCtx arm64V4Arch .erased where
  prog := MidProg.empty
  ext := e.ext
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := fn
  ab := e.ab
  post := fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] e.ab ∗ e.retPost rs)
  tailPost := fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] e.ab ∗ e.retPost rs)

theorem PqxdhV5MutEnv.ab0_bnd
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (off len : Nat) (h : off + len ≤ 4864) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 := e.hab_bnd; dsimp only [Arm64.USER_VA_LIMIT] at h1; bv_omega

abbrev PqxdhV5MutEnv.paramsAndCt
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) : SepProp :=
  RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP e.ourIk e.ourIdSk e.ourSpkKp e.theirIk
    e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
  RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs

abbrev PqxdhV5MutEnv.stackLive
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (secBuf len : BitVec 64) : SepProp :=
  ptsToUninit (e.ab 0) 8 ∗
  ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
  ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
  ptsToU64 (e.ab 0 + 24#64) .full len ∗
  ptsToUninit (e.ab 0 + 32#64) 4832

abbrev PqxdhV5MutEnv.dh1
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) : List (BitVec 8) :=
  (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList

abbrev PqxdhV5MutEnv.dh2
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) : List (BitVec 8) :=
  (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList

abbrev PqxdhV5MutEnv.dh3
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) : List (BitVec 8) :=
  (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList

abbrev PqxdhV5MutEnv.ctErrOk
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) : Prop :=
  ∀ err,
    (match e.ctBs with
     | [] => Except.error SignalProtocolError.noKeyTypeIdentifier
     | b0 :: _ =>
       if b0 != 8#8 then Except.error (.badKeyType b0)
       else if e.ctBs.length != 1569 then Except.error (.badKeyLength e.ctBs.length)
       else Except.ok ()) = Except.error err →
    acceptRes = .error err

end MutEnvHelpers

/-- Unified top-level ProofLib V5 ABI bridge for ANY `<Pqxdh as Handshake>::accept` mutant
(`Bug02`, `Bug03`, `Bug31`, `SmallSubgroup`) with 4944 B frame and `[4864]` alloca layout.
Materializes `sretPtr` (`104` B) up front and lifts `wpFnTerm` over `MidProg.empty` directly
to `AbiCallOk` on `pqxdhAcceptSpecOf`. -/
theorem pqxdh_v5_lift_accept_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (entry : BitVec 64) (fn : V4Fn) (ext : Arm64EnvCtx) (stackOf : SymId → Nat)
    (cc : CallConv Arm64Loc) (abPred : (AllocaId → BitVec 64) → Prop)
    (preOk : Bool)
    (acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx
      (machEnvCtx onExit ctx ext stackOf .sysv) cc (4944 + pqxdhAcceptSubStack m) .sysv abPred fn)
    (hAllocas : fn.allocas = [{ size := 4864, align := 16 }])
    (hAbMod16 : ∀ ab, abPred ab → (ab 0).toNat % 16 = 0)
    (hCcArgLocs : cc.argLocs = [.x 8, .x 0])
    (hCcRetLocs : cc.retLocs = [])
    (hBody : ∀ (sretBs : List (BitVec 8)) (ab : AllocaId → BitVec 64),
      sretBs.length = 104 →
      (ab 0).toNat + 4864 ≤ Arm64.USER_VA_LIMIT →
      (ab 0).toNat % 16 = 0 →
      sretPtr.toNat % 8 = 0 →
      sretPtr.toNat + 104 ≤ 2 ^ 64 →
      (preOk = true → Kyber1024DecapsTerminates kpkSec) →
      pqxdhAcceptPhysNeed ≤ physAvail →
      pqxdhAcceptSlotsNeed ≤ slotsAvail →
      let retPost : List Val → SepProp := fun rs =>
        matchGprList 0 rs fun _ =>
          ∃ₛ (pa sa : Nat),
            ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa⌝ ∗
            PqxdhAcceptResultOwn m.Block sretPtr .full acceptRes ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap pa sa
      (ctx ∗ ptsToUninit (ab 0) 4864 ∗ ptsTo sretPtr .full sretBs ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail) ⊢
      wpFnTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } fn ab
        (fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] ab ∗ retPost rs))
        (fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] ab ∗ retPost rs))
        (fun o _ => onExit o) [Val.int .w64 sretPtr, Val.int .w64 paramsPtr]) :
    AbiCallOk onExit entry ctx
      (pqxdhAcceptSpecOf preOk acceptRes m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  let postInner : SepProp :=
    ∃ₛ (pa sa : Nat),
      ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa ∧ slotsAvail - pqxdhAcceptSlotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn m.Block sretPtr .full acceptRes ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [pqxdhAcceptSpecOf]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (preOk = true → Kyber1024DecapsTerminates kpkSec) ∧
      pqxdhAcceptPhysNeed ≤ physAvail ∧ pqxdhAcceptSlotsNeed ≤ slotsAvail⌝ ∗
      (ptsToUninit sretPtr 104 ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap physAvail slotsAvail))) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0, hsretAl, hsret104, hterm_imp, hpa0, hsa0⟩ => ?_
  refine Reaches.materialize_uninit sretPtr 104 fun sretBs hsretBs => ?_
  let v4Spec : V4CallSpec SepProp :=
    mkV4SretFirstSpec 0 1
      (fun sret xs => match xs with
        | [par] =>
          ⌜sret = sretPtr ∧ par = paramsPtr⌝ ∗
          ctx ∗ ptsTo sretPtr .full sretBs ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          m.Heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun _ _ => postInner)
  have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWith (spec := v4Spec) hLower fun args ab hAb => by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w0 _ =>
        cases w0 <;> (dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim)
      | v128 _ | bool _ =>
        dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
        exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | v128 _ | bool _ =>
        dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
        exact pure_sepConj_elim_left False.elim
      | int w0 a8 =>
        cases w0 with
        | w8 | w16 | w32 =>
          dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
          exact pure_sepConj_elim_left False.elim
        | w64 =>
          cases v1 with
          | v128 _ | bool _ =>
            dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim
          | int w1 a0 =>
            cases w1 with
            | w8 | w16 | w32 =>
              dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
              exact pure_sepConj_elim_left False.elim
            | w64 =>
              dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨ha8, ha0⟩ => ?_
              rw [ha8, ha0]
              rw [hAllocas]
              dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
              refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 4864 ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ (AtomSep.assert_pure_left (AtomSep.ptsToUninit_va_bound (by omega)))) ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hab_bnd => ?_
              have hStep := hBody sretBs ab hsretBs hab_bnd (hAbMod16 ab hAb) hsretAl hsret104 hterm_imp hpa0 hsa0
              refine Entails.trans (by sep_cancel :
                _ ⊢ ctx ∗ ptsToUninit (ab 0) 4864 ∗ ptsTo sretPtr .full sretBs ∗
                  RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
                  RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail) ?_
              refine Entails.trans hStep ?_
              have hBr := wpFnTerm_arm64_of_progArch_empty (tp := 0#64) hExt (fn := fn) (ab := ab)
                (post := fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] ab ∗
                  matchGprList 0 rs fun _ => postInner))
                (tailPost := fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] ab ∗
                  matchGprList 0 rs fun _ => postInner))
                [Val.int .w64 sretPtr, Val.int .w64 paramsPtr]
              refine Entails.trans hBr ?_
              rw [midAllocaRes_arm64_eq]
              dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
              exact Entails.rfl
    · cases v0 with
      | v128 _ | bool _ =>
        dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
        exact pure_sepConj_elim_left False.elim
      | int w0 _ =>
        cases w0 with
        | w8 | w16 | w32 =>
          dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
          exact pure_sepConj_elim_left False.elim
        | w64 =>
          cases v1 with
          | v128 _ | bool _ =>
            dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim
          | int w1 _ =>
            cases w1 <;> (dsimp only [v4Spec, mkV4SretFirstSpec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim)
  rw [AbiCallOk.def_iff] at hAbi
  have hReach := hAbi rb cap hsp hcap
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvArgs,
    ProofLib.Arm64.V4.readCallConvRets] at hReach
  rw [hCcArgLocs, hCcRetLocs] at hReach
  dsimp only [List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, v4Spec, mkV4SretFirstSpec,
    mkV4GprSpec, matchGprList] at hReach
  refine Reaches.mono_pre ?_ hReach
  refine Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl :
    (ptsTo sretPtr .full sretBs ∗ (ctx ∗ _)) ⊢ (ptsTo sretPtr .full sretBs ∗ ((ctx ∗ ctx) ∗ _))) ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
  sep_perm

/-! ## 5. Shared V5 Tail Block Lemmas (`B6`, `B15`, `B32`, `B37..B45`, `B56..B59`, `B67`) -/

private theorem pqxdh_symAddr_eval {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} (hSym : ext.symAddr = pqxdhMutSymAddr pl) (s : SymId) :
    (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext s =
      pqxdhMutSymAddr pl s :=
  congrFun hSym s

private theorem pqxdh_b56_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 56 false = true := by decide +kernel
private theorem pqxdh_b58_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 58 false = true := by decide +kernel
private theorem pqxdh_b6_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 6 false = true := by decide +kernel

private theorem pqxdh_post_of_uninit_bupd
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ e.retPost []) ⊢ (e.mc).post [] := by
  dsimp only [PqxdhV5MutEnv.mc]
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [midAllocaRes_arm64_eq]
  dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
  exact sepConj_mono_left _ (pure_sepConj_intro_left
    (by have := e.hab_bnd; dsimp only [Arm64.USER_VA_LIMIT] at this; omega) (by sep_perm))

section V5TailBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
  {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}

/-- `B59`: return after alloca reclamation (accepting `|==> ptsToUninit (ab 0) 4864`). -/
theorem pqxdh_v5_b59_ret_bupd (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ e.retPost []) ⊢ (e.mc).wpBlk 59 [] := by
  prog_steps_block
  exact pqxdh_post_of_uninit_bupd e

/-- `B59`: return when `ab 0` is already uninitialized. -/
theorem pqxdh_v5_b59_ret (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes) :
    (ptsToUninit (e.ab 0) 4864 ∗ e.retPost []) ⊢ (e.mc).wpBlk 59 [] :=
  Entails.trans (sepConj_mono_left _ (bupd_intro _)) (pqxdh_v5_b59_ret_bupd e)

/-- `B58`: deallocate `secBuf` (`e.secCap` B) and jump to `B59`. -/
theorem pqxdh_v5_b58_dealloc_ret (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (secBuf : BitVec 64) (pa sa : Nat)
    (hsecNe : secBuf ≠ 0#64) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗
      m.Heap pa sa ∗ (m.Heap pa sa -∗ e.retPost [])) ⊢
    (e.mc).wpBlk 58 [Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 e.secCap)] := by
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m secBuf e.secCap pa sa)) => _
  prog_steps_block
  refine Entails.trans ?_ (pqxdh_post_of_uninit_bupd e)
  refine Entails.trans (by sep_perm :
    _ ⊢ (|==> ptsToUninit (e.ab 0) 4864) ∗ ((m.Heap pa sa -∗ e.retPost []) ∗ m.Heap pa sa)) ?_
  exact sepConj_mono_right _ (sepImp_elim Entails.rfl)

/-- `B57`: load `secBuf` from `ab 0 + 16`, forget stack slots, and jump to `B58`. -/
theorem pqxdh_v5_b57_dealloc_ret (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (secBuf len : BitVec 64) (pa sa : Nat)
    (hsecNe : secBuf ≠ 0#64) :
    (e.stackLive secBuf len ∗ ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗
      m.Heap pa sa ∗ (m.Heap pa sa -∗ e.retPost [])) ⊢
    (e.mc).wpBlk 57 [Val.int .w64 (BitVec.ofNat 64 e.secCap)] := by
  dsimp only [PqxdhV5MutEnv.stackLive]
  prog_steps_block
  refine Entails.trans ?_ (pqxdh_v5_b58_dealloc_ret e secBuf pa sa hsecNe)
  have h1 : (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full len ∗
      ptsToUninit (e.ab 0 + 32#64) 4832) ⊢ |==> ptsToUninit (e.ab 0) 4864 := by
    have ha := ProofLib.Arm64.V5.bupd_pair
      (AtomSep.ptsToU64_to_uninit (e.ab 0 + 8#64) (BitVec.ofNat 64 e.secCap))
      (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU64_to_uninit (e.ab 0 + 16#64) secBuf)
        (AtomSep.ptsToU64_to_uninit (e.ab 0 + 24#64) len))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
            (ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full len)) ∗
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
    _ ⊢ (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full len ∗
          ptsToUninit (e.ab 0 + 32#64) 4832) ∗
        (ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗
          (m.Heap pa sa -∗ e.retPost []))) ?_
  exact sepConj_mono_left _ h1

/-- `B56`: write copy-tag `SignalProtocolError` into `sretPtr`, then jump to `B57`. -/
theorem pqxdh_v5_b56_ct_err (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf len w1 w0 : BitVec 64) (tag : Nat) (err : SignalProtocolError) (pa sa : Nat)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa) (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa)
    (hsecNe : secBuf ≠ 0#64)
    (hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (heval : acceptRes = .error err) :
    (e.stackLive secBuf len ∗ ptsTo e.sretPtr .full sretBs ∗
      ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc).wpBlk 56 [Val.int .w64 w1, Val.int .w64 e.sretPtr, Val.int .w64 w0] := by
  dsimp only [PqxdhV5MutEnv.stackLive]
  have hsp := ptsTo_sret_split_b56 e.sretPtr sretBs hsretBs
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsp)) ?_
  prog_steps_block
  have hcapNz : (BitVec.ofNat 64 e.secCap == 0#64) = false := by
    rcases e.hsecCap with hc | hc <;> rw [hc] <;> decide +kernel
  simp only [hcapNz, Bool.false_eq_true, ite_false]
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
  refine Entails.trans ?_ (pqxdh_v5_b57_dealloc_ret e secBuf len pa sa hsecNe)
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
    exact Entails.trans (by dsimp only [PqxdhV5MutEnv.paramsAndCt]; sep_perm) (e.hErrPost err pa sa heval hpa hsa)
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine Entails.trans (by
    dsimp only [PqxdhV5MutEnv.stackLive, ptsToU32, ptsToU64]
    sep_perm :
    _ ⊢ e.stackLive secBuf len ∗ ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗
      (e.paramsAndCt ∗ e.extra ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (e.sretPtr + 8#64) .full w0 ∗ ptsToU64 (e.sretPtr + 16#64) .full w1 ∗
          ptsToU64 (e.sretPtr + 24#64) .full 1568#64 ∗ ptsTo (e.sretPtr + 32#64) .full mid24 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hres)) hwand))))

/-- `B15`: DH1/DH2/DH3 failure (`low byte = 3`) -> `B19 → B24 → B57`. -/
theorem pqxdh_v5_b15_dh_err (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf len w1 w2 : BitVec 64) (pa sa : Nat)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa) (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa)
    (hsecNe : secBuf ≠ 0#64)
    (hw2 : BitVec.truncate 32 w2 &&& 255#32 = 3#32)
    (heval : acceptRes = .error .invalidKeyAgreement) :
    (e.stackLive secBuf len ∗ ptsTo e.sretPtr .full sretBs ∗
      ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc).wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2] := by
  dsimp only [PqxdhV5MutEnv.stackLive]
  have hsp := ptsTo_sret_split_dh e.sretPtr sretBs hsretBs
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsp)) ?_
  prog_steps_block
  simp only [hw2, show ((1#32 : BitVec 32).slt 3#32) = true by decide +kernel, ite_true]
  prog_steps_block
  prog_steps_block
  have hcapNz : (BitVec.ofNat 64 e.secCap != 0#64) = true := by
    rcases e.hsecCap with hc | hc <;> rw [hc] <;> decide +kernel
  rw [hcapNz, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  set pad4 := (sretBs.drop 4).take 4
  set mid32 := (sretBs.drop 24).take 32
  set tail48 := sretBs.drop 56
  have hpad4 : pad4.length = 4 := by simp [pad4, hsretBs]
  have hmid32 : mid32.length = 32 := by simp [mid32, hsretBs]
  have htail48 : tail48.length = 48 := by simp [tail48, hsretBs]
  have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10 (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48
    .invalidKeyAgreement e.hsret104 hpad4 hmid32 htail48 rfl (by decide +kernel) (fun _ h => h) (by omega)
  refine Entails.trans ?_ (pqxdh_v5_b57_dealloc_ret e secBuf len pa sa hsecNe)
  have hwand : (e.paramsAndCt ∗ e.extra ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement)) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro
    exact Entails.trans (by dsimp only [PqxdhV5MutEnv.paramsAndCt]; sep_perm)
      (e.hErrPost .invalidKeyAgreement pa sa heval hpa hsa)
  dsimp only [ProofLib.V4.Val.encodeLE]
  have htagEq : (9223372036854775818#64 : BitVec 64) = speTagBaseWord + 10#64 := by decide +kernel
  refine Entails.trans (by
    dsimp only [PqxdhV5MutEnv.stackLive, ptsToU32, ptsToU64]
    rw [htagEq]
    sep_perm :
    _ ⊢ e.stackLive secBuf len ∗ ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗
      (e.paramsAndCt ∗ e.extra ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 10#64) ∗
          ptsToU64 (e.sretPtr + 16#64) .full 0#64 ∗
          ptsTo (e.sretPtr + 24#64) .full mid32 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpack)) hwand))))

/-- `B32`: DH4 failure (`low byte = 3`) -> `B49 → B53 → B54 → B57`. -/
theorem pqxdh_v5_b32_dh4_err (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf len w1 w2 : BitVec 64) (pa sa : Nat)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa) (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa)
    (hsecNe : secBuf ≠ 0#64)
    (hw2 : BitVec.truncate 32 w2 &&& 255#32 = 3#32)
    (heval : acceptRes = .error .invalidKeyAgreement) :
    (e.stackLive secBuf len ∗ ptsTo e.sretPtr .full sretBs ∗
      ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc).wpBlk 32 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2] := by
  dsimp only [PqxdhV5MutEnv.stackLive]
  have hsp := ptsTo_sret_split_dh e.sretPtr sretBs hsretBs
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hsp)) ?_
  prog_steps_block
  simp only [hw2, show ((1#32 : BitVec 32).slt 3#32) = true by decide +kernel, ite_true]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  have hcapNz : (BitVec.ofNat 64 e.secCap != 0#64) = true := by
    rcases e.hsecCap with hc | hc <;> rw [hc] <;> decide +kernel
  rw [hcapNz, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  set pad4 := (sretBs.drop 4).take 4
  set mid32 := (sretBs.drop 24).take 32
  set tail48 := sretBs.drop 56
  have hpad4 : pad4.length = 4 := by simp [pad4, hsretBs]
  have hmid32 : mid32.length = 32 := by simp [mid32, hsretBs]
  have htail48 : tail48.length = 48 := by simp [tail48, hsretBs]
  have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10 (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48
    .invalidKeyAgreement e.hsret104 hpad4 hmid32 htail48 rfl (by decide +kernel) (fun _ h => h) (by omega)
  refine Entails.trans ?_ (pqxdh_v5_b57_dealloc_ret e secBuf len pa sa hsecNe)
  have hwand : (e.paramsAndCt ∗ e.extra ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement)) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro
    exact Entails.trans (by dsimp only [PqxdhV5MutEnv.paramsAndCt]; sep_perm)
      (e.hErrPost .invalidKeyAgreement pa sa heval hpa hsa)
  dsimp only [ProofLib.V4.Val.encodeLE]
  have htagEq : (9223372036854775818#64 : BitVec 64) = speTagBaseWord + 10#64 := by decide +kernel
  refine Entails.trans (by
    dsimp only [PqxdhV5MutEnv.stackLive, ptsToU32, ptsToU64]
    rw [htagEq]
    sep_perm :
    _ ⊢ e.stackLive secBuf len ∗ ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗
      (e.paramsAndCt ∗ e.extra ∗
        (ptsToU32 e.sretPtr .full 1#32 ∗ ptsTo (e.sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 10#64) ∗
          ptsToU64 (e.sretPtr + 16#64) .full 0#64 ∗
          ptsTo (e.sretPtr + 24#64) .full mid32 ∗
          ptsTo (e.sretPtr + 56#64) .full tail48))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpack)) hwand))))

/-- `B6 → B7 → B59`: non-canonical key error (`InvalidMessage(.preKey, .decryptionFailed)`). -/
theorem pqxdh_v5_b6_not_canon (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (heval : acceptRes = .error (.invalidMessage .preKey .decryptionFailed)) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded
        (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0))) ⊢
    (e.mc).wpBlk 6 [Val.int .w64 e.sretPtr] := by
  have hmc28 := malloc28_le_pqxdhAcceptNeed
  have hpa28 : mallocPhysCost 28 ≤ e.physAvail := Nat.le_trans hmc28.1 e.hpa0
  have hsa28 : mallocSlotsCost 28 ≤ e.slotsAvail := Nat.le_trans hmc28.2 e.hsa0
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_noAllocShim pl F kyberDecaps m)) => _
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_rdlAlloc pl F kyberDecaps m e.physAvail e.slotsAvail)) => strBuf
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
  rw [pqxdh_symAddr_eval e.hSymAddr 6]; simp only [pqxdhMutSymAddr]
  prog_steps_block
  rw [pqxdh_symAddr_eval e.hSymAddr 7]; simp only [pqxdhMutSymAddr]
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
      (A := progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o)) ..).elim_bupd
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
  refine Entails.trans ?_ (pqxdh_v5_b59_ret e)
  have hpaLeft : e.physAvail - pqxdhAcceptPhysNeed ≤ e.physAvail - mallocPhysCost 28 := by
    have := e.hpa0; omega
  have hsaLeft : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ e.slotsAvail - mallocSlotsCost 28 := by
    have := e.hsa0; omega
  have hret := e.hErrPost (.invalidMessage .preKey .decryptionFailed)
    (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28) heval hpaLeft hsaLeft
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
    dsimp only [PqxdhV5MutEnv.paramsAndCt]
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

/-! ### Stage 5b: `B41..B45 → B67 → B58 → B59` (ML-KEM decaps, `ss` append, HKDF extract/expand) -/

private def padEnv : Nat → (Nat → Val) → List Val → List Val
  | 0, _, tl => tl
  | n + 1, f, tl => f n :: padEnv n f tl

private theorem padEnv_congr (n : Nat) (f g : Nat → Val) (tl : List Val)
    (h : ∀ i < n, f i = g i) : padEnv n f tl = padEnv n g tl := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [padEnv, h n (Nat.lt_succ_self n)]
    exact congrArg _ (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))

private theorem list_eq_padEnv (xs tl : List Val) :
    xs ++ tl = padEnv xs.length (fun i => xs.getD (xs.length - 1 - i) (.int .w64 0#64)) tl := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, padEnv, Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
    congr 1; rw [ih]
    refine padEnv_congr xs.length _ _ tl fun i hi => ?_
    have hpos : xs.length - i = (xs.length - 1 - i) + 1 := by omega
    rw [hpos, List.getD_cons_succ]

private theorem list_eq_padEnv_take_drop (n : Nat) (env : List Val) (h : n ≤ env.length) :
    env = padEnv n (fun i => (env.take n).getD (n - 1 - i) (.int .w64 0#64)) (env.drop n) := by
  have hlen : (env.take n).length = n := by simp [List.length_take, Nat.min_eq_left h]
  conv_lhs => rw [← List.take_append_drop n env]
  rw [list_eq_padEnv, hlen]

private theorem arm64_wpOps_append {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {ops1 ops2 : List Op} {env : List Val} {k : List Val → SepProp} :
    wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (ops1 ++ ops2) env k =
    wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops1 env
      (fun env' => wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) ops2 env' k) :=
  ProofLib.V4.wpOps_append _ _ _ _ _ _ _ _ _ _

private theorem arm64_wpOps_padEnv {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre : SepProp} (n : Nat) (h : n ≤ env.length)
    (hwp : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops
      (padEnv n (fun i => (env.take n).getD (n - 1 - i) (.int .w64 0#64)) (env.drop n)) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) ops env k := by
  rwa [list_eq_padEnv_take_drop n env h]

private theorem b67_decode_zero128 :
    Val.as128 (Val.decodeLE ProofLib.V4.MemW.w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (leBytes128 0#128)))) = 0#128 := by
  decide +kernel

private def pqxdhB67_tailOps : List Op := [
  .pure (.const128 0#128) [], .pure (.allocaAddr 0 32) [], .store .w128 0 1,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 3,
  .pure (.allocaAddr 0 64) [], .store .w128 0 4,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 6,
  .pure (.allocaAddr 0 32) [], .load .w128 0,
  .pure (.allocaAddr 0 48) [], .load .w128 0,
  .pure (.allocaAddr 0 64) [], .load .w128 0,
  .pure (.allocaAddr 0 80) [], .load .w128 0,
  .pure (.const .w64 3216#64) [], .pure (.bin .add .w64) [99, 0], .store .w128 0 2,
  .pure (.const .w64 3200#64) [], .pure (.bin .add .w64) [101, 0], .store .w128 0 6,
  .pure (.const .w64 3184#64) [], .pure (.bin .add .w64) [103, 0], .store .w128 0 10,
  .pure (.const .w64 3168#64) [], .pure (.bin .add .w64) [105, 0], .store .w128 0 14,
  .pure (.const .w64 100#64) [], .pure (.bin .add .w64) [110, 0],
  .pure (.const .w32 0#32) [], .store .w32 1 0,
  .pure (.const .w64 4768#64) [], .pure (.bin .add .w64) [110, 0], .load .w128 0,
  .pure (.const .w64 4784#64) [], .pure (.bin .add .w64) [113, 0], .load .w128 0,
  .pure (.const .w64 4800#64) [], .pure (.bin .add .w64) [116, 0], .load .w128 0,
  .pure (.const .w64 4752#64) [], .pure (.bin .add .w64) [119, 0], .load .w128 0,
  .pure (.const .w64 4736#64) [], .pure (.bin .add .w64) [122, 0], .load .w128 0,
  .pure (.const .w32 0#32) [], .store .w32 128 0,
  .pure (.allocaAddr 0 64) [], .store .w128 0 14,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 13,
  .pure (.const .w64 4816#64) [], .pure (.bin .add .w64) [129, 0], .load .w128 0
]

private def pqxdhB67_midOps : List Op := [
  .pure (.const .w64 112#64) [], .pure (.bin .add .w64) [26, 0], .load .w128 0,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0,
  .pure (.symAddr 14 0) [], .pure (.allocaAddr 0 3200) [],
  .pure (.const .w32 46#32) [], .pure (.const .w64 46#64) [],
  .pure (.allocaAddr 0 3200) [], .pure (.allocaAddr 0 32) [],
  .pure (.const .w64 96#64) [], .pure (.bin .sub .w64) [39, 0],
  .pure (.const .w64 3248#64) [], .pure (.bin .add .w64) [40, 0], .store .w128 0 13,
  .pure (.const .w64 144#64) [], .pure (.bin .add .w64) [42, 0], .load .w128 0,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0,
  .pure (.const .w64 3264#64) [], .pure (.bin .add .w64) [48, 0], .store .w128 0 18,
  .pure (.const .w32 96#32) [], .pure (.const .w64 96#64) [],
  .pure (.const .w64 64#64) [], .pure (.bin .add .w64) [19, 0],
  .pure (.allocaAddr 0 32) [], .store .w64 0 22,
  .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 0 21,
  .pure (.const .w64 3280#64) [], .pure (.bin .add .w64) [57, 0], .store .w128 0 14,
  .pure (.allocaAddr 0 80) [], .load .w128 0,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0,
  .pure (.const .w64 3296#64) [], .pure (.bin .add .w64) [64, 0], .store .w128 0 18,
  .pure (.allocaAddr 0 64) [], .load .w128 0,
  .pure (.const .w64 3184#64) [], .pure (.bin .add .w64) [68, 0], .store .w128 0 9,
  .pure (.const .w64 3200#64) [], .pure (.bin .add .w64) [70, 0], .store .w128 0 8,
  .pure (.allocaAddr 0 112) [], .load .w128 0,
  .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0,
  .pure (.const .w64 3168#64) [], .pure (.bin .add .w64) [77, 0], .store .w128 0 11,
  .pure (.const .w64 3216#64) [], .pure (.bin .add .w64) [79, 0], .store .w128 0 7,
  .pure (.const .w64 3232#64) [], .pure (.bin .add .w64) [81, 0], .store .w128 0 6,
  .call 15 10 [46, 45, 43, 31]
]

private theorem pqxdh_v5_b44_to_ret (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (secBuf : BitVec 64) (secrets okm : List (BitVec 8)) (pa sa : Nat)
    (w32 w48 w96 w112 : BitVec 128) (z0 z1 z2 z3 z4 z5 : BitVec 128)
    (sr0 sr1 sr2 sr3 sr4 sr5 : BitVec 128) (Frame : SepProp)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hsecNe : secBuf ≠ 0#64)
    (hFrameForget : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗ Frame) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ e.paramsAndCt))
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
      m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ Frame) ⊢
    (e.mc).wpBlk 44
      [Val.int .w64 e.sretPtr, Val.int .w64 (BitVec.ofNat 64 e.secCap),
        Val.int .w64 (e.ab 0 + 32#64), Val.int .w64 secBuf,
        Val.v128 (word128OfBytesLE (okm.take 32) 16), Val.v128 (word128OfBytesLE (okm.take 32) 0),
        Val.v128 (word128OfBytesLE ((okm.drop 64).take 32) 16), Val.v128 (word128OfBytesLE ((okm.drop 64).take 32) 0)] := by
  prog_steps_block
  have hcapNz : (BitVec.ofNat 64 e.secCap == 0#64) = false := by
    rcases e.hsecCap with hc | hc <;> rw [hc] <;> decide +kernel
  simp only [hcapNz, Bool.false_eq_true, ite_false]
  prog_steps_block
  have hpackOk := pack_sret_ok m.Block e.sretPtr F secrets okm hokmEq e.hsret104
  have hAbs58 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
    (A := arm64V4Arch) (P := MidProg.empty) (ext := e.ext) (cfg := { tlsBase := 0#64 })
    (fn := pqxdhAccept_l2) (ab := e.ab) (post := (e.mc).post) (tailPost := (e.mc).tailPost)
    (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 58)
    (args := [Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 e.secCap)]) pqxdh_b58_absorbs_bupd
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
        m.Block secBuf e.secCap ∗ m.Heap pa sa) ?_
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
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ e.paramsAndCt) := by
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hfA (ProofLib.Arm64.V5.bupd_pair hfB (bupd_intro Frame))) ?_
    exact AtomSep.bupd_bind hFrameForget
  refine Entails.trans (sepConj_mono hmergeF (sepConj_mono_left _ hpackOk)) ?_
  refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs58)
  refine Entails.trans ?_ (pqxdh_v5_b58_dealloc_ret e secBuf pa sa hsecNe)
  have hwand : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗ e.paramsAndCt) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro; exact Entails.trans (by sep_perm) hOkPost
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ m.Block secBuf e.secCap ∗ m.Heap pa sa ∗
      (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗ e.paramsAndCt)) ?_
  exact sepConj_mono (bupd_intro _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwand)))

set_option maxHeartbeats 400000 in
private theorem pqxdh_v5_b67_after_expand (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (secBuf : BitVec 64) (secPreLen : Nat)
    (secrets okm hmBs hmBs2 : List (BitVec 8)) (pa sa : Nat)
    (w32_0 w48_0 : BitVec 128) (Fhold : SepProp) (f : Nat → Val)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hsecNe : secBuf ≠ 0#64)
    (hFrameForget' : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
      (Fhold ∗
        ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)))) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ e.paramsAndCt))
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
      m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ Fhold) ⊢
    wpOps (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o)
      pqxdhB67_tailOps
      (padEnv 81 f
        [Val.int .w64 (BitVec.ofNat 64 secPreLen), Val.int .w64 secBuf, Val.int .w64 (e.ab 0 + 32#64),
         Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 (BitVec.ofNat 64 e.secCap), Val.int .w64 e.sretPtr])
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased e.ext 67
        (wpBlockTerm
          (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased e.ext { tlsBase := 0#64 } pqxdhAccept_l2 e.ab (e.mc).post (e.mc).tailPost (fun o _ => onExit o))
        (e.mc).post (e.mc).tailPost (Term.br 44 [134, 133, 131, 130, 10, 7, 0, 13]) env') := by
  dsimp only [pqxdhB67_tailOps, padEnv]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  rw [b67_decode_zero128]
  refine Entails.trans ?_ (pqxdh_v5_b44_to_ret e secBuf secrets okm pa sa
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
    hokmEq hsecNe hFrameForget' hOkPost)
  dsimp only [ptsToU32]; sep_perm

set_option maxHeartbeats 600000 in
private theorem pqxdh_v5_b67_mid (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPreLen : Nat) (secrets prk okm : List (BitVec 8)) (pa sa : Nat)
    (Frame : SepProp) (f : Nat → Val)
    (hprkLen : prk.length = 32)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hokmDef : okm = hkdfExpand F prk pqxdhInfoBytes 96)
    (hokmLen : okm.length = 96)
    (hsecNe : secBuf ≠ 0#64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExpand : e.ext.calls 15 10 (hkdfExpandV4Spec 10 F m.Heap (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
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
        |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ e.paramsAndCt))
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
      m.Block secBuf e.secCap ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      Frame) ⊢
    wpOps (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o)
      (pqxdhB67_midOps ++ pqxdhB67_tailOps)
      (padEnv 23 f
        [Val.int .w64 (BitVec.ofNat 64 secPreLen), Val.int .w64 secBuf, Val.int .w64 (e.ab 0 + 32#64),
         Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 (BitVec.ofNat 64 e.secCap), Val.int .w64 e.sretPtr])
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased e.ext 67
        (wpBlockTerm
          (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased e.ext { tlsBase := 0#64 } pqxdhAccept_l2 e.ab (e.mc).post (e.mc).tailPost (fun o _ => onExit o))
        (e.mc).post (e.mc).tailPost (Term.br 44 [134, 133, 131, 130, 10, 7, 0, 13]) env') := by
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
        ptsTo secBuf .full secrets ∗ m.Block secBuf e.secCap ∗ ptsTo e.sretPtr .full sretBs ∗
        m.Heap pa sa ∗ ptsTo ro362 .discarded pqxdhInfoBytes ∗ Frame) ∗ _) ?_
  generalize hFmid : (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
    ptsTo secBuf .full secrets ∗ m.Block secBuf e.secCap ∗ ptsTo e.sretPtr .full sretBs ∗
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
  rw [pqxdh_symAddr_eval e.hSymAddr 14]; simp only [pqxdhMutSymAddr]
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
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := MidProg.empty)
    (xs := [e.ab 0 + 3200#64, e.ab 0 + 32#64, e.ab 0 + 4768#64, 96#64])
    rfl hExpand rfl rfl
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
      ptsTo secBuf .full secrets ∗ m.Block secBuf e.secCap ∗ ptsTo e.sretPtr .full sretBs ∗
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
        (m.Block secBuf e.secCap ∗ m.Heap pa sa) ∗ _) ?_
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
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ e.paramsAndCt) := by
    rw [← hFhold, hhmBsDef, hhmBs2Def]
    refine Entails.trans ?_ (hFrameForget bufPad bufPad2); sep_perm
  apply arm64_wpOps_padEnv 81
  · simp
  dsimp only [List.drop]
  refine Entails.trans ?_ (pqxdh_v5_b67_after_expand e sretBs secBuf secPreLen secrets okm hmBs hmBs2 pa sa
    (word128OfBytesLE (leBytes64 ro362 ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) 0)
    (word128OfBytesLE (prk.drop 16) 0)
    Fhold _ hokmEq hsecNe hFrameForget' hOkPost)
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem pqxdh_v5_b67_core (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPre ss : List (BitVec 8)) (pa sa : Nat)
    (Frame : SepProp)
    (hsecPreLen : secPre.length = e.secCap - 64 ∨ secPre.length = e.secCap - 32)
    (hssLen : ss.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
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
        |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf e.secCap ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsToUninit (e.ab 0 + 32#64) 176 ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
      ptsToUninit (e.ab 0 + 4800#64) 16 ∗ ptsToUninit (e.ab 0 + 4816#64) 16 ∗
      ptsToUninit (e.ab 0 + 4832#64) 16 ∗ ptsToUninit (e.ab 0 + 4848#64) 16 ∗
      ptsTo secBuf .full (secPre ++ ss) ∗
      m.Block secBuf e.secCap ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      Frame) ⊢
    (e.mc).wpBlk 67
      [Val.int .w64 e.sretPtr, Val.int .w64 (BitVec.ofNat 64 e.secCap),
        Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 (e.ab 0 + 32#64),
        Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 secPre.length)] := by
  set secrets := secPre ++ ss
  set prk := hkdfExtractRawBytes F none secrets
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  have hsecLenLe : secPre.length + 32 ≤ e.secCap := by
    rcases e.hsecCap with hc | hc <;> rcases hsecPreLen with h | h <;> omega
  have hsecretsLen : secrets.length = secPre.length + 32 := by simp [secrets, hssLen]
  have hprkLen : prk.length = 32 := hkdfExtractRawBytes_length F none secrets
  have hprkEq : prk = hkdfExtract F none secrets := by
    have h1 := LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdfExtractRawBytes_eq_hkdfExtract F none (by simp) secrets
    rw [show prk = hkdfExtractRawBytes F none secrets from rfl, h1]; rfl
  have hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96 := by rw [← hprkEq]
  have hokmLen : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  have h_ab32_al4 : (e.ab 0 + 32#64).toNat % 4 = 0 := by
    have h16 := bv64_ab0_align16 (e.ab 0) 32 e.hab_bnd e.hab_mod16 rfl (by omega); omega
  have h_ab32_176 : (e.ab 0 + 32#64).toNat + 176 ≤ 2 ^ 64 := e.ab0_bnd 32 176 (by omega)
  have h_sec_bnd : secBuf.toNat + secrets.length ≤ 2 ^ 64 := by omega
  have h_sec_lt : secrets.length < 2 ^ 59 := by rcases e.hsecCap with hc | hc <;> omega
  have h_sec_len_bv : BitVec.ofNat 64 secPre.length + 32#64 = BitVec.ofNat 64 secrets.length := by
    rw [hsecretsLen]
    rcases e.hsecCap with hc | hc <;> rcases hsecPreLen with h | h <;> rw [hc] at h <;> rw [h] <;> decide +kernel
  prog_steps_block
  rename_i xUndef hxUndef
  obtain ⟨uUndef, rfl⟩ := val_eq_int_w64 hxUndef
  rw [h_sec_len_bv]
  refine Entails.trans (by dsimp only [HkdfSaltMem]; sep_perm :
    _ ⊢ HkdfSaltMem 0#64 .full none ∗ m.Heap pa sa ∗ _) ?_
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_hkdfExtract pl F kyberDecaps m
    (e.ab 0 + 32#64) 0#64 secBuf .full .full none secrets pa sa)) => _re
  dsimp only [PqxdhV5MutEnv.mc]
  apply arm64_wpOps_padEnv 23
  · simp
  dsimp only [List.drop]
  refine Entails.trans ?_ (pqxdh_v5_b67_mid e sretBs hsretBs secBuf secPre.length secrets prk okm pa sa Frame _
    hprkLen hokmEq rfl hokmLen hsecNe hro362Bnd
    (e.hExtCalls (pqxdhMutExt_calls_hkdfExpand pl F kyberDecaps m (e.ab 0 + 3200#64) (e.ab 0 + 32#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) (e.ab 0 + 4768#64)
      .full .full .discarded prk pqxdhInfoBytes 96 pa sa))
    hFrameForget hOkPost)
  simp only [bv64_add_add, BitVec.reduceAdd, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  sep_perm

/-- `B42 → B43 → B67 → B44 → B45 → B58 → B59`: append `ss` (32 B), HKDF extract/expand,
pack `sretPtr`, deallocate `secBuf` (`e.secCap` B), and return. -/
theorem pqxdh_v5_b42_to_ret (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf ssBuf : BitVec 64) (secPre ss : List (BitVec 8)) (pa sa : Nat)
    (hsecPreLen : secPre.length = e.secCap - 64 ∨ secPre.length = e.secCap - 32)
    (hssLen : ss.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hssNe : ssBuf ≠ 0#64) (_hssBnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
      ptsToUninit (e.ab 0 + 32#64) 4736 ∗
      ptsTo (e.ab 0 + 4768#64) .full ss ∗
      ptsToUninit (e.ab 0 + 4800#64) 64 ∗
      ptsToUninit ssBuf 32 ∗ m.Block ssBuf 32 ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
      m.Block secBuf e.secCap ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗ e.paramsAndCt ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes) ⊢
    (e.mc).wpBlk 42 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hsecLenLe : secPre.length + 32 ≤ e.secCap := by
    rcases e.hsecCap with hc | hc <;> rcases hsecPreLen with h | h <;> omega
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
  have hsecTailSp : ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ⊢
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) 16 ∗
      ptsToUninit ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) 16 ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (e.secCap - (secPre.length + 32)) := by
    have s1 := uninit_split (secBuf + BitVec.ofNat 64 secPre.length) 16 (e.secCap - secPre.length - 16)
      (by rcases e.hsecCap with hc | hc <;> omega)
    have s2 := uninit_split ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) 16 (e.secCap - (secPre.length + 32))
      (by rcases e.hsecCap with hc | hc <;> omega)
    rw [show 16 + (e.secCap - secPre.length - 16) = e.secCap - secPre.length by omega] at s1
    rw [show 16 + (e.secCap - (secPre.length + 32)) = e.secCap - secPre.length - 16 by omega] at s2
    rw [show ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) + 16#64 =
          secBuf + BitVec.ofNat 64 (secPre.length + 32) by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        rcases e.hsecCap with hc | hc <;> rcases hsecPreLen with h | h <;> rw [hc] at h <;> rw [h] <;> rfl] at s2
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
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
      ptsToUninit (e.ab 0 + 32#64) 4736 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 ∗ _) ?_
  refine Entails.trans (sepConj_mono hssSplit (sepConj_mono hssBufSp
    (sepConj_mono hsecTailSp (sepConj_mono hscrSp (sepConj_mono_left _ h4800Sp))))) ?_
  prog_steps_block
  have hB42Cond : (BitVec.ofNat 64 e.secCap - BitVec.ofNat 64 secPre.length).ule 31#64 = false := by
    rcases e.hsecCap with hc | hc <;> rcases hsecPreLen with h | h <;> rw [hc] at h ⊢ <;> rw [h] <;> decide +kernel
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
    rw [ptsTo_append (addr := secBuf) (by rcases e.hsecCap with hc | hc <;> omega)]
    exact Entails.rfl
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
          ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ∗
        (ptsTo secBuf .full secPre ∗
          ptsTo (secBuf + BitVec.ofNat 64 secPre.length) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
          ptsTo ((secBuf + BitVec.ofNat 64 secPre.length) + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ∗ _) ?_
  refine Entails.trans (sepConj_mono hssBufJoin (sepConj_mono_left _ hsecJoin)) ?_
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m ssBuf 32 pa sa)) => _
  let Frame : SepProp :=
    ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
    ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
    ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
    ptsToUninit (e.ab 0 + 208#64) 2992 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 ∗
    ptsToUninit (secBuf + BitVec.ofNat 64 (secPre.length + 32)) (e.secCap - (secPre.length + 32)) ∗
    e.paramsAndCt
  refine Entails.trans (by dsimp only [Frame]; sep_perm)
    (pqxdh_v5_b67_core e sretBs hsretBs secBuf secPre ss pa sa Frame hsecPreLen hssLen
      hsecNe hsecBnd hro362Bnd (fun bufPad bufPad2 => ?_) hOkPost)
  refine Entails.trans (by dsimp only [Frame]; sep_perm)
    (pqxdh_b67_forget_frame (e.ab 0) secBuf e.secCap secPre (secPre ++ ss)
      (hmacSha256Bytes F (hkdfExtractRawBytes F none (secPre ++ ss)) [] bufPad)
      (hmacSha256Bytes F (hkdfExtractRawBytes F none (secPre ++ ss)) [] bufPad2)
      (hkdfExpand F (hkdfExtractRawBytes F none (secPre ++ ss)) pqxdhInfoBytes 96)
      e.paramsAndCt e.hsecCap hsecLenLe (by simp [hssLen]))

set_option maxHeartbeats 400000 in
/-- `B41`: copy `kpkSec` (`3168` B) and `ctRest` (`1568` B) to scratch, run terminating
`kyber1024::decapsulate`, allocate `ssBuf` (32 B), and hand off to `B42`. -/
theorem pqxdh_v5_b41_decaps (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (kpkSecBuf ctBuf : BitVec 64) (ctRest : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hkpkLen : e.kpkSec.length = 3168) (hctRestLen : ctRest.length = 1568)
    (hkpkBufBnd : kpkSecBuf.toNat + 3168 ≤ 2 ^ 64)
    (hctRestBufBnd : (ctBuf + 1#64).toNat + 1568 ≤ 2 ^ 64)
    (hTerm : Kyber1024DecapsTerminates e.kpkSec)
    (hB42 : ∀ (ssBuf : BitVec 64), ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
      (ptsToUninit (e.ab 0 + 32#64) 4736 ∗
        ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
        ptsToUninit (e.ab 0 + 4800#64) 64 ∗
        ptsToUninit ssBuf 32 ∗ m.Block ssBuf 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
        ptsTo kpkSecBuf e.dqP e.kpkSec ∗
        ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
        e.extra ∗ Frame) ⊢
      (e.mc).wpBlk 42 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
      ptsTo kpkSecBuf e.dqP e.kpkSec ∗
      ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
      ptsToUninit (e.ab 0 + 32#64) 4832 ∗
      m.Heap pa sa ∗ e.extra ∗ Frame) ⊢
    (e.mc).wpBlk 41 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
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
        rw [ptsTo_cons_eq (by rw [hcRestLen]; omega), bv64_add_add]; dsimp only [ptsToU8]; exact Entails.rfl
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
        have h1 := bv64_add1_bnd (ctBuf + 1#64) 1568 (by omega) hctRestBufBnd; rwa [bv64_add_add] at h1
      prog_steps_block
      rw [h32Orr]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (e.ab 0 + 33#64) 3167 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest ∗ _) ?_
      prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_memcpy pl F kyberDecaps m e.dqP kRest 3167)) => _r1
      prog_steps_block
      rw [h3200Orr]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (e.ab 0 + 3201#64) 1567 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest ∗ _) ?_
      prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_memcpy pl F kyberDecaps m e.dqCt cRest 1567)) => _r2
      prog_steps_block
      dsimp only [PqxdhV5MutEnv.mc]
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
      have h_ab32 := e.ab0_bnd 32 3168 (by omega)
      have h_ab3200 := e.ab0_bnd 3200 1568 (by omega)
      have h_ab4768 := e.ab0_bnd 4768 32 (by omega)
      have hCallTerm := e.hExtCalls (pqxdhMutExt_calls_decaps pl F kyberDecaps m
        (e.ab 0 + 32#64) (e.ab 0 + 3200#64) (e.ab 0 + 4768#64) .full .full e.kpkSec ctRest hTerm)
      dsimp only [decapsTermV4Spec] at hCallTerm
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := MidProg.empty)
        (sretPtr := e.ab 0 + 4768#64) (xs := [e.ab 0 + 32#64, e.ab 0 + 3200#64])
        rfl hCallTerm rfl rfl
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
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty) (xs := [])
          rfl (e.hExtCalls (pqxdhMutExt_calls_noAllocShim pl F kyberDecaps m)) rfl rfl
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
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty) (xs := [32#64, 1#64])
            rfl (e.hExtCalls (pqxdhMutExt_calls_rdlAlloc pl F kyberDecaps m pa sa)) rfl rfl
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

/-- `B37..B45 → B67 → B58 → B59`: complete terminating post-DH tail (ciphertext validation +
ML-KEM decaps + `ss` append + HKDF extract/expand + sret pack + dealloc `e.secCap` + ret). -/
theorem pqxdh_v5_b37_to_ret (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf : BitVec 64) (secPre : List (BitVec 8)) (pa sa : Nat)
    (hsecPreLen : secPre.length = e.secCap - 64 ∨ secPre.length = e.secCap - 32)
    (hpaSub : e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (hsaSub : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hExtra362 : e.extra ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
      .discarded pqxdhInfoBytes)
    (hCtErr : e.ctErrOk)
    (hOkCt : ∀ ctRest : List (BitVec 8), e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      Kyber1024DecapsTerminates e.kpkSec ∧
      acceptRes = .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest))) :
    (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗
      ptsTo e.sretPtr .full sretBs ∗
      ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
      m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc).wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hsecLenLe : secPre.length ≤ e.secCap := by
    rcases e.hsecCap with hc | hc <;> rcases hsecPreLen with h | h <;> omega
  have hsecForget : (ptsTo secBuf .full secPre ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length)) ⊢
      |==> ptsToUninit secBuf e.secCap := by
    have hf := forget_ptsTo secBuf secPre secPre.length rfl
    refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hm := uninit_merge secBuf secPre.length (e.secCap - secPre.length)
      (by rcases e.hsecCap with hc | hc <;> omega)
    rwa [show secPre.length + (e.secCap - secPre.length) = e.secCap by omega] at hm
  dsimp only [PqxdhV5MutEnv.paramsAndCt]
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
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
          m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ e.extra)) ?_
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
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
          m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ e.extra)) ?_
  refine sepExists_elim_left fun ctBuf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hctBoxBnd, hctLen63, hctBufNe, hctBufBnd⟩ => ?_
  prog_steps_block
  cases hct : e.ctBs with
  | nil =>
    simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true by decide +kernel, ite_true]
    prog_steps_block
    have heval : acceptRes = .error .noKeyTypeIdentifier := hCtErr .noKeyTypeIdentifier (by simp [hct])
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
        ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 0) ∗ emp) ⊢ e.paramsAndCt := by
      dsimp only [PqxdhV5MutEnv.paramsAndCt]; rw [hct]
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
      refine sepConj_mono (pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec pad6
        e.ourOpkKp e.selfSess hpBnd hpad6) ?_
      unfold RustBoxSliceOwn
      refine Entails.trans ?_ (sepExists_intro _ ctBuf)
      exact pure_sepConj_intro_left ⟨hctBoxBnd, by simp, hctBufNe, by simpa [hct] using hctBufBnd⟩
        (by simp only [List.length_nil, ite_true]; exact Entails.rfl)
    have hAbsorb := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
      (A := arm64V4Arch) (P := MidProg.empty) (ext := e.ext) (cfg := { tlsBase := 0#64 })
      (fn := pqxdhAccept_l2) (ab := e.ab) (post := (e.mc).post) (tailPost := (e.mc).tailPost)
      (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 56)
      (args := [Val.int .w64 e.ctBoxPtr, Val.int .w64 e.sretPtr, Val.int .w64 9223372036854775815#64])
      pqxdh_b56_absorbs_bupd
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo secBuf .full secPre ∗
            ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length)) ∗
          (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
            m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ e.extra ∗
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
    refine Entails.trans ?_ (pqxdh_v5_b56_ct_err e sretBs hsretBs secBuf (BitVec.ofNat 64 secPre.length)
      e.ctBoxPtr 9223372036854775815#64 7 .noKeyTypeIdentifier pa sa (by omega) (by omega) hsecNe
      (by decide +kernel) (by decide +kernel) (by omega) (fun _ h => h) heval)
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepack)))))) (by sep_perm)
  | cons b0 ctRest =>
    have hctNe0 : (BitVec.ofNat 64 (b0 :: ctRest).length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, List.length_cons] at h1
      rw [Nat.mod_eq_of_lt (by rw [hct] at hctLen63; simp at hctLen63; omega)] at h1; omega
    have hctLenPos : (b0 :: ctRest).length ≠ 0 := by simp
    simp only [hctNe0, hctLenPos, Bool.false_eq_true, ite_false]
    have hctSplit0 : ptsTo ctBuf e.dqCt (b0 :: ctRest) ⊢
        ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest := by
      rw [ptsTo_cons_eq (by rw [hct] at hctLen63; simp at hctLen63; omega)]; dsimp only [ptsToU8]; exact Entails.rfl
    have hctJoin0 : (ptsToU8 ctBuf e.dqCt b0 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ⊢
        ptsTo ctBuf e.dqCt (b0 :: ctRest) := by
      rw [ptsTo_cons_eq (by rw [hct] at hctLen63; simp at hctLen63; omega)]; dsimp only [ptsToU8]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ctBuf e.dqCt (b0 :: ctRest) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hctSplit0) ?_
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
        (if e.dqCt = .full then m.Block ctBuf (b0 :: ctRest).length else emp)) ⊢ e.paramsAndCt := by
      dsimp only [PqxdhV5MutEnv.paramsAndCt]; rw [hct]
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
      refine sepConj_mono (pqxdh_repack_params_outer m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec pad6
        e.ourOpkKp e.selfSess hpBnd hpad6) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hctJoin0))) ?_
      exact pqxdh_repack_box m.Block e.ctBoxPtr ctBuf e.dqCt (b0 :: ctRest) hctBoxBnd
        (by rw [hct] at hctLen63; exact hctLen63) hctBufNe (by rw [hct] at hctBufBnd; exact hctBufBnd) hctLenPos
    by_cases hb0 : b0 = 8#8
    · subst hb0
      simp only [show (BitVec.zeroExtend 64 (8#8 : BitVec 8) != 8#64) = false by decide +kernel,
        Bool.false_eq_true, ite_false]
      prog_steps_block
      by_cases hlen : (8#8 :: ctRest).length = 1569
      · have hctRestLen : ctRest.length = 1568 := by simp only [List.length_cons] at hlen; omega
        rw [hlen]
        simp only [show (BitVec.ofNat 64 1569 != 1569#64) = false by decide +kernel,
          Bool.false_eq_true, ite_false]
        -- Unpack `KemKeyPairOwn` -> `kpkSecBuf`
        refine Entails.trans (by sep_perm :
          _ ⊢ KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold KemKeyPairOwn; exact Entails.rfl)) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hkemBnd, hkpkPubLen, hkpkSecLen⟩ => ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64) e.dqP e.kpkSec ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
        refine sepExists_elim_left fun kpkSecBuf => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hkpkBoxBnd, hkpkLt63, hkpkBufNe, hkpkBufBnd⟩ => ?_
        simp only [bv64_add_add, BitVec.reduceAdd, hkpkSecLen, show (3168 : Nat) ≠ 0 by omega, ite_false] at hkpkBoxBnd ⊢
        prog_steps_block
        have ⟨hTerm, hEvalOk⟩ := hOkCt ctRest hct hctRestLen
        have hctRestBufBnd : (ctBuf + 1#64).toNat + 1568 ≤ 2 ^ 64 := by
          have h1 := bv64_add1_bnd ctBuf 1569 (by omega) (by rw [hct, hlen] at hctBufBnd; exact hctBufBnd)
          exact h1
        set Frame41 : SepProp :=
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsTo e.sretPtr .full sretBs ∗ ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length) ∗
          m.Block secBuf e.secCap ∗
          IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
          PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
          RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
          ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
          (if e.dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
          ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
          ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
          ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsToU8 ctBuf e.dqCt 8#8 ∗
          (if e.dqCt = .full then m.Block ctBuf 1569 else emp)
        refine Entails.trans (by
          dsimp only [PqxdhV5MutEnv.stackLive, Frame41]
          sep_perm :
          _ ⊢ ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗
            ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
            ptsToUninit (e.ab 0 + 32#64) 4832 ∗
            m.Heap pa sa ∗ e.extra ∗ Frame41) ?_
        refine pqxdh_v5_b41_decaps e kpkSecBuf ctBuf ctRest pa sa Frame41 hpa32 hsa32
          hkpkSecLen hctRestLen (by rw [hkpkSecLen] at hkpkBufBnd; exact hkpkBufBnd) hctRestBufBnd
          hTerm fun ssBuf hssNe hssBnd => ?_
        have hrepackKem : (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
            ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
            ptsTo kpkSecBuf e.dqP e.kpkSec ∗
            (if e.dqP = .full then m.Block kpkSecBuf 3168 else emp)) ⊢
            KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec := by
          refine Entails.trans ?_ (pqxdh_repack_kem m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec
            hkemBnd hkpkPubLen hkpkSecLen)
          refine sepConj_mono_right _ ?_
          have hbox := pqxdh_repack_box m.Block (e.paramsPtr + 208#64) kpkSecBuf e.dqP e.kpkSec
            hkpkBoxBnd hkpkLt63 hkpkBufNe hkpkBufBnd (by omega)
          simpa only [bv64_add_add, BitVec.reduceAdd, hkpkSecLen] using hbox
        refine Entails.trans ?_ (pqxdh_v5_b42_to_ret e sretBs hsretBs secBuf ssBuf secPre
          (kyberDecaps e.kpkSec ctRest) (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
          hsecPreLen (hdecapsLen e.kpkSec ctRest hkpkSecLen hctRestLen)
          hsecNe hsecBnd hssNe hssBnd hro362Bnd
          (by dsimp only [PqxdhV5MutEnv.paramsAndCt]
              exact Entails.trans (by sep_perm) (e.hOkPost (secPre ++ kyberDecaps e.kpkSec ctRest)
                (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hEvalOk hpaSub hsaSub)))
        refine Entails.trans (by
          dsimp only [Frame41]
          sep_perm :
          _ ⊢ e.extra ∗
            (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
              ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
              ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
              ptsTo kpkSecBuf e.dqP e.kpkSec ∗
              (if e.dqP = .full then m.Block kpkSecBuf 3168 else emp)) ∗
            (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
              KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
              IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
              PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
              ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
              OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
              ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
              ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6 ∗
              ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
              ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
              (ptsToU8 ctBuf e.dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) ∗
              (if e.dqCt = .full then m.Block ctBuf 1569 else emp)) ∗ _) ?_
        refine Entails.trans (sepConj_mono hExtra362 (sepConj_mono_left _ hrepackKem)) ?_
        rw [← hlen]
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
      · have hlenNe : (BitVec.ofNat 64 (8#8 :: ctRest).length != 1569#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq; apply hlen; have h1 := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (by rw [hct] at hctLen63; omega)] at h1; exact h1
        simp only [hlenNe, ite_true]
        prog_steps_block
        have heval : acceptRes = .error (.badKeyLength e.ctBs.length) := by
          refine hCtErr (.badKeyLength e.ctBs.length) ?_
          have hne : ctRest.length ≠ 1568 := by simp at hlen; omega
          simp [hct, hne]
        have hAbsorb := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
          (A := arm64V4Arch) (P := MidProg.empty) (ext := e.ext) (cfg := { tlsBase := 0#64 })
          (fn := pqxdhAccept_l2) (ab := e.ab) (post := (e.mc).post) (tailPost := (e.mc).tailPost)
          (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 56)
          (args := [Val.int .w64 (BitVec.ofNat 64 (8#8 :: ctRest).length), Val.int .w64 e.sretPtr,
            Val.int .w64 (speTagBaseWord + 34#64)])
          pqxdh_b56_absorbs_bupd
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo secBuf .full secPre ∗
                ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length)) ∗
              (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
                m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ e.extra ∗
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
        refine Entails.trans ?_ (pqxdh_v5_b56_ct_err e sretBs hsretBs secBuf (BitVec.ofNat 64 secPre.length)
          (BitVec.ofNat 64 (8#8 :: ctRest).length) (speTagBaseWord + 34#64) 34
          (.badKeyLength e.ctBs.length) pa sa (by omega) (by omega) hsecNe
          rfl (by decide +kernel) (by omega) (fun _ h => h) heval)
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepackCons)))))) (by sep_perm)
    · have hb0Ne : (BitVec.zeroExtend 64 b0 != 8#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq; apply hb0; bv_solve
      simp only [hb0Ne, ite_true]
      prog_steps_block
      have heval : acceptRes = .error (.badKeyType b0) := by
        refine hCtErr (.badKeyType b0) ?_; simp [hct, hb0]
      have hAbsorb := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
        (A := arm64V4Arch) (P := MidProg.empty) (ext := e.ext) (cfg := { tlsBase := 0#64 })
        (fn := pqxdhAccept_l2) (ab := e.ab) (post := (e.mc).post) (tailPost := (e.mc).tailPost)
        (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 56)
        (args := [Val.int .w64 (BitVec.zeroExtend 64 b0), Val.int .w64 e.sretPtr,
          Val.int .w64 9223372036854775839#64])
        pqxdh_b56_absorbs_bupd
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo secBuf .full secPre ∗
              ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (e.secCap - secPre.length)) ∗
            (e.stackLive secBuf (BitVec.ofNat 64 secPre.length) ∗ ptsTo e.sretPtr .full sretBs ∗
              m.Block secBuf e.secCap ∗ m.Heap pa sa ∗ e.extra ∗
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
      refine Entails.trans ?_ (pqxdh_v5_b56_ct_err e sretBs hsretBs secBuf (BitVec.ofNat 64 secPre.length)
        (BitVec.zeroExtend 64 b0) 9223372036854775839#64 31 (.badKeyType b0) pa sa
        (by omega) (by omega) hsecNe (by decide +kernel) (by decide +kernel) (by omega) (fun _ h => h) heval)
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepackCons)))))) (by sep_perm)

/-! ### Stage 5c: Tail Block-Graph Transfer (`V5Patch.wpBlockTerm_map_fn`) -/

@[expose] def stepTailReach (blocks : List V4Block) (s : List BlockId) : List BlockId :=
  s.foldl (fun acc b =>
    match blocks[b]? with
    | some blk => (v4TermSuccs blk.term).foldl (fun a b' => if a.contains b' then a else b' :: a) acc
    | none => acc) s

@[expose] def tailBlockList : List BlockId :=
  (List.range 16).foldl (fun acc _ => stepTailReach pqxdhAccept_l2.blocks acc) [6, 15, 32, 37]

/-- Minimal successor-closed tail block region of `pqxdhAccept_l2` reachable from
`{6, 15, 32, 37}` (disjoint from block `0` for `Bug03` and block `31` for `Bug31`). -/
@[expose] def isTailBlock (b : BlockId) : Bool := tailBlockList.contains b

theorem isTailBlock_not_zero : isTailBlock 0 = false := by decide +kernel
theorem isTailBlock_not_31 : isTailBlock 31 = false := by decide +kernel

private theorem isTailBlock_closed_check :
    pqxdhAccept_l2.blocks.zipIdx.all (fun p =>
      if isTailBlock p.2 then (v4TermSuccs p.1.term).all isTailBlock else true) = true := by
  decide +kernel

theorem isTailBlock_closed (b : BlockId) (blk : V4Block)
    (hb : isTailBlock b = true) (hblk : pqxdhAccept_l2.blocks[b]? = some blk)
    (b' : BlockId) (hsucc : b' ∈ v4TermSuccs blk.term) :
    isTailBlock b' = true := by
  have hmem : (blk, b) ∈ pqxdhAccept_l2.blocks.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hblk
  have hok := List.all_eq_true.mp isTailBlock_closed_check (blk, b) hmem
  simp only [hb, ↓reduceIte] at hok
  exact List.all_eq_true.mp hok b' hsucc

/-- Transfers ANY tail-block proof (`B6`, `B15`, `B32`, `B37..B45`, `B56..B59`, `B67`) from
`pqxdhAccept_l2` to ANY mutant `fn' : V4Fn` whose blocks agree with `pqxdhAccept_l2` on
`isTailBlock`, via `V5Patch.wpBlockTerm_map_fn`. -/
theorem pqxdh_v5_tail_transfer (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    {fn' : V4Fn} {bid : BlockId} {args : List Val}
    (hTail : isTailBlock bid = true)
    (hMatch : ∀ b, isTailBlock b = true → fn'.blocks[b]? = pqxdhAccept_l2.blocks[b]?) :
    (e.mc).wpBlk bid args ⊢ (e.mc fn').wpBlk bid args :=
  wpBlockTerm_map_fn
    (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased e.ext { tlsBase := 0#64 } e.ab (e.mc).post (e.mc).tailPost (fun o _ => onExit o)
    (fun b => isTailBlock b = true) (fun b hb => (hMatch b hb).symm)
    (fun b blk hb hblk b' hs => isTailBlock_closed b blk hb hblk b' hs) hTail

/-! ## 6. Block-Matching-Generic Pre-Decaps Stage Lemmas (`B1..B2`, `B2..B9`, `B9..B14`, `B14..B28`, `B31..B37`) -/

/-- Single-block step congruence for `MidProg.empty`: if `fn.blocks[blk]? = some b`, exposes
concrete `wpOps ... b.ops` with successor continuation `wpBlockTerm ... fn` so `prog_steps_block`
works directly on an abstract `fn : V4Fn`! -/
theorem wpBlockTerm_enter_from
    {ext : arm64V4Arch.EnvCtx} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {blk : BlockId} {args revArgs : List Val}
    {params : List ProofLib.V4.Ty} {ops : List ProofLib.V4.Op} {term : ProofLib.V4.Term}
    (hblk : fn.blocks[blk]? = some { params := params, ops := ops, term := term })
    (hrev : args.reverse = revArgs := by rfl) :
    wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops revArgs
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext blk
        (wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } fn ab post tailPost (fun o _ => onExit o))
        post tailPost term env') ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } fn ab post tailPost (fun o _ => onExit o) blk args := by
  subst hrev
  refine Entails.trans ?_ (wpBlockTerm_unfold
    (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } fn ab post tailPost (fun o _ => onExit o) blk args)
  simp only [wpBlockStep, hblk]
  change _ ⊢ (emp ∗ _)
  rw [emp_sepConj]; exact Entails.rfl

/-- Predicate stating that `fn` agrees with `pqxdhAccept_l2` on every block index in `bs`. -/
@[expose] def BlocksMatchClean (bs : List BlockId) (fn : V4Fn) : Prop :=
  ∀ b ∈ bs, fn.blocks[b]? = pqxdhAccept_l2.blocks[b]?

private theorem block_eq_clean {bs : List BlockId} {fn : V4Fn} (blk : BlockId) {b : V4Block}
    (hMatch : BlocksMatchClean bs fn) (hmem : blk ∈ bs)
    (h0 : pqxdhAccept_l2.blocks[blk]? = some b) :
    fn.blocks[blk]? = some b :=
  (hMatch blk hmem).trans h0

/-- `B1 → B2`: allocate `192` B secret buffer, for ANY `fn` matching `pqxdhAccept_l2` at `[1]`. -/
theorem pqxdh_v5_b1_to_b2 (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (fn : V4Fn) (hMatch : BlocksMatchClean [1] fn)
    (sretBs : List (BitVec 8))
    (hB2 : ∀ (secBuf : BitVec 64), secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        ptsTo e.sretPtr .full sretBs ∗
        m.Heap (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192) ∗
        e.paramsAndCt ∗ e.extra) ⊢
      (e.mc fn).wpBlk 2 [Val.int .w64 secBuf, Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
        Val.int .w64 (e.ab 0 + 4864#64)]) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.paramsAndCt ∗ e.extra) ⊢
    (e.mc fn).wpBlk 1 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  have hpa192 : mallocPhysCost 192 ≤ e.physAvail := by
    have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa192 : mallocSlotsCost 192 ≤ e.slotsAvail := by
    have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
  refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 1 hMatch (by decide) (by v4_reduce_l2_block)))
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_noAllocShim pl F kyberDecaps m)) => _
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_rdlAlloc pl F kyberDecaps m e.physAvail e.slotsAvail)) => secBuf
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜secBuf ≠ 0#64 ∧ secBuf.toNat % 16 = 0 ∧ secBuf.toNat + 192 ≤ Arm64.USER_VA_LIMIT ∧
          secBuf.toNat + 192 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hsecNe, _, _, hsecBnd⟩ => ?_
  prog_steps_block
  simp only [hsecNe, beq_iff_eq, ite_false]
  refine Entails.trans ?_ (hB2 secBuf hsecNe hsecBnd); sep_perm

/-- `B2 → B3 → B4 → B5 → B9` (or `B15` on zero DH1): write `0xff`*32 + `Vec` header, run DH1,
for ANY `fn` matching `pqxdhAccept_l2` on `[2, 3, 4, 5]` (`e.secCap = 192`). -/
theorem pqxdh_v5_b2_to_b9 (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (fn : V4Fn) (hMatch : BlocksMatchClean [2, 3, 4, 5] fn)
    (hcap192 : e.secCap = 192)
    (secBuf : BitVec 64) (pa sa : Nat) (Frame : SepProp)
    (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : (e.dh1 == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (|==> (e.stackLive secBuf 32#64 ∗ ptsToUninit secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          m.Heap pa sa ∗ Frame)) ⊢
        (e.mc fn).wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : (e.dh1 == List.replicate 32 0#8) = false →
      (|==> (e.stackLive secBuf 64#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
        ptsToUninit (secBuf + 64#64) 128 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ⊢
      (e.mc fn).wpBlk 9 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 secBuf, Val.int .w64 64#64]) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc fn).wpBlk 2 [Val.int .w64 secBuf, Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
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
  refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 2 hMatch (by decide) (by v4_reduce_l2_block)))
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 96#64) (e.paramsPtr + 128#64) e.dqP e.dqP e.ourSpkKp.privateKey e.theirIk.publicKey pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourSpkKp.privateKey e.theirIk.publicKey ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  cases hdh1 : (e.dh1 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15)) ?_
    prog_steps_block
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
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) ?_
    refine Entails.trans (bupd_mono ?_) (hErr hdh1 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5MutEnv.stackLive]; rw [hcap192]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full e.dh1 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
    refine sepExists_elim_left fun dh1Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh1Ne, hdh1Bnd⟩ => ?_
    have hdh1Len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
    simp only [bv64_add_add, BitVec.reduceAdd, hdh1Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    have hsec32Bnd : (secBuf + 32#64).toNat + 32 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 3 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 4 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 5 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_memcpy pl F kyberDecaps m .full e.dh1 32)) => _r1
    prog_steps_block
    prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m dh1Buf 32
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) => _
    have hsecJoin : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
        ptsTo (secBuf + 32#64) .full e.dh1) ⊢
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
              ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ∗
            ptsTo (secBuf + 32#64) .full e.dh1) ?_
      refine Entails.trans (sepConj_mono_left _ (pack_ff32 secBuf)) ?_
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
            ptsTo (secBuf + 32#64) .full e.dh1) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 64#64 ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsToUninit (secBuf + 64#64) 128 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
            m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _) (sepConj_mono_left _ hsecJoin)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono ?_) (hOk hdh1)
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5MutEnv.stackLive]; rw [hcap192]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)

/-- `B9 → B10 → B11 → B12 → B14` (or `B15` on zero DH2), uniform in `e.secCap ∈ {192, 160}`
with `secInit.length = e.secCap - 128`, for ANY `fn` matching `pqxdhAccept_l2` on `[9, 10, 11, 12]`. -/
theorem pqxdh_v5_b9_to_b14 (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (fn : V4Fn) (hMatch : BlocksMatchClean [9, 10, 11, 12] fn)
    (secBuf : BitVec 64) (secInit : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hinitLen : secInit.length = e.secCap - 128) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : (e.dh2 == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (|==> (e.stackLive secBuf (BitVec.ofNat 64 secInit.length) ∗ ptsToUninit secBuf e.secCap ∗
          PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap pa sa ∗ Frame)) ⊢
        (e.mc fn).wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : (e.dh2 == List.replicate 32 0#8) = false →
      (|==> (e.stackLive secBuf (BitVec.ofNat 64 (secInit ++ e.dh2).length) ∗
        ptsTo secBuf .full (secInit ++ e.dh2) ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secInit ++ e.dh2).length) 96 ∗
        PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ⊢
      (e.mc fn).wpBlk 14 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
        Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 (secInit ++ e.dh2).length)]) :
    (e.stackLive secBuf (BitVec.ofNat 64 secInit.length) ∗
      ptsTo secBuf .full secInit ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 128 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc fn).wpBlk 9 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
      Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 secInit.length)] := by
  dsimp only [PqxdhV5MutEnv.stackLive]
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega); rwa [bv64_add_add] at s1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hscrSp) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 9 hMatch (by decide) (by v4_reduce_l2_block)))
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 32#64) (e.paramsPtr + 160#64) e.dqP e.dqP e.ourIdSk e.theirEk pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourIdSk e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  cases hdh2 : (e.dh2 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15)) ?_
    prog_steps_block
    have hsecForget : (ptsTo secBuf .full secInit ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 128) ⊢ |==> ptsToUninit secBuf e.secCap := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo secBuf secInit secInit.length rfl)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      have hm := uninit_merge secBuf secInit.length 128 (by rcases e.hsecCap with hc | hc <;> omega)
      rwa [show secInit.length + 128 = e.secCap by rcases e.hsecCap with hc | hc <;> omega] at hm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
          (ptsTo secBuf .full secInit ∗ ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 128) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secInit.length) ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗
            PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _)
      (sepConj_mono_left _ hsecForget)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) ?_
    refine Entails.trans (bupd_mono ?_) (hErr hdh2 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5MutEnv.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full e.dh2 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
    refine sepExists_elim_left fun dh2Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh2Ne, hdh2Bnd⟩ => ?_
    have hdh2Len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
    simp only [bv64_add_add, BitVec.reduceAdd, hdh2Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    have hadd32 : (secBuf + BitVec.ofNat 64 secInit.length) + 32#64 =
        secBuf + BitVec.ofNat 64 (secInit ++ e.dh2).length := by
      rw [List.length_append, hdh2Len, bv64_add_add]
      rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen <;> rw [hinitLen] <;> rfl
    have hlenBv : BitVec.ofNat 64 secInit.length + 32#64 = BitVec.ofNat 64 (secInit ++ e.dh2).length := by
      rw [List.length_append, hdh2Len]
      rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen <;> rw [hinitLen] <;> decide +kernel
    have hsecSp : ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 128 ⊢
        ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 32 ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secInit ++ e.dh2).length) 96 := by
      have s1 := uninit_split (secBuf + BitVec.ofNat 64 secInit.length) 32 96 (by omega)
      rwa [hadd32] at s1
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (secBuf + BitVec.ofNat 64 secInit.length) 128 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hsecSp) ?_
    have hsecDstBnd : (secBuf + BitVec.ofNat 64 secInit.length).toNat + 32 ≤ 2 ^ 64 := by
      rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen hsecBnd <;> rw [hinitLen] <;> bv_omega
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 10 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    have hCapOk : (BitVec.ofNat 64 e.secCap - BitVec.ofNat 64 secInit.length).ult 32#64 = false := by
      rcases e.hsecCap with hc | hc <;> rw [hc] at hinitLen ⊢ <;> rw [hinitLen] <;> decide +kernel
    rw [hCapOk, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 11 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 12 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_memcpy pl F kyberDecaps m .full e.dh2 32)) => _r1
    prog_steps_block
    prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m dh2Buf 32
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) => _
    have hsecJoin : (ptsTo secBuf .full secInit ∗
        ptsTo (secBuf + BitVec.ofNat 64 secInit.length) .full e.dh2) ⊢
        ptsTo secBuf .full (secInit ++ e.dh2) := by
      rw [ptsTo_append (addr := secBuf) (by rcases e.hsecCap with hc | hc <;> omega)]
      exact Entails.rfl
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    rw [hlenBv]
    refine Entails.trans (by
      dsimp only [ptsToU64]
      sep_cancel :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full dh2Buf ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full 32#64) ∗
          (ptsTo secBuf .full secInit ∗ ptsTo (secBuf + BitVec.ofNat 64 secInit.length) .full e.dh2) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 (secInit ++ e.dh2).length) ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗
            ptsToUninit (secBuf + BitVec.ofNat 64 (secInit ++ e.dh2).length) 96 ∗
            PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _) (sepConj_mono_left _ hsecJoin)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (bupd_mono ?_) (hOk hdh2)
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5MutEnv.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)

/-- `B14 → B26 → B27 → B28` (`→ B29 → B37` if `ourOpkKp = none`, `→ B31` if `some opkKp`,
or `B15` on zero DH3), uniform in `e.secCap ∈ {192, 160}` with `secPrev.length = e.secCap - 96`,
for ANY `fn` matching `pqxdhAccept_l2` on `[14, 26, 27, 28, 29]`. -/
theorem pqxdh_v5_b14_to_b28 (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (fn : V4Fn) (hMatch : BlocksMatchClean [14, 26, 27, 28, 29] fn)
    (secBuf : BitVec 64) (secPrev : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hprevLen : secPrev.length = e.secCap - 96) (hsecBnd : secBuf.toNat + e.secCap ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : (e.dh3 == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (|==> (e.stackLive secBuf (BitVec.ofNat 64 secPrev.length) ∗ ptsToUninit secBuf e.secCap ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
          m.Heap pa sa ∗ Frame)) ⊢
        (e.mc fn).wpBlk 15 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hNone : (e.dh3 == List.replicate 32 0#8) = false → e.ourOpkKp = none →
      (e.stackLive secBuf (BitVec.ofNat 64 (secPrev ++ e.dh3).length) ∗
        ptsTo secBuf .full (secPrev ++ e.dh3) ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      (e.mc fn).wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)])
    (hSome : (e.dh3 == List.replicate 32 0#8) = false → ∀ opkKp, e.ourOpkKp = some opkKp →
      (e.stackLive secBuf (BitVec.ofNat 64 (secPrev ++ e.dh3).length) ∗
        ptsTo secBuf .full (secPrev ++ e.dh3) ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP (some opkKp) ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      (e.mc fn).wpBlk 31 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (e.stackLive secBuf (BitVec.ofNat 64 secPrev.length) ∗
      ptsTo secBuf .full secPrev ∗
      ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 96 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc fn).wpBlk 14 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64),
      Val.int .w64 secBuf, Val.int .w64 (BitVec.ofNat 64 secPrev.length)] := by
  dsimp only [PqxdhV5MutEnv.stackLive]
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega); rwa [bv64_add_add] at s1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hscrSp) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 14 hMatch (by decide) (by v4_reduce_l2_block)))
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 96#64) (e.paramsPtr + 160#64) e.dqP e.dqP e.ourSpkKp.privateKey e.theirEk pa sa)) => _
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourSpkKp.privateKey e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only
  cases hdh3 : (e.dh3 == List.replicate 32 0#8) with
  | true =>
    simp only [ite_true]
    refine sepExists_elim_left fun pad15 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hpad15⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ((e.ab 0 + 32#64) + 8#64) .full (3#8 :: pad15) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (split_dh_err_pad15 (e.ab 0) pad15 hpad15)) ?_
    prog_steps_block
    have hsecForget : (ptsTo secBuf .full secPrev ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 96) ⊢ |==> ptsToUninit secBuf e.secCap := by
      refine Entails.trans (sepConj_mono_left _ (forget_ptsTo secBuf secPrev secPrev.length rfl)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      have hm := uninit_merge secBuf secPrev.length 96 (by rcases e.hsecCap with hc | hc <;> omega)
      rwa [show secPrev.length + 96 = e.secCap by rcases e.hsecCap with hc | hc <;> omega] at hm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 1#64 ∗
            ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
            ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full (word64OfBytesLE (pad15.drop 7) 0)) ∗
          (ptsTo secBuf .full secPrev ∗ ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 96) ∗
          (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 secPrev.length) ∗
            ptsToUninit (e.ab 0 + 56#64) 4808 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗
            m.Heap pa sa ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _)
      (sepConj_mono_left _ hsecForget)) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) ?_
    refine Entails.trans (bupd_mono ?_) (hErr hdh3 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5MutEnv.stackLive]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full e.dh3 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
    refine sepExists_elim_left fun dh3Buf => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, hdh3Ne, hdh3Bnd⟩ => ?_
    have hdh3Len : e.dh3.length = 32 := (x25519Ref _ _).toList_length
    simp only [bv64_add_add, BitVec.reduceAdd, hdh3Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
    have hadd32 : (secBuf + BitVec.ofNat 64 secPrev.length) + 32#64 =
        secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length := by
      rw [List.length_append, hdh3Len, bv64_add_add]
      rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen <;> rw [hprevLen] <;> rfl
    have hlenBv : BitVec.ofNat 64 secPrev.length + 32#64 = BitVec.ofNat 64 (secPrev ++ e.dh3).length := by
      rw [List.length_append, hdh3Len]
      rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen <;> rw [hprevLen] <;> decide +kernel
    have hsecSp : ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 96 ⊢
        ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 32 ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length) 64 := by
      have s1 := uninit_split (secBuf + BitVec.ofNat 64 secPrev.length) 32 64 (by omega)
      rwa [hadd32] at s1
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (secBuf + BitVec.ofNat 64 secPrev.length) 96 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hsecSp) ?_
    have hsecDstBnd : (secBuf + BitVec.ofNat 64 secPrev.length).toNat + 32 ≤ 2 ^ 64 := by
      rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen hsecBnd <;> rw [hprevLen] <;> bv_omega
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 26 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    have hCapOk : (BitVec.ofNat 64 e.secCap - BitVec.ofNat 64 secPrev.length).ult 32#64 = false := by
      rcases e.hsecCap with hc | hc <;> rw [hc] at hprevLen ⊢ <;> rw [hprevLen] <;> decide +kernel
    rw [hCapOk, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 27 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 28 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_memcpy pl F kyberDecaps m .full e.dh3 32)) => _r1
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
      have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega); rwa [bv64_add_add] at hm
    have hdh3Val : ptsTo dh3Buf .full e.dh3 ⊢ |==> ptsToUninit dh3Buf 32 :=
      forget_ptsTo dh3Buf e.dh3 32 hdh3Len
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    rw [hlenBv]
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty)
      (xs := [dh3Buf, 32#64, 1#64]) rfl
      (e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m dh3Buf 32
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) rfl rfl
      (F := ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 (secPrev ++ e.dh3).length) ∗
        ptsToUninit (e.ab 0 + 32#64) 4832 ∗
        ptsTo secBuf .full secPrev ∗ ptsTo (secBuf + BitVec.ofNat 64 secPrev.length) .full e.dh3 ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ Frame) ?_ ?_
    · refine Entails.trans (by
        dsimp only [ptsToU64]
        sep_cancel :
        _ ⊢ ptsTo dh3Buf .full e.dh3 ∗
          (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (e.ab 0 + 40#64) .full dh3Buf ∗
            ptsToU64 (e.ab 0 + 48#64) .full 32#64 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗
          (m.Block dh3Buf 32 ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
            ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full (BitVec.ofNat 64 e.secCap) ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
            ptsToU64 (e.ab 0 + 24#64) .full (BitVec.ofNat 64 (secPrev ++ e.dh3).length) ∗
            ptsTo secBuf .full secPrev ∗ ptsTo (secBuf + BitVec.ofNat 64 secPrev.length) .full e.dh3 ∗
            ptsToUninit (secBuf + BitVec.ofNat 64 (secPrev ++ e.dh3).length) 64 ∗
            PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
            PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP e.ourOpkKp ∗ Frame)) ?_
      refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hdh3Val
        (ProofLib.Arm64.V5.bupd_pair hdh3Forget (bupd_intro _))) (bupd_mono ?_)
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdh3Ne⟩ Entails.rfl))
      sep_perm
    · have hsecJoin : (ptsTo secBuf .full secPrev ∗
          ptsTo (secBuf + BitVec.ofNat 64 secPrev.length) .full e.dh3) ⊢
          ptsTo secBuf .full (secPrev ++ e.dh3) := by
        rw [ptsTo_append (addr := secBuf) (by rcases e.hsecCap with hc | hc <;> omega)]
        exact Entails.rfl
      cases hopk : e.ourOpkKp with
      | none =>
        refine Entails.trans (by sep_perm : _ ⊢ OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by unfold OptKeyPairAt; exact Entails.rfl)) ?_
        refine sepExists_elim_left fun tail64 => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hopkBnd, htail64⟩ => ?_
        prog_steps_block
        refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 29 hMatch (by decide) (by v4_reduce_l2_block)))
        prog_steps_block
        have hrepackOpt : (ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
            ptsTo ((e.paramsPtr + 232#64) + 1#64) e.dqP tail64) ⊢
            OptKeyPairAt (e.paramsPtr + 232#64) e.dqP none := by
          unfold OptKeyPairAt
          refine Entails.trans ?_ (sepExists_intro _ tail64)
          exact pure_sepConj_intro_left ⟨hopkBnd, htail64⟩ Entails.rfl
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo secBuf .full secPrev ∗ ptsTo (secBuf + BitVec.ofNat 64 secPrev.length) .full e.dh3) ∗
            (ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
              ptsTo ((e.paramsPtr + 232#64) + 1#64) e.dqP tail64) ∗ _) ?_
        refine Entails.trans (sepConj_mono hsecJoin (sepConj_mono_left _ hrepackOpt)) ?_
        refine Entails.trans ?_ (hNone hdh3 hopk)
        dsimp only [PqxdhV5MutEnv.stackLive]; sep_perm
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
          _ ⊢ (ptsTo secBuf .full secPrev ∗ ptsTo (secBuf + BitVec.ofNat 64 secPrev.length) .full e.dh3) ∗
            (ptsToU8 (e.paramsPtr + 232#64) e.dqP 1#8 ∗
              KeyPairAt ((e.paramsPtr + 232#64) + 1#64) e.dqP opkKp) ∗ _) ?_
        refine Entails.trans (sepConj_mono hsecJoin (sepConj_mono_left _ hrepackOpt)) ?_
        refine Entails.trans ?_ (hSome hdh3 opkKp hopk)
        dsimp only [PqxdhV5MutEnv.stackLive]; sep_perm

/-- `B31 → B35 → B36 → B37` (or `B32` on zero DH4), for ANY `fn` matching `pqxdhAccept_l2`
on `[31, 35, 36]` (`e.secCap = 192`). -/
theorem pqxdh_v5_b31_to_b37 (e : PqxdhV5MutEnv ctx m F kyberDecaps acceptRes)
    (fn : V4Fn) (hMatch : BlocksMatchClean [31, 35, 36] fn)
    (hcap192 : e.secCap = 192)
    (opkKp : KeyPair) (secBuf : BitVec 64) (sec128 : List (BitVec 8)) (pa sa : Nat) (Frame : SepProp)
    (hsec128Len : sec128.length = 128) (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hErr : ((x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = true →
      ∀ (w1 w2 : BitVec 64), (BitVec.truncate 32 w2 &&& 255#32) = 3#32 →
        (|==> (e.stackLive secBuf 128#64 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
          PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap pa sa ∗ Frame)) ⊢
        (e.mc fn).wpBlk 32 [Val.int .w64 e.sretPtr, Val.int .w64 w1, Val.int .w64 w2])
    (hOk : ((x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false →
      ∀ (secBuf' : BitVec 64), secBuf' ≠ 0#64 → secBuf'.toNat + 192 ≤ 2 ^ 64 →
        (e.stackLive secBuf' 160#64 ∗
          ptsTo secBuf' .full (sec128 ++ (x25519Ref opkKp.privateKey.bytes e.theirEk.bytes).toList) ∗
          ptsToUninit (secBuf' + 160#64) 32 ∗ m.Block secBuf' 192 ∗
          PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
        (e.mc fn).wpBlk 37 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)]) :
    (e.stackLive secBuf 128#64 ∗ ptsTo secBuf .full sec128 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
      m.Block secBuf 192 ∗
      PrivateKeyAt (e.paramsPtr + 265#64) e.dqP opkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc fn).wpBlk 31 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr, Val.int .w64 (e.ab 0 + 4864#64)] := by
  dsimp only [PqxdhV5MutEnv.stackLive]; rw [hcap192]
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
      ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega); rwa [bv64_add_add] at s1
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hscrSp) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 31 hMatch (by decide) (by v4_reduce_l2_block)))
  prog_steps_block
  prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 265#64) (e.paramsPtr + 160#64) e.dqP e.dqP opkKp.privateKey e.theirEk pa sa)) => _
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
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) ?_
    refine Entails.trans (bupd_mono ?_) (hErr hdh4 _ _ (trunc32_and_ff_of_head3 _ (by simp [hpad15])))
    have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at hm
    dsimp only [PqxdhV5MutEnv.stackLive]; rw [hcap192]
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
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 35 hMatch (by decide) (by v4_reduce_l2_block)))
    prog_steps_block
    have hdh4Bv : (32#64 : BitVec 64) = BitVec.ofNat 64 dh4.length := by rw [hdh4Len]
    have hdh4Lt : dh4.length < 2 ^ 63 := by rw [hdh4Len]; omega
    rw [hdh4Bv]
    prog_ext_call! (e.hExtCalls (pqxdhMutExt_calls_vecAppend pl F kyberDecaps m (e.ab 0 + 8#64) dh4Buf .full
      192 sec128 dh4 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))) => _rv
    have hcapAfter : vecAppendCapAfter 192 sec128.length dh4.length = 192 := by
      unfold vecAppendCapAfter; rw [hsec128Len, hdh4Len]; simp
    have hphysAfter : vecAppendPhysAfter 192 sec128.length dh4.length (pa - mallocPhysCost 32) = pa - mallocPhysCost 32 := by
      unfold vecAppendPhysAfter; rw [hsec128Len, hdh4Len]; simp
    have hslotsAfter : vecAppendSlotsAfter 192 sec128.length dh4.length (sa - mallocSlotsCost 32) = sa - mallocSlotsCost 32 := by
      unfold vecAppendSlotsAfter; rw [hsec128Len, hdh4Len]; simp
    rw [hcapAfter, hphysAfter, hslotsAfter, ← hdh4Bv]
    prog_steps_block
    refine Entails.trans ?_ (wpBlockTerm_enter_from (block_eq_clean 36 hMatch (by decide) (by v4_reduce_l2_block)))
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
      have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega); rwa [bv64_add_add] at hm
    have hdh4Val : (ptsTo dh4Buf .full dh4) ⊢ |==> ptsToUninit dh4Buf 32 :=
      forget_ptsTo dh4Buf dh4 32 hdh4Len
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty)
      (xs := [dh4Buf, 32#64, 1#64]) rfl
      (e.hExtCalls (pqxdhMutExt_calls_dealloc pl F kyberDecaps m dh4Buf 32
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
        (ProofLib.Arm64.V5.bupd_pair hdh4Forget (bupd_intro _))) (bupd_mono ?_)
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
      dsimp only [PqxdhV5MutEnv.stackLive]; rw [hcap192]; simp only [Nat.reduceSub]; sep_perm

end V5TailBlocks

end

end BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
