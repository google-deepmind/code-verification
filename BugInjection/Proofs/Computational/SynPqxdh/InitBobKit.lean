/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5InitBobSessionDecomp

/-!
# Shared Parameterized `ratchet::initialize_bob_session` Kit (`Common.InitBobKit`)

ProofLib V5 (`MidProg` `wpProgCall`) verification of clean
`libsignal_protocol::ratchet::initialize_bob_session`
(`GeneratedLean.VDec.ProtoV5InitBobSessionDecomp`) parameterized by:
- an arbitrary `<Pqxdh as Handshake>::accept` contract (`preDecapsOk`, `acceptEval`, `bobPre`), and
- an arbitrary `.rodata.cst16.off470` payload + SPQR `min_version` word (`1#32` or `0#32`).

Shared across `Bug09/InitBob`, `PrekeyReject/Bug05InitBob`, and `SynPqxdh/NaturalBug17InitBob`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.InitBobKit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCoreCtx ro_alias_cst16_off480 spqrInitialStateSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolInitBobSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt
  IdentityKeyPairAt ChainKeyAt OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  VecProtoChainOwn SessionStructureOwn SignalProtocolErrorOwn SignalProtocolErrorValOwn
  ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SpqrRawParamsOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (sessionStateWithSenderChainSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (reloc_speVal_and_ne_neg2)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  protoSessionNew sessionStateNewPhysNeed sessionStateNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym
  HandshakeKeysAt RecipientParamsOwn SessionStructureResultOwn
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom PqxdhAcceptResultOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
open LibsignalBinary.Generated.Protocol (
  cst16_off470Atom cst16_off470AtomId
  cst16_off480Atom cst16_off480AtomId cst16_off490Atom cst16_off490AtomId
  cst16_off4a0AtomId str1_1_off62aAtomId
)
open GeneratedLean.VDec.ProtoV5InitBobSessionDecomp (
  protoInitBobSession_cc protoInitBobSession_ccTable
  protoInitBobSession_hints protoInitBobSession_l2 protoInitBobSession_lowerSoundWith
)
open ProofLib.V4 (Val V4CallSpec CallConvId SymId AllocaId wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx FrameChunksAbLayout arm64V4Arch readCallConvArgs
  readCallConvRets aapcs64CallConv aapcs64Sret
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_ctx abiCallOk_seam_fnSpecAt mkV4SretSpec
)

/-! ## 1. Parameterized Evaluators & `AbiSpec` Definitions -/

public section

/-- Pure `ratchet::initialize_bob_session` evaluator parameterized by `acceptEval`. -/
@[expose] def pqxdhBobEvalWith
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

/-- Parameterized `<Pqxdh as Handshake>::accept` `AbiSpec` with optional `bobPre`. -/
@[expose] def pqxdhAcceptSpecGen
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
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
      bobPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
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

/-- `<Pqxdh as Handshake>::accept` `AbiSpec` without `bobPre` (`rfl`-equal to
`pqxdhAcceptSpec` and `Bug09.PqxdhAccept.pqxdhAcceptSpecWith`). -/
@[expose] def pqxdhAcceptSpecNoPre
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

/-- Lift a `noPre` `Pqxdh::accept` contract to `pqxdhAcceptSpecGen` for any `bobPre`. -/
theorem abiCallOk_pqxdhAccept_noPre_to_gen {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp}
    {preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool}
    {acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {sretPtr paramsPtr ctBoxPtr : BitVec 64} {dqP dqCt : Dfrac}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec ctBs : List (BitVec 8)}
    {ourOpkKp : Option KeyPair} {selfSess : Bool}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit addr ctx
      (pqxdhAcceptSpecNoPre preDecapsOk acceptEval heap block sretPtr paramsPtr ctBoxPtr
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail physNeed slotsNeed stackNeed)) :
    AbiCallOk onExit addr ctx
      (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre heap block sretPtr paramsPtr ctBoxPtr
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok (Nat.le_refl _)
    (fun _ => by
      dsimp only [pqxdhAcceptSpecGen, pqxdhAcceptSpecNoPre]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

/-- `spqr::initial_state` B2A `AbiSpec` parameterized by `minVer` (`1#32` or `0#32`). -/
@[expose] def spqrInitialStateB2AVerCallSpec (minVer : BitVec 32)
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed physBudget slotsBudget : Nat)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧ authKey.length = 32 ∧
      paramsPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      physBudget ≤ physAvail ∧ slotsBudget ≤ slotsAvail⌝ ∗
    SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
      maxJump 2000#32 1#32 1#32 minVer ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physBudget ≤ physAfter ∧ slotsAvail - slotsBudget ≤ slotsAfter⌝ ∗
      SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
        maxJump 2000#32 1#32 1#32 minVer ∗
      ptsToU64 sretPtr .full 0#64 ∗
      RustVecU8Own block (sretPtr + 8#64) .full (spqrInitB2A unauth authKey) ∗
      heap physAfter slotsAfter

end

/-! ## 2. Pure & Separation-Logic Packing Helpers -/

private theorem split32_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp [AtomSep.Pure.leBytes128_length]]

private theorem join32_16 (p p16 : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32)
    (h16 : p16 = p + 16#64 := by first | (rw [BitVec.add_assoc]; apply congrArg; decide) | rfl) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo p16 .full (leBytes128 (word128OfBytesLE bs 16))) = ptsTo p .full bs := by
  subst h16; exact (split32_16 h).symm

private theorem split48_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have hcat : leBytes128 (word128OfBytesLE bs 0) ++
      (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) = bs := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (show (bs.drop 32).length ≤ 16 by simp [h]),
        show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [← hcat]
  rw [ptsTo_append (by simp), show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp,
      ptsTo_append (by simp), show (leBytes128 (word128OfBytesLE bs 16)).length = 16 by simp]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_spqr_params_gen {ro470Bytes : List (BitVec 8)} {spqrMinVer : BitVec 32}
    (h470 : ro470Bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)))
    (p authPtr : BitVec 64) (pqrKey pad4 : List (BitVec 8))
    (maxJump : BitVec 32) (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (haNe : authPtr ≠ 0#64) (haBnd : authPtr.toNat + 32 ≤ 2 ^ 64)
    (hpqr32 : pqrKey.length = 32) :
    (ptsToU64 p .full authPtr ∗ ptsToU64 (p + 8#64) .full 32#64 ∗ ptsToU32 (p + 16#64) .full maxJump ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE ro470Bytes 0)) ∗
      ptsTo (p + 36#64) .full pad4 ∗ ptsTo authPtr .full pqrKey) ⊢
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 spqrMinVer := by
  have hro_len : ro470Bytes.length = 16 := by rw [h470]; simp
  have h470_128 : leBytes128 (word128OfBytesLE ro470Bytes 0) =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega), h470]
  rw [h470_128, show (32#64 : BitVec 64) = BitVec.ofNat 64 pqrKey.length by rw [hpqr32],
      ptsTo_append (by simp), show (leBytes32 2000#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp]
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hp, hpad4, haNe, by omega, by omega⟩, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_rustVecU8_fixed {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n) (hn : 0 < n) (hn63 : n < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢ RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ n); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen, show n ≠ 0 by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl n, hn63, hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem pack_sd0 {block : BitVec 64 → Nat → SepProp}
    {base oikBuf tikBuf rkBuf ekBuf pqBuf : BitVec 64} {pqCap : Nat}
    {ourIk theirIk : IdentityKey} {rk : List (BitVec 8)} {theirEk : PublicKey}
    {pqState scTail ppkTail pkbTail : List (BitVec 8)}
    (hbase344 : base.toNat + 344 ≤ 2 ^ 64)
    (hoik33 : ourIk.serialize.length = 33) (hoikNe : oikBuf ≠ 0#64) (hoikBnd : oikBuf.toNat + 33 ≤ 2 ^ 64)
    (htik33 : theirIk.serialize.length = 33) (htikNe : tikBuf ≠ 0#64) (htikBnd : tikBuf.toNat + 33 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hrkNe : rkBuf ≠ 0#64) (hrkBnd : rkBuf.toNat + 32 ≤ 2 ^ 64)
    (hek33 : theirEk.serialize.length = 33) (hekNe : ekBuf ≠ 0#64) (hekBnd : ekBuf.toNat + 33 ≤ 2 ^ 64)
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hscTail : scTail.length = 96) (hppkTail : ppkTail.length = 40) (hpkbTail : pkbTail.length = 24) :
    (ptsToU64 base .full 33#64 ∗ ptsToU64 (base + 8#64) .full oikBuf ∗
      ptsToU64 (base + 0x10#64) .full 33#64 ∗ ptsToU64 (base + 0x18#64) .full 33#64 ∗
      ptsToU64 (base + 0x20#64) .full tikBuf ∗ ptsToU64 (base + 0x28#64) .full 33#64 ∗
      ptsToU64 (base + 0x30#64) .full 32#64 ∗ ptsToU64 (base + 0x38#64) .full rkBuf ∗
      ptsTo (base + 0x40#64) .full (leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0)) ∗
      ptsToU64 (base + 0x50#64) .full 8#64 ∗ ptsToU64 (base + 0x58#64) .full 0#64 ∗
      ptsToU64 (base + 0x60#64) .full 33#64 ∗ ptsToU64 (base + 0x68#64) .full ekBuf ∗
      ptsToU64 (base + 0x70#64) .full 33#64 ∗
      ptsTo (base + 0x78#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x98#64) .full scTail ∗
      ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x100#64) .full ppkTail ∗
      ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x130#64) .full pkbTail ∗
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) ∗
      ptsTo oikBuf .full ourIk.serialize ∗ block oikBuf 33 ∗
      ptsTo tikBuf .full theirIk.serialize ∗ block tikBuf 33 ∗
      ptsTo rkBuf .full rk ∗ block rkBuf 32 ∗ ptsTo ekBuf .full theirEk.serialize ∗ block ekBuf 33 ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
        ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗ block pqBuf pqCap)) ⊢
    SessionStructureOwn block base .full (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) := by
  have hcst480 : leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0) = leBytes64 32#64 ++ leBytes64 0#64 := by decide
  have hcst490 : leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0) =
      leBytes32 4#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) := by decide
  have hsplit490 : ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) =
      (ptsToU32 (base + 0x148#64) .full 4#32 ∗ ptsToU32 (base + 0x14c#64) .full 0#32 ∗
        ptsToU32 (base + 0x150#64) .full 0#32 ∗ ptsToU32 (base + 0x154#64) .full 0#32) := by
    rw [hcst490, ptsTo_append (by simp), show (leBytes32 4#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hcst480, AtomSep.Pure.leBytes128_append, hsplit490,
      ← ptsToU64_pair_eq (base + 0x40#64), ← ptsToU64_pair_eq (base + 0x78#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hoik := pack_rustVecU8_fixed (block := block) (hdrPtr := base) (n := 33) (by omega) hoik33 (by decide) (by decide) hoikNe hoikBnd
  have htik := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x18#64) (n := 33) (by bv_omega) htik33 (by decide) (by decide) htikNe htikBnd
  have hrk := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x30#64) (n := 32) (by bv_omega) hrk32 (by decide) (by decide) hrkNe hrkBnd
  have hek := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x60#64) (n := 33) (by bv_omega) hek33 (by decide) (by decide) hekNe hekBnd
  have hrc : (ptsToU64 (base + 0x48#64) .full 0#64 ∗ ptsToU64 (base + 0x50#64) .full 8#64 ∗
      ptsToU64 (base + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn block (base + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; sep_perm
  have hpq : (ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (base + 0x80#64) .full pqBuf ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
        ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗ block pqBuf pqCap)) ⊢
      RustVecU8Own block (base + 0x78#64) .full pqState := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ pqCap); refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]; sep_perm
  have hsc : (ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x98#64) .full scTail) ⊢
      OptProtoChainOwn block (base + 0x90#64) .full none :=
    Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hscTail⟩, emp_sepConj]; sep_perm) (sepExists_intro _ scTail)
  have hppk : (ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x100#64) .full ppkTail) ⊢
      OptPendingPreKeyOwn block (base + 0xf8#64) .full none :=
    Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hppkTail⟩, emp_sepConj]; sep_perm) (sepExists_intro _ ppkTail)
  have hpkb : (ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x130#64) .full pkbTail) ⊢
      OptPendingKyberOwn block (base + 0x128#64) .full none :=
    Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hpkbTail⟩, emp_sepConj]; sep_perm) (sepExists_intro _ pkbTail)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik htik hrk hek
  dsimp only [SessionStructureOwn, protoSessionNew]
  rw [show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl, pure_eq_emp hbase344, emp_sepConj]
  sep_rw [hoik, htik, hrk, hrc, hek, hpq, hsc, hppk, hpkb]; sep_cancel

/-! ## 3. ProofLib V5 `Arm64EnvCtx`, `MidProg`, and Machine Linking -/

private def v4OfAbiSret1 (ccId : CallConvId) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId 1 (fun sret => fun | [x0] => abi.pre { x0 := x0, x8 := sret } | _ => ⌜False⌝)
    (fun sret => fun | [x0] => abi.post { x0 := x0, x8 := sret } {} | _ => ⌜False⌝)
private def v4OfAbiSret3 (ccId : CallConvId) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId 3 (fun sret => fun | [x0, x1, x2] => abi.pre { x0 := x0, x1 := x1, x2 := x2, x8 := sret } | _ => ⌜False⌝)
    (fun sret => fun | [x0, x1, x2] => abi.post { x0 := x0, x1 := x1, x2 := x2, x8 := sret } {} | _ => ⌜False⌝)
private def v4OfAbiGpr00 (ccId : CallConvId) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 0 0 (fun _ => abi.pre {}) (fun _ _ => abi.post {} {})
private def v4OfAbiGpr12 (ccId : CallConvId) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 2 (fun | [x0] => abi.pre { x0 := x0 } | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [x0], [r0, r1] => abi.post { x0 := x0 } { x0 := r0, x1 := r1 } | _, _ => ⌜False⌝)
private def v4OfAbiGpr21 (ccId : CallConvId) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1 (fun | [x0, x1] => abi.pre { x0 := x0, x1 := x1 } | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [x0, x1], [r0] => abi.post { x0 := x0, x1 := x1 } { x0 := r0 } | _, _ => ⌜False⌝)
private def v4OfInitBobSelf (sretPtr paramsPtr ourRatchetKpPtr : BitVec 64) (abi : AbiSpec) : V4CallSpec SepProp :=
  { cc := 0
    pre := fun args => ⌜args = [.int .w64 sretPtr, .int .w64 paramsPtr, .int .w64 ourRatchetKpPtr]⌝ ∗
      abi.pre { x8 := sretPtr, x0 := paramsPtr, x1 := ourRatchetKpPtr }
    post := fun _ rets => ⌜rets = []⌝ ∗ abi.post { x8 := sretPtr, x0 := paramsPtr, x1 := ourRatchetKpPtr } {} }

private def initBobSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr pqxdhAcceptSym
  | 1 => pl.atomAddr cst16_off470AtomId
  | 2 => pl.symAddr spqrInitialStateSym
  | 3 => pl.atomAddr str1_1_off62aAtomId
  | 4 => pl.symAddr "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"
  | 5 => pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner"
  | 6 => pl.atomAddr cst16_off4a0AtomId
  | 7 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 8 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 9 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 10 => pl.atomAddr cst16_off480AtomId
  | 11 => pl.atomAddr cst16_off490AtomId
  | 12 => pl.symAddr "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState17with_sender_chain"
  | 100 => pl.atomAddr initializeBobSessionAtom.id
  | _ => 0#64

private def initBobStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (acceptStackNeed : Nat) : SymId → Nat
  | 0 => acceptStackNeed
  | 2 => 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed
  | 7 => 32 + m.mallocStackNeed
  | 8 => 0
  | 9 => m.mallocStackNeed
  | 12 => sessionStateWithSenderChainStackNeed m
  | 100 => 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m)
  | _ => 0

private def initBobProg : MidProg :=
  MidProg.add MidProg.empty 100
    { fn := protoInitBobSession_l2, cc := 0
      abPred := FrameChunksAbLayout protoInitBobSession_hints.frameSize protoInitBobSession_hints.chunks }

private theorem ab0_mod16_of_layout {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout protoInitBobSession_hints.frameSize protoInitBobSession_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hsp0, habEq⟩
  have h0 : ab 0 = sp0 + BitVec.ofInt 64 (-768) := by rw [habEq]; rfl
  rw [h0]; bv_omega

section InitBobLink

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → Option KeyPair → Bool)
  (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → List (BitVec 8) → Option KeyPair →
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
  (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → Option KeyPair → Prop)
  (spqrMinVer : BitVec 32)
  (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
  (m : MallocngIface onExit pl)
  (paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
  (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
  (theirIk : IdentityKey) (theirEk : PublicKey) (kpkPub kpkSec ctBs : List (BitVec 8))
  (ourOpkKp : Option KeyPair) (selfSess : Bool)
  (physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)

private def initBobExtGen : Arm64EnvCtx :=
  { symAddr := initBobSymAddr pl, callConvs := protoInitBobSession_ccTable
    callsInd := fun _ _ _ => False
    calls := fun sym ccId s => match sym, ccId with
      | 0, 1 => ∃ sretAccPtr, s = v4OfAbiSret1 1 (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre
          m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
          kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed)
      | 2, 1 => ∃ pPtr aPtr sretP unauth aKey pa sa, s = v4OfAbiSret1 1 (spqrInitialStateB2AVerCallSpec
          spqrMinVer spqrInitB2A m.Heap m.Block (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr sretP .full .full unauth aKey pa sa)
      | 7, 3 => ∃ pkPtr pk pa sa, s = v4OfAbiGpr12 3 (publicKeySerializeSpec m pkPtr dqP pk pa sa)
      | 8, 4 => s = v4OfAbiGpr00 4 rustNoAllocShimSpec
      | 9, 5 => ∃ pa sa, s = v4OfAbiGpr21 5 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
      | 12, 6 => ∃ sretP selfP kpP ckP dqKp sd kp ck pa sa, s = v4OfAbiSret3 6 (sessionStateWithSenderChainSpec
          m.Heap m.Block sretP selfP kpP ckP dqKp .full sd kp ck pa sa
          sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed (sessionStateWithSenderChainStackNeed m))
      | _, _ => False }

private theorem initBobProgGen_linked {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_init : ∀ pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa))
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
          sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed)) :
    Arm64ProgLinked onExit ctx initBobProg
      (initBobExtGen preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed)
      (initBobStackOf m acceptStackNeed) .sysv := by
  have hExt : Arm64ExtSound onExit ctx
      (initBobExtGen preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed)
      (initBobStackOf m acceptStackNeed) .sysv := by
    intro sym ccId cc sig spec hCall hCc hSig
    dsimp only [initBobExtGen] at hCall hCc ⊢; split at hCall
    · rcases hCall with ⟨sretAccPtr, rfl⟩; change some (aapcs64Sret 1) = some cc at hCc; cases hCc
      refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) (haccept_ok sretAccPtr) <;>
        (dsimp [v4OfAbiSret1, mkV4SretSpec, readCallConvArgs, readCallConvRets, aapcs64Sret, pqxdhAcceptSpecGen]; exact Entails.rfl)
    · rcases hCall with ⟨pPtr, aPtr, sretP, unauth, aKey, pa, sa, rfl⟩; change some (aapcs64Sret 1) = some cc at hCc; cases hCc
      refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
        (hspqr_init pPtr aPtr sretP .full .full unauth aKey pa sa) <;>
        (dsimp [v4OfAbiSret1, mkV4SretSpec, readCallConvArgs, readCallConvRets, aapcs64Sret, spqrInitialStateB2AVerCallSpec]; exact Entails.rfl)
    · rcases hCall with ⟨pkPtr, pk, pa, sa, rfl⟩; change some (aapcs64CallConv 1 2 0 0 false) = some cc at hCc; cases hCc
      refine abiCallOk_seam_fnSpecAt hSig
        (by change (publicKeySerializeSpec m pkPtr dqP pk pa sa).stackNeed ≤ 32 + m.mallocStackNeed; dsimp [publicKeySerializeSpec]; omega)
        (fun _ => ?_) (fun _ _ => ?_) (public_key_serialize_sym_ok m pkPtr dqP pk pa sa hpl rt hcore hrt hm) <;>
        (dsimp [v4OfAbiGpr12, mkV4GprSpec, readCallConvArgs, readCallConvRets, aapcs64CallConv, publicKeySerializeSpec]; exact Entails.rfl)
    · subst hCall; change some (aapcs64CallConv 0 0 0 0 false) = some cc at hCc; cases hCc
      refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) (rt.rust_no_alloc_shim_ok hrt) <;>
        (dsimp [v4OfAbiGpr00, mkV4GprSpec, readCallConvArgs, readCallConvRets, aapcs64CallConv, rustNoAllocShimSpec]; exact Entails.rfl)
    · rcases hCall with ⟨pa, sa, rfl⟩; change some (aapcs64CallConv 2 1 0 0 false) = some cc at hCc; cases hCc
      refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) (rt.rust_alloc_ok m pa sa hrt hm) <;>
        (dsimp [v4OfAbiGpr21, mkV4GprSpec, readCallConvArgs, readCallConvRets, aapcs64CallConv, rdlAllocSpec]; exact Entails.rfl)
    · rcases hCall with ⟨sretP, selfP, kpP, ckP, dqKp, sd, kp, ck, pa, sa, rfl⟩; change some (aapcs64Sret 3) = some cc at hCc; cases hCc
      refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
        (session_state_with_sender_chain_sym_ok m sretP selfP kpP ckP dqKp .full sd kp ck pa sa
          sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
          (sessionStateWithSenderChainStackNeed m) hpl rt hcore hsess hdrop hrt hm (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) <;>
        (dsimp [v4OfAbiSret3, mkV4SretSpec, readCallConvArgs, readCallConvRets, aapcs64Sret, sessionStateWithSenderChainSpec]; exact Entails.rfl)
    · exact False.elim hCall
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded initializeBobSessionAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers initializeBobSessionAtom.id))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl (fun envCtx hSym _ hConvs hCalls => ?_)
  have hmax : ∀ d ∈ protoInitBobSession_hints.callees,
      initBobStackOf m acceptStackNeed d.sym ≤ Nat.max acceptStackNeed (initBobPostAcceptSubStack m) := by
    intro d hd
    have h1 : acceptStackNeed ≤ Nat.max acceptStackNeed (initBobPostAcceptSubStack m) := Nat.le_max_left _ _
    have h2 : initBobPostAcceptSubStack m ≤ Nat.max acceptStackNeed (initBobPostAcceptSubStack m) := Nat.le_max_right _ _
    have h3 : 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ initBobPostAcceptSubStack m := Nat.le_max_left _ _
    have h4 : sessionStateWithSenderChainStackNeed m ≤ initBobPostAcceptSubStack m := Nat.le_max_right _ _
    have h5 : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed m.reallocStackNeed := Nat.le_max_left _ _
    simp only [protoInitBobSession_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [initBobStackOf] <;> omega
  refine protoInitBobSession_lowerSoundWith onExit pl ctx envCtx
    (Nat.max acceptStackNeed (initBobPostAcceptSubStack m)) (fun d => initBobStackOf m acceptStackNeed d.sym)
    hcode hven hmax ?_ ?_ ?_
  · intro desc calleeCc sig spec hd hcc hsig hcall
    simp only [protoInitBobSession_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨rfl, ?_⟩
      simpa [hSym, initBobExtGen, initBobSymAddr, pqxdhAcceptSym, spqrInitialStateSym,
        AtomSep.ObjLink.LinkPlacement.resolveTarget] using hCalls _ _ _ _ _ hcc hsig hcall
  · intro desc hd
    simp only [protoInitBobSession_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp [hSym, initBobExtGen, initBobSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · intro desc hd
    simp only [protoInitBobSession_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp [hSym, initBobExtGen, initBobSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]

end InitBobLink

private theorem csinv_maxJump (selfSess : Bool) :
    (if (BitVec.zeroExtend 32 (if selfSess = true then 1#8 else 0#8) == 0#32) = true then 25000#32
      else 4294967295#32) =
      (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess <;> decide

/-! ## 4. Hoisted `MidProg` Block Proofs -/

private abbrev initBobWpOps (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) :=
  ProofLib.V4.wpOps (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o))
    .erased ext {} ab (fun o _ => onExit o)

private abbrev initBobWpBlk (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :=
  wpBlockTerm (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o))
    .erased ext {} protoInitBobSession_l2 ab
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoInitBobSession_l2.allocas ab ∗ post rets))
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoInitBobSession_l2.allocas ab ∗ post rets))
    (fun o _ => onExit o)

private theorem elim_ex_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q :=
  ProofLib.Core.V5.entails_unpack_exists_left (L := AtomSep.IPM.instIpmLogicAtomSep) h
private theorem elim_pure_l {φ : Prop} {R Q : SepProp} (h : φ → R ⊢ Q) : (⌜φ⌝ ∗ R) ⊢ Q :=
  AtomSep.pure_sepConj_elim_left h
private theorem elim_pure_mid {A : SepProp} {φ : Prop} {B C D Q : SepProp}
    (h : φ → ((A ∗ B ∗ C) ∗ D) ⊢ Q) : ((A ∗ (⌜φ⌝ ∗ B) ∗ C) ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ⌝ ∗ ((A ∗ B ∗ C) ∗ D)) (elim_pure_l h)
private theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} (n : Nat) (h : bs.length = n := by simp) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst h; exact ptsTo_uninit_of_full a bs
private theorem bupd_merge {P1 P2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (h1 : P1 ⊢ |==> ptsToUninit a1 n1) (h2 : P2 ⊢ |==> ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1 := by first | (rw [BitVec.add_assoc]; apply congrArg; decide) | rfl)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (P1 ∗ P2) ⊢ |==> ptsToUninit a1 (n1 + n2) := by
  subst ha
  refine Entails.trans (ProofLib.Core.V5.bupd_sepConj_mono (L := AtomSep.IPM.instIpmLogicAtomSep) h1 h2) ?_
  change (|==> (ptsToUninit a1 n1 ∗ ptsToUninit (a1 + BitVec.ofNat 64 n1) n2)) ⊢ _
  rw [← ptsToUninit_add h64]; exact Entails.rfl
private theorem elim_bupd_store {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {a v : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> initBobWpOps onExit ext ab (.store w a v :: rest) env k) :
    Pre ⊢ initBobWpOps onExit ext ab (.store w a v :: rest) env k :=
  Entails.trans h (@AtomSep.IPM.ElimBupd.elim_bupd SepProp
    (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o)).logic _
    (ProofLib.Core.V5.instElimBupdWpOpsStore ..))
private theorem elim_bupd_call {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {avs : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> initBobWpOps onExit ext ab (.call sym cc avs :: rest) env k) :
    Pre ⊢ initBobWpOps onExit ext ab (.call sym cc avs :: rest) env k :=
  Entails.trans h (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..))

private theorem step_pk_ser_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dqP : Dfrac} {pkPtr : BitVec 64} {pk : PublicKey} {pa sa : Nat}
    {argVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (hCall7 : ext.calls 7 3 (v4OfAbiGpr12 3 (publicKeySerializeSpec m pkPtr dqP pk pa sa)))
    (hArg : ProofLib.V4.envGet env argVar = .int .w64 pkPtr)
    (hpa : mallocPhysCost 33 ≤ pa) (hsa : mallocSlotsCost 33 ≤ sa)
    (hk : ∀ buf : BitVec 64, pk.serialize.length = 33 → buf ≠ 0#64 → buf.toNat + 33 ≤ 2 ^ 64 →
      (PublicKeyAt pkPtr dqP pk ∗ ptsTo buf .full pk.serialize ∗ m.Block buf 33 ∗
        m.Heap (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33) ∗ F) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) rest ([.int .w64 33#64, .int .w64 buf] ++ env) k) :
    (PublicKeyAt pkPtr dqP pk ∗ m.Heap pa sa ∗ F) ⊢
    initBobWpOps onExit ext ab (.call 7 3 [argVar] :: rest) env k := by
  refine ProofLib.Core.V5.wpProgOps_call_ext (A := arm64V4Arch) (F := F) rfl hCall7 ?_ fun rets => ?_
  · dsimp only [v4OfAbiGpr12, mkV4GprSpec, ProofLib.V4.envGetList, List.map]; rw [hArg]
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, publicKeySerializeSpec]
    change _ ⊢ (_ ∗ F)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (sepConj_mono_left F (pure_sepConj_intro_left ⟨rfl, hpa, hsa⟩ Entails.rfl))
  dsimp only [v4OfAbiGpr12, mkV4GprSpec, ProofLib.V4.envGetList, List.map]; rw [hArg]
  rcases rets with _ | ⟨⟨w0, buf⟩ | _ | _ | _, rrest⟩ <;> try exact elim_pure_l False.elim
  cases w0 <;> try exact elim_pure_l False.elim
  rcases rrest with _ | ⟨⟨w1, len⟩ | _ | _ | _, rrest2⟩ <;> try exact elim_pure_l False.elim
  cases w1 <;> try exact elim_pure_l False.elim
  cases rrest2 <;> try exact elim_pure_l False.elim
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, publicKeySerializeSpec, BoxSliceRegsOwn]
  change ((PublicKeyAt pkPtr dqP pk ∗ (⌜_⌝ ∗ _) ∗ _) ∗ F) ⊢ _
  have h33 : pk.serialize.length = 33 := by simp [PublicKey.serialize, pk.bytes.toList_length]
  refine elim_pure_mid fun ⟨_, hne, hbnd, hlen⟩ => ?_
  rw [h33] at hbnd hlen ⊢; simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  change _ = (33#64 : BitVec 64) at hlen; subst hlen
  exact Entails.trans (by sep_perm) (hk buf h33 hne hbnd)

private theorem step_rdl_alloc32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {pa sa : Nat} {vSz vAl : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (hCall9 : ext.calls 9 5 (v4OfAbiGpr21 5 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)))
    (hSz : ProofLib.V4.envGet env vSz = .int .w64 32#64) (hAl : ProofLib.V4.envGet env vAl = .int .w64 1#64)
    (hpa : mallocPhysCost 32 ≤ pa) (hsa : mallocSlotsCost 32 ≤ sa)
    (hk : ∀ rkBuf : BitVec 64, rkBuf ≠ 0#64 → rkBuf.toNat + 32 ≤ 2 ^ 64 →
      (ptsToUninit rkBuf 32 ∗ m.Block rkBuf 32 ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ F) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) rest ([.int .w64 rkBuf] ++ env) k) :
    (m.Heap pa sa ∗ F) ⊢
    initBobWpOps onExit ext ab (.call 9 5 [vSz, vAl] :: rest) env k := by
  refine ProofLib.Core.V5.wpProgOps_call_ext (A := arm64V4Arch) (F := F) rfl hCall9 ?_ fun rets => ?_
  · dsimp only [v4OfAbiGpr21, mkV4GprSpec, ProofLib.V4.envGetList, List.map]; rw [hSz, hAl]
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec]; change _ ⊢ (_ ∗ F)
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide, hpa, hsa⟩ Entails.rfl)
  dsimp only [v4OfAbiGpr21, mkV4GprSpec, ProofLib.V4.envGetList, List.map]; rw [hSz, hAl]
  rcases rets with _ | ⟨⟨w0, rkBuf⟩ | _ | _ | _, rrest⟩ <;> try exact elim_pure_l False.elim
  cases w0 <;> try exact elim_pure_l False.elim
  cases rrest <;> try exact elim_pure_l False.elim
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec]; change (_ ∗ _) ⊢ _
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨hrkNe, _, _, hrkBnd⟩ => ?_)
  have hrk32_eq : (32#64 : BitVec 64).toNat = 32 := rfl; rw [hrk32_eq] at hrkBnd ⊢
  exact Entails.trans (by sep_perm) (hk rkBuf hrkNe hrkBnd)

private theorem step_sret1_call {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {abi : AbiSpec}
    (sret a0 : BitVec 64) {args : List Val} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    (hCall : ext.calls sym cc (v4OfAbiSret1 cc abi)) (hArgs : args = [.int .w64 a0, .int .w64 sret])
    (hPre : Pre ⊢ abi.pre { x0 := a0, x8 := sret })
    (hPost : (abi.post { x0 := a0, x8 := sret } {} ∗ F) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) rest env k)
    (hNotIn : initBobProg.fns sym = none := by rfl) :
    (Pre ∗ F) ⊢ ProofLib.Core.V5.wpProgCall (A := arm64V4Arch) .erased initBobProg ext {} (fun o _ => onExit o)
      sym cc args (fun rets => initBobWpOps onExit ext ab rest (rets.reverse ++ env) k) := by
  subst hArgs
  refine ProofLib.Core.V5.wpProgCall_ext (A := arm64V4Arch) (F := F) hNotIn hCall
    (by dsimp [v4OfAbiSret1, mkV4SretSpec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]; exact sepConj_mono_left F hPre)
    fun rets => ?_
  cases rets <;> dsimp [v4OfAbiSret1, mkV4SretSpec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
  · exact hPost
  · exact elim_pure_l False.elim

private theorem step_sret3_call {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {abi : AbiSpec}
    (sret a0 a1 a2 : BitVec 64) {args : List Val} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    (hCall : ext.calls sym cc (v4OfAbiSret3 cc abi))
    (hArgs : args = [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 sret])
    (hPre : Pre ⊢ abi.pre { x0 := a0, x1 := a1, x2 := a2, x8 := sret })
    (hPost : (abi.post { x0 := a0, x1 := a1, x2 := a2, x8 := sret } {} ∗ F) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o))
        .erased ext {} ab (fun o _ => onExit o) rest env k)
    (hNotIn : initBobProg.fns sym = none := by rfl) :
    (Pre ∗ F) ⊢ ProofLib.Core.V5.wpProgCall (A := arm64V4Arch) .erased initBobProg ext {} (fun o _ => onExit o)
      sym cc args (fun rets => initBobWpOps onExit ext ab rest (rets.reverse ++ env) k) := by
  subst hArgs
  refine ProofLib.Core.V5.wpProgCall_ext (A := arm64V4Arch) (F := F) hNotIn hCall
    (by dsimp [v4OfAbiSret3, mkV4SretSpec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]; exact sepConj_mono_left F hPre)
    fun rets => ?_
  cases rets <;> dsimp [v4OfAbiSret3, mkV4SretSpec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
  · exact hPost
  · exact elim_pure_l False.elim

section InitBobBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
  {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {sretPtr ourRatchetKpPtr paramsPtr : BitVec 64}
  {dqP dqRkp : Dfrac} {post : List Val → SepProp}

private theorem initBob_block1_err
    {block : BitVec 64 → Nat → SepProp} {rv : LibsignalBinary.Proofs.Protocol.DefsLayout.SpeRuntimeVal}
    {pad4 pad48 : List (BitVec 8)} {R : SepProp}
    (hab0 : (ab 0).toNat + 672 ≤ 2 ^ 64) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) (hpad48 : pad48.length = 48)
    (hk : (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv ∗ R) ⊢ post []) :
    (ptsToUninit (ab 0) 280 ∗ ptsToU32 (ab 0 + 280#64) .full 1#32 ∗ ptsTo (ab 0 + 284#64) .full pad4 ∗
      SignalProtocolErrorValOwn block (ab 0 + 288#64) .full rv ∗ ptsTo (ab 0 + 336#64) .full pad48 ∗
      ptsToUninit (ab 0 + 384#64) 288 ∗ ptsToUninit sretPtr 56 ∗ R) ⊢
    initBobWpBlk onExit ext ab post 1 [.int .w64 sretPtr, .int .w64 (ab 0 + 280#64)] := by
  have hreloc := reloc_speVal_and_ne_neg2 block rv (ab 0 + 288#64) (sretPtr + 8#64) (by bv_omega)
  refine Entails.trans (by sep_rw [hreloc]; exact Entails.rfl) ?_
  refine elim_ex_l fun errBs => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨herrBsLen, _⟩ => ?_)
  rw [split48_16 herrBsLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split (ab 0) into [4, 16, 16, 16, 228]
  prog_alloca_split sretPtr into [8, 16, 16, 16]
  dsimp only [initBobWpBlk]; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
  have hjoin : (ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
      ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE errBs 32))) = ptsTo (sretPtr + 8#64) .full errBs := by
    rw [split48_16 (p := sretPtr + 8#64) herrBsLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_rw [hjoin]; exact Entails.rfl) ?_
  have hmp := AtomSep.sepImp_mp (ptsTo (sretPtr + 8#64) .full errBs)
    (SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv)
  refine Entails.trans (by sep_rw [hmp]; exact Entails.rfl) ?_
  prog_enter; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]; prog_reclaim
  have hniche : ptsTo sretPtr .full (leBytes64 18446744073709551615#64) = ptsToU64 sretPtr .full vecNoneNicheWord := rfl
  rw [hniche]; exact Entails.trans (by sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem initBob_block2_ok
    {ro470Bytes : List (BitVec 8)} {spqrMinVer : BitVec 32}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    {rk pqrKey : List (BitVec 8)} {ck : ChainKey} {selfSess : Bool} {pa1 sa1 : Nat} {R : SepProp}
    (h470_eq : ro470Bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)))
    (hSym1 : ext.symAddr 1 = pl.atomAddr cst16_off470AtomId)
    (hCall2 : ext.calls 2 1 (v4OfAbiSret1 1 (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A m.Heap m.Block
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
      (ab 0 + 280#64) (ab 0 + 192#64) (ab 0) .full .full selfSess pqrKey pa1 sa1)))
    (hab0_al : (ab 0).toNat % 16 = 0) (hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32) (hpa1 : 1572864 ≤ pa1) (hsa1 : 384 ≤ sa1)
    (hk : ∀ pa2 sa2 : Nat, pa1 - 1572864 ≤ pa2 → sa1 - 384 ≤ sa2 →
      (ptsToU64 (ab 0) .full 0#64 ∗ RustVecU8Own m.Block (ab 0 + 8#64) .full (spqrInitB2A selfSess pqrKey) ∗
        ptsToUninit (ab 0 + 32#64) 80 ∗ ptsTo (ab 0 + 112#64) .full rk ∗
        ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗ ptsToU32 (ab 0 + 176#64) .full ck.index ∗
        ptsToUninit (ab 0 + 180#64) 12 ∗
        SpqrRawParamsOwn (ab 0 + 280#64) (ab 0 + 192#64) .full .full pqrKey
          (if selfSess then 0xffffffff#32 else 25000#32) 2000#32 1#32 1#32 spqrMinVer ∗
        ptsToUninit (ab 0 + 224#64) 56 ∗ ptsToUninit (ab 0 + 320#64) 64 ∗
        ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
        ptsTo (pl.atomAddr cst16_off470AtomId) .discarded (leBytes128 (word128OfBytesLE ro470Bytes 0)) ∗
        m.Heap pa2 sa2 ∗ R) ⊢
      initBobWpBlk onExit ext ab post 4
        [.int .w64 sretPtr, .int .w64 ourRatchetKpPtr, .int .w64 paramsPtr, .int .w64 (ab 0 + 280#64), .int .w64 (ab 0)]) :
    (ptsToUninit (ab 0) 280 ∗ ptsToU32 (ab 0 + 280#64) .full 0#32 ∗ ptsTo (ab 0 + 284#64) .full rk ∗
      ptsTo (ab 0 + 316#64) .full pqrKey ∗ ptsTo (ab 0 + 348#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ab 0 + 380#64) .full ck.index ∗ ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (pl.atomAddr cst16_off470AtomId) .discarded (leBytes128 (word128OfBytesLE ro470Bytes 0)) ∗
      m.Heap pa1 sa1 ∗ R) ⊢
    initBobWpBlk onExit ext ab post 2
      [.int .w64 sretPtr, .int .w64 ourRatchetKpPtr, .int .w64 paramsPtr, .int .w64 (ab 0 + 280#64), .int .w64 (ab 0 + 672#64)] := by
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  rw [split32_16 hrk32, split32_16 hpqr32, split32_16 hck32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 4, 12, 16, 16, 16, 16, 4, 12, 16, 16, 56]
  dsimp only [initBobWpBlk]; prog_steps
  have hrec104 : (ptsToU32 (ab 0 + 280#64) .full 0#32 ∗ ptsTo (ab 0 + 284#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
      ptsTo (ab 0 + 300#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗ ptsTo (ab 0 + 316#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗
      ptsTo (ab 0 + 332#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗ ptsTo (ab 0 + 348#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
      ptsTo (ab 0 + 364#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗ ptsToU32 (ab 0 + 380#64) .full ck.index) ⊢
      |==> ptsToUninit (ab 0 + 280#64) 104 :=
    bupd_merge (bupd_u 4) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16)
      (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_u 4)))))))
  refine elim_bupd_store ?_; sep_rw [hrec104]; refine Entails.trans ?_ (bupd_intro _)
  prog_alloca_split (ab 0 + 280#64) into [8, 8, 4, 16, 4, 64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps
  rw [show (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o)).symAddr ext 1 =
      pl.atomAddr cst16_off470AtomId from hSym1]; prog_steps
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt]
  have hrec0 : (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE rk 16))) ⊢ |==> ptsToUninit (ab 0) 32 := bupd_merge (bupd_u 16) (bupd_u 16)
  have hrec32 : (ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗ ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗ ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗
      ptsTo (ab 0 + 96#64) .full (leBytes32 ck.index) ∗ ptsToUninit (ab 0 + 100#64) 12) ⊢ |==> ptsToUninit (ab 0 + 32#64) 80 :=
    bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 4) (bupd_intro _)))))
  refine elim_bupd_call ?_; sep_rw [hrec0, hrec32]; refine Entails.trans ?_ (bupd_intro _)
  dsimp only [progArch]; refine ProofLib.Core.V5.wpOps_midCall (A := arm64V4Arch) ?_
  prog_materialize (ab 0 + 316#64); intro pad4_spqr hpad4_spqr
  rw [csinv_maxJump selfSess]
  have hpack_spqr := pack_spqr_params_gen h470_eq (ab 0 + 280#64) (ab 0 + 192#64) pqrKey pad4_spqr
    (if selfSess then 0xffffffff#32 else 25000#32) (by bv_omega) hpad4_spqr (by bv_omega) (by bv_omega) hpqr32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_spqr
  refine Entails.trans (by sep_rw [join32_16 (ab 0 + 112#64) (ab 0 + 128#64) hrk32,
    join32_16 (ab 0 + 144#64) (ab 0 + 160#64) hck32, join32_16 (ab 0 + 192#64) (ab 0 + 208#64) hpqr32]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_rw [hpack_spqr]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (SpqrRawParamsOwn (ab 0 + 280#64) (ab 0 + 192#64) .full .full pqrKey
        (if selfSess then 0xffffffff#32 else 25000#32) 2000#32 1#32 1#32 spqrMinVer ∗
       ptsToUninit (ab 0) 32 ∗ m.Heap pa1 sa1) ∗ _)
    (step_sret1_call (ab 0) (ab 0 + 280#64) hCall2 rfl
      (by dsimp only [spqrInitialStateB2AVerCallSpec]
          exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hpqr32, by bv_omega, by bv_omega, by bv_omega, hpa1, hsa1⟩ Entails.rfl) ?_)
  dsimp only [spqrInitialStateB2AVerCallSpec]
  refine elim_ex_l fun pa2 => elim_ex_l fun sa2 => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨hpa2_lo, hsa2_lo⟩ => ?_)
  prog_steps 4
  exact Entails.trans (by sep_perm) (hk pa2 sa2 hpa2_lo hsa2_lo)

set_option maxHeartbeats 600000 in
private theorem initBob_block45_ok
    {spqrMinVer : BitVec 32}
    {ourIk theirIk : IdentityKey} {theirEk : PublicKey} {ourRatchetKp : KeyPair}
    {rk pqrKey pqState tail288 : List (BitVec 8)} {ck : ChainKey} {maxJump : BitVec 32}
    {pa2 sa2 : Nat} {R : SepProp}
    (hSym10 : ext.symAddr 10 = pl.atomAddr cst16_off480AtomId)
    (hSym11 : ext.symAddr 11 = pl.atomAddr cst16_off490AtomId)
    (hCall7 : ∀ pkPtr pk pa sa, ext.calls 7 3 (v4OfAbiGpr12 3 (publicKeySerializeSpec m pkPtr dqP pk pa sa)))
    (hCall8 : ext.calls 8 4 (v4OfAbiGpr00 4 rustNoAllocShimSpec))
    (hCall9 : ∀ pa sa, ext.calls 9 5 (v4OfAbiGpr21 5 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)))
    (hCall12 : ∀ pa sa, ext.calls 12 6 (v4OfAbiSret3 6 (sessionStateWithSenderChainSpec m.Heap m.Block
      sretPtr (ab 0 + 280#64) ourRatchetKpPtr (ab 0 + 144#64) dqRkp .full
      (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) ourRatchetKp ck pa sa
      sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed (sessionStateWithSenderChainStackNeed m))))
    (hab0_al : (ab 0).toNat % 16 = 0) (hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (htail288 : tail288.length = 288) (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32)
    (hpa2 : 3 * mallocPhysCost 33 + mallocPhysCost 32 + sessionStateWithSenderChainPhysNeed ≤ pa2)
    (hsa2 : 3 * mallocSlotsCost 33 + mallocSlotsCost 32 + sessionStateWithSenderChainSlotsNeed ≤ sa2)
    (hk : ∀ pa7 sa7 : Nat,
      pa2 - 3 * mallocPhysCost 33 - mallocPhysCost 32 - sessionStateWithSenderChainPhysNeed ≤ pa7 →
      sa2 - 3 * mallocSlotsCost 33 - mallocSlotsCost 32 - sessionStateWithSenderChainSlotsNeed ≤ sa7 →
      (SessionStructureOwn m.Block sretPtr .full
          { protoSessionNew 4#8 ourIk theirIk rk theirEk pqState with
            senderChain := some {
              senderRatchetKey := ourRatchetKp.publicKey.serialize
              senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
              chainKey := some (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey ck)
              messageKeys := [] } } ∗
        PublicKeyAt paramsPtr dqP ourIk.publicKey ∗ PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
        PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗ KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa7 sa7 ∗ R) ⊢ post []) :
    (RustVecU8Own m.Block (ab 0 + 8#64) .full pqState ∗
      SpqrRawParamsOwn (ab 0 + 280#64) (ab 0 + 192#64) .full .full pqrKey maxJump 2000#32 1#32 1#32 spqrMinVer ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 32#64) 80 ∗
      ptsTo (ab 0 + 112#64) .full rk ∗ ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ab 0 + 176#64) .full ck.index ∗ ptsToUninit (ab 0 + 180#64) 12 ∗
      ptsToUninit (ab 0 + 224#64) 56 ∗ ptsToUninit (ab 0 + 320#64) 64 ∗ ptsToUninit (ab 0 + 384#64) 288 ∗
      ptsToUninit sretPtr 56 ∗ ptsTo (sretPtr + 56#64) .full tail288 ∗
      PublicKeyAt paramsPtr dqP ourIk.publicKey ∗ PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
      PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗ KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
      ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes ∗ m.Heap pa2 sa2 ∗ R) ⊢
    initBobWpBlk onExit ext ab post 4
      [.int .w64 sretPtr, .int .w64 ourRatchetKpPtr, .int .w64 paramsPtr, .int .w64 (ab 0 + 280#64), .int .w64 (ab 0)] := by
  dsimp only [RustVecU8Own]
  refine elim_ex_l fun pqCap => elim_ex_l fun pqBuf => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrRawParamsOwn (ab 0 + 280#64) (ab 0 + 192#64) .full .full pqrKey maxJump 2000#32 1#32 1#32 spqrMinVer ∗ _) ?_
  dsimp only [SpqrRawParamsOwn]
  refine elim_ex_l fun spqrPad4 => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
    (elim_pure_l fun ⟨_, hspqrPad4, _, _, _⟩ => ?_)
  simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  have hpq_pair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (ab 0 + 16#64) .full pqBuf) =
      ptsTo (ab 0 + 8#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) := by
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0 + 8#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_rw [hpq_pair]; exact Entails.rfl) ?_; dsimp only [initBobWpBlk]; prog_steps
  have hrec32 : (ptsToU64 (ab 0) .full 0#64 ∗ ptsTo (ab 0 + 8#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pqState.length)) ⊢ |==> ptsToUninit (ab 0) 32 :=
    bupd_merge (bupd_u 8) (bupd_merge (bupd_u 16) (bupd_u 8))
  have hrec392 : (ptsToU64 (ab 0 + 280#64) .full (ab 0 + 192#64) ∗ ptsToU64 (ab 0 + 288#64) .full (BitVec.ofNat 64 pqrKey.length) ∗
      ptsToU32 (ab 0 + 296#64) .full maxJump ∗ ptsToU32 (ab 0 + 300#64) .full 2000#32 ∗ ptsToU32 (ab 0 + 304#64) .full 1#32 ∗
      ptsToU32 (ab 0 + 308#64) .full 1#32 ∗ ptsToU32 (ab 0 + 312#64) .full spqrMinVer ∗ ptsTo (ab 0 + 316#64) .full spqrPad4 ∗
      ptsToUninit (ab 0 + 320#64) 64 ∗ ptsToUninit (ab 0 + 384#64) 288) ⊢ |==> ptsToUninit (ab 0 + 280#64) 392 :=
    bupd_merge (bupd_u 8) (bupd_merge (bupd_u 8) (bupd_merge (bupd_u 4) (bupd_merge (bupd_u 4) (bupd_merge (bupd_u 4)
      (bupd_merge (bupd_u 4) (bupd_merge (bupd_u 4) (bupd_merge (bupd_u 4 hspqrPad4) (bupd_merge (bupd_intro _) (bupd_intro _)))))))))
  refine elim_bupd_store ?_; sep_rw [hrec32, hrec392]; refine Entails.trans ?_ (bupd_intro _)
  prog_alloca_split (ab 0) into [16, 8, 8]; prog_steps
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt paramsPtr dqP ourIk.publicKey ∗ m.Heap pa2 sa2 ∗ _)
    (step_pk_ser_call (hCall7 paramsPtr ourIk.publicKey pa2 sa2) rfl (by clear * - hpa2; omega) (by clear * - hsa2; omega)
      fun oikBuf hoik33 hoikNe hoikBnd => ?_)
  prog_steps
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
      m.Heap (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33) ∗ _)
    (step_pk_ser_call (hCall7 (paramsPtr + 128#64) theirIk.publicKey _ _) rfl (by clear * - hpa2; omega)
      (by clear * - hsa2; omega) fun tikBuf htik33 htikNe htikBnd => ?_)
  prog_steps; prog_ext_call! hCall8 => _; rw [emp_sepConj]; prog_steps
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap (pa2 - mallocPhysCost 33 - mallocPhysCost 33)
      (sa2 - mallocSlotsCost 33 - mallocSlotsCost 33) ∗ _)
    (step_rdl_alloc32 (hCall9 _ _) rfl rfl (by clear * - hpa2; omega) (by clear * - hsa2; omega) fun rkBuf hrkNe hrkBnd => ?_)
  prog_steps 1; prog_term; prog_branch_false by simp [hrkNe]
  rw [split32_16 (p := ab 0 + 112#64) hrk32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split rkBuf into [16, 16]; prog_steps
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
      m.Heap (pa2 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32)
             (sa2 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32) ∗ _)
    (step_pk_ser_call (hCall7 (paramsPtr + 160#64) theirEk _ _) rfl (by clear * - hpa2; omega)
      (by clear * - hsa2; omega) fun ekBuf hek33 hekNe hekBnd => ?_)
  clear hCall7 hCall8 hCall9 hrec32 hrec392 hpq_pair; prog_steps
  rw [show (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o)).symAddr ext 10 =
      pl.atomAddr cst16_off480AtomId from hSym10]; clear hSym10; prog_steps
  prog_alloca_split (ab 0 + 280#64) into
    [8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 8, 8, 16, 8, 8, 96, 8, 40, 8, 24, 16, 48]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps
  rw [show (progArch arm64V4Arch .erased initBobProg ext {} (fun o _ => onExit o)).symAddr ext 11 =
      pl.atomAddr cst16_off490AtomId from hSym11]; clear hSym11; prog_steps
  rw [show Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off480Atom.bytes)) =
        Val.v128 (word128OfBytesLE cst16_off480Atom.bytes 0) by decide,
      show Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off490Atom.bytes)) =
        Val.v128 (word128OfBytesLE cst16_off490Atom.bytes 0) by decide]
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
  have hsret_reclaim : (ptsToUninit sretPtr 56 ∗ ptsTo (sretPtr + 56#64) .full tail288) ⊢ |==> ptsToUninit sretPtr 344 :=
    bupd_merge (bupd_intro _) (bupd_u 288 htail288)
  refine elim_bupd_call ?_; sep_rw [hsret_reclaim]; refine Entails.trans ?_ (bupd_intro _)
  dsimp only [progArch]; refine ProofLib.Core.V5.wpOps_midCall (A := arm64V4Arch) ?_
  prog_materialize (ab 0 + 432#64); intro scTail hscTail
  prog_materialize (ab 0 + 536#64); intro ppkTail hppkTail
  prog_materialize (ab 0 + 584#64); intro pkbTail hpkbTail
  have hpack_s := pack_sd0 (block := m.Block) (base := ab 0 + 280#64) (oikBuf := oikBuf) (tikBuf := tikBuf) (rkBuf := rkBuf)
    (ekBuf := ekBuf) (pqBuf := pqBuf) (pqCap := pqCap) (ourIk := ourIk) (theirIk := theirIk) (rk := rk) (theirEk := theirEk)
    (pqState := pqState) (scTail := scTail) (ppkTail := ppkTail) (pkbTail := pkbTail)
    (by bv_omega) hoik33 hoikNe hoikBnd htik33 htikNe htikBnd hrk32 hrkNe hrkBnd
    hek33 hekNe hekBnd hpqLe hpq63 hpqNe hpqBnd hscTail hppkTail hpkbTail
  simp only [BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord] at hpack_s
  have hpack_ck : (ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ab 0 + 176#64) .full ck.index) ⊢ ChainKeyAt (ab 0 + 144#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Entails.trans (by sep_rw [join32_16 rkBuf (rkBuf + 16#64) hrk32 rfl]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_rw [hpack_s, hpack_ck]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit sretPtr 344 ∗
       SessionStructureOwn m.Block (ab 0 + 280#64) .full (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) ∗
       KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗ ChainKeyAt (ab 0 + 144#64) .full ck ∗
       m.Heap (pa2 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32 - mallocPhysCost 33)
              (sa2 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32 - mallocSlotsCost 33)) ∗ _)
    (step_sret3_call sretPtr (ab 0 + 280#64) ourRatchetKpPtr (ab 0 + 144#64)
      (hCall12 (pa2 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32 - mallocPhysCost 33)
               (sa2 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32 - mallocSlotsCost 33)) rfl
      (by dsimp only [sessionStateWithSenderChainSpec]
          exact pure_sepConj_intro_left ⟨rfl, by bv_omega, rfl, by bv_omega, hsretAl, hsret344,
            by clear * - hpa2; omega, by clear * - hsa2; omega⟩ Entails.rfl) ?_)
  dsimp only [sessionStateWithSenderChainSpec]
  refine elim_ex_l fun pa7 => elim_ex_l fun sa7 => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨hpa7_lo, hsa7_lo⟩ => ?_)
  dsimp only [ChainKeyAt]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 144#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ _) (elim_pure_l fun _ => ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hrec672 : (ptsTo (ab 0) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 pqState.length) ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 80 ∗ ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
      ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗ ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ab 0 + 176#64) .full ck.index ∗ ptsToUninit (ab 0 + 180#64) 12 ∗ ptsTo (ab 0 + 192#64) .full pqrKey ∗
      ptsToUninit (ab 0 + 224#64) 56 ∗ ptsToUninit (ab 0 + 280#64) 344 ∗ ptsToUninit (ab 0 + 624#64) 48) ⊢
      |==> ptsToUninit (ab 0) 672 :=
    bupd_merge (bupd_u 16) (bupd_merge (bupd_u 8) (bupd_merge (bupd_intro _) (bupd_merge (bupd_intro _)
      (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 16) (bupd_merge (bupd_u 32 hck32) (bupd_merge (bupd_u 4)
        (bupd_merge (bupd_intro _) (bupd_merge (bupd_u 32 hpqr32) (bupd_merge (bupd_intro _) (bupd_merge (bupd_intro _) (bupd_intro _))))))))))))
  change _ ⊢ |==> ((⌜(ab 0).toNat + 672 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 672 ∗ emp) ∗ post [])
  sep_rw [hrec672]; refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd Entails.rfl))
  refine Entails.trans (by sep_cancel : _ ⊢ (ptsToUninit (ab 0) 672 ∗ emp) ∗ _)
    (sepConj_mono_right _ (hk pa7 sa7 (by clear * - hpa7_lo; omega) (by clear * - hsa7_lo; omega)))

end InitBobBlocks

/-! ## 5. Exported Parameterized `initialize_bob_session` Contract & Context Helpers -/

public section

/-- Unified terminating `AbiCallOk` contract for clean `ratchet::initialize_bob_session`
parameterized by arbitrary `<Pqxdh as Handshake>::accept` and SPQR `min_version`. -/
theorem initialize_bob_session_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ro470Bytes : List (BitVec 8)) (spqrMinVer : BitVec 32)
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (hro470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded ro470Bytes)
    (hro490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes)
    (h470_eq : ro470Bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_init : ∀ pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa))
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
          sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block preDecapsOk
        (pqxdhBobEvalWith spqrInitB2A acceptEval)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) := by
  unfold initializeBobSessionSym; rw [hpl.sym_50]
  have hro480 : ctx ⊢ ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes :=
    Entails.trans hsess (Entails.trans (by unfold ProtocolSessionCoreCtx; sep_cancel)
      (Entails.trans (ro_alias_cst16_off480 hpl)
        (roDataAtomLoaded_noRelocs (atom := cst16_off480Atom) (by decide) (by decide))))
  have hro470_128 :
      ro470Bytes = leBytes128 (word128OfBytesLE ro470Bytes 0) := by
    have hlen : ro470Bytes.length = 16 := by rw [h470_eq]; simp
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
  have hro470' : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded
      (leBytes128 (word128OfBytesLE ro470Bytes 0)) := by
    rwa [← hro470_128]
  have hro : ctx ⊢
      (ptsTo (pl.atomAddr cst16_off470AtomId) .discarded (leBytes128 (word128OfBytesLE ro470Bytes 0)) ∗
       ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
       ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes) :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro470'
      (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro480 hro490)))
  let spec := initializeBobSessionSpec m.Heap m.Block preDecapsOk
    (pqxdhBobEvalWith spqrInitB2A acceptEval) sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr
    dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess ourRatchetKp physAvail slotsAvail physNeed slotsNeed stackNeed bobPre
  let ext := initBobExtGen preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed
  have hLinked := initBobProgGen_linked preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m
    paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed
    hpl rt hcore hsess hcode hdrop hrt hm hspqr_init haccept_ok
  refine AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoInitBobSession_cc (initBobStackOf m acceptStackNeed 100)
      (v4OfInitBobSelf sretPtr paramsPtr ourRatchetKpPtr spec))
    (by dsimp [spec, initializeBobSessionSpec, initBobStackOf]; exact hsn)
    (fun rb => by
      dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4OfInitBobSelf, readCallConvArgs,
        protoInitBobSession_cc, spec, initializeBobSessionSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hrest⟩ => ?_
      refine pure_sepConj_intro_left (by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx8, hx0, hx1]) ?_
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hrest⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4OfInitBobSelf, readCallConvArgs,
        readCallConvRets, protoInitBobSession_cc, spec, initializeBobSessionSpec]
      exact AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl)
    (abiCallOk_of_wpProgCall_ctx hLinked (tp := 0#64) (sym := 100) (ccId := 0) (cc := protoInitBobSession_cc)
      (sig := CallSig.sret 2 (initBobStackOf m acceptStackNeed 100) .sysv)
      rfl rfl fun args => ?_)
  dsimp only [v4OfInitBobSelf, spec, initializeBobSessionSpec]
  refine Entails.trans (by sep_perm : (ctx ∗ (⌜args = _⌝ ∗ (⌜_⌝ ∗ _))) ⊢
      ⌜args = [.int .w64 sretPtr, .int .w64 paramsPtr, .int .w64 ourRatchetKpPtr]⌝ ∗
      ⌜sretPtr = sretPtr ∧ paramsPtr = paramsPtr ∧ ourRatchetKpPtr = ourRatchetKpPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
        (preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
          Kyber1024DecapsTerminates kpkSec) ∧
        bobPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗ ctx ∗ _)
    (elim_pure_l fun hargs => ?_)
  subst hargs
  refine elim_pure_l fun ⟨_, _, _, hsretAl, hsret344, hterm, hbobPre, hphys, hslots⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ hro) ?_
  rw [show ptsToUninit sretPtr 344 = (ptsToUninit sretPtr 56 ∗ ptsToUninit (sretPtr + 56#64) 288) from
      by simpa only [show (56 : Nat) + 288 = 344 from rfl] using ptsToUninit_add (addr := sretPtr) (m := 56) (n := 288) (by decide)]
  prog_materialize (sretPtr + 56#64); intro tail288 htail288
  prog_inline; intro ab hab
  have hab0_al : (ab 0).toNat % 16 = 0 := ab0_mod16_of_layout hab
  prog_alloca_split (ab 0) into [280, 104, 288]
  change (_ ∗ (⌜(ab 0).toNat + 672 ≤ 2 ^ 64⌝ ∗
      ((ptsToUninit (ab 0) 280 ∗ ptsToUninit (ab 0 + 280#64) 104 ∗ ptsToUninit (ab 0 + 384#64) 288) ∗ emp))) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 672 ≤ 2 ^ 64⌝ ∗ _) (elim_pure_l fun hab0_bnd => ?_)
  prog_steps_block
  prog_ext_call! (show ext.calls 0 1 (v4OfAbiSret1 1 (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
    (ab 0 + 280#64) paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed)) from ⟨ab 0 + 280#64, rfl⟩) => _
  · exact ⟨by bv_omega, rfl, by bv_omega, by bv_omega, hterm, hbobPre, by omega, by omega⟩
  refine elim_ex_l fun pa1 => elim_ex_l fun sa1 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail - acceptPhysNeed ≤ pa1 ∧ slotsAvail - acceptSlotsNeed ≤ sa1⌝ ∗ _)
    (elim_pure_l fun ⟨hpa1_lo, hsa1_lo⟩ => ?_)
  dsimp only [pqxdhBobEvalWith]
  cases hacc : acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error err =>
    refine Entails.trans (by sep_perm : _ ⊢ PqxdhAcceptResultOwn m.Block (ab 0 + 280#64) .full (.error err) ∗ _) ?_
    dsimp only [PqxdhAcceptResultOwn]
    refine elim_ex_l fun pad4 => elim_ex_l fun pad48 =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨_, hpad4, hpad48⟩ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ SignalProtocolErrorOwn m.Block (ab 0 + 280#64 + 8#64) .full err ∗ _) ?_
    dsimp only [SignalProtocolErrorOwn]
    refine elim_ex_l fun rv => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun hrvMatch => ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps 4
    refine Entails.trans (by sep_cancel)
      (initBob_block1_err (block := m.Block) (rv := rv)
        (R := ptsTo (sretPtr + 56#64) .full tail288 ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗ m.Heap pa1 sa1)
        hab0_bnd hsret344 hpad4 hpad48 ?_)
    dsimp only [v4OfInitBobSelf, spec, initializeBobSessionSpec, SessionStructureResultOwn, SignalProtocolErrorOwn]
    refine pure_sepConj_intro_left rfl ?_; refine Entails.trans ?_ (sepExists_intro _ pa1)
    refine Entails.trans ?_ (sepExists_intro _ sa1); refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail288))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret344, htail288⟩ Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ rv))))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hrvMatch Entails.rfl))))
    sep_cancel
  | ok keys =>
    rcases keys with ⟨rk, ck, pqrKey⟩
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜(ab 0 + 280#64).toNat + 104 ≤ 2 ^ 64⌝ ∗
        ⌜(ab 0 + 280#64 + 4#64).toNat + 100 ≤ 2 ^ 64 ∧ rk.length = 32 ∧ pqrKey.length = 32⌝ ∗
        ⌜(ab 0 + 280#64 + 4#64 + 64#64).toNat + 36 ≤ 2 ^ 64⌝ ∗ _)
      (elim_pure_l fun _ => elim_pure_l fun ⟨_, hrk32, hpqr32⟩ => elim_pure_l fun _ => ?_)
    prog_steps 4; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm : _ ⊢ RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗ _) ?_
    dsimp only [RecipientParamsOwn, IdentityKeyPairAt, IdentityKeyAt]
    refine elim_ex_l fun pad6 => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (elim_pure_l fun ⟨hp304, hpad6⟩ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜paramsPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗ _) (elim_pure_l fun hpair64 => ?_)
    let restP : SepProp :=
      LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
      KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 192#64) dqP kpkPub kpkSec ∗
      ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.OptKeyPairAt (paramsPtr + 232#64) dqP ourOpkKp ∗
      ptsTo (paramsPtr + 298#64) dqP pad6 ∗ RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs
    have hssn_p : sessionStateNewPhysNeed = 3 * mallocPhysCost 33 + mallocPhysCost 32 := rfl
    have hssn_s : sessionStateNewSlotsNeed = 3 * mallocSlotsCost 33 + mallocSlotsCost 32 := rfl
    refine Entails.trans (by dsimp only [restP]; sep_cancel)
      (initBob_block2_ok (pl := pl) (ro470Bytes := ro470Bytes) (spqrMinVer := spqrMinVer)
        (spqrInitB2A := spqrInitB2A) (m := m) (ext := ext)
        (dqP := dqP) (rk := rk) (pqrKey := pqrKey) (ck := ck) (selfSess := selfSess) (pa1 := pa1) (sa1 := sa1)
        (R := ptsToUninit (ab 0 + 384#64) 288 ∗ ptsToUninit sretPtr 56 ∗ ptsTo (sretPtr + 56#64) .full tail288 ∗
          PublicKeyAt paramsPtr dqP ourIk.publicKey ∗ PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
          PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗ KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
          ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
          ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes ∗ restP)
        h470_eq rfl ⟨ab 0 + 280#64, ab 0 + 192#64, ab 0, selfSess, pqrKey, pa1, sa1, rfl⟩
        hab0_al hab0_bnd hrk32 hpqr32
        (by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega)
        (by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega) fun pa2 sa2 hpa2_lo hsa2_lo => ?_)
    refine Entails.trans (by sep_cancel)
      (initBob_block45_ok (spqrMinVer := spqrMinVer) (m := m) (ext := ext) (dqP := dqP) (dqRkp := dqRkp)
        (ourIk := ourIk) (theirIk := theirIk) (theirEk := theirEk) (ourRatchetKp := ourRatchetKp)
        (rk := rk) (pqrKey := pqrKey) (pqState := spqrInitB2A selfSess pqrKey) (tail288 := tail288)
        (ck := ck) (maxJump := if selfSess then 0xffffffff#32 else 25000#32) (pa2 := pa2) (sa2 := sa2)
        (R := ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗ restP)
        rfl rfl (fun pkPtr pk pa sa => ⟨pkPtr, pk, pa, sa, rfl⟩) rfl (fun pa sa => ⟨pa, sa, rfl⟩)
        (fun pa sa => ⟨sretPtr, ab 0 + 280#64, ourRatchetKpPtr, ab 0 + 144#64, dqRkp, _, ourRatchetKp, ck, pa, sa, rfl⟩)
        hab0_al hab0_bnd hsretAl hsret344 htail288 hrk32 hpqr32
        (by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega)
        (by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega) fun pa7 sa7 hpa7_lo hsa7_lo => ?_)
    dsimp only [v4OfInitBobSelf, spec, initializeBobSessionSpec, SessionStructureResultOwn,
      RecipientParamsOwn, IdentityKeyPairAt, IdentityKeyAt, restP]
    refine pure_sepConj_intro_left rfl ?_; refine Entails.trans ?_ (sepExists_intro _ pa7)
    refine Entails.trans ?_ (sepExists_intro _ sa7)
    refine pure_sepConj_intro_left
      ⟨by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega,
       by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad6)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hp304, hpad6⟩ Entails.rfl)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left hpair64 Entails.rfl))))
    sep_cancel

/-- Extract code and `.rodata` witnesses from `ProtocolInitBobSessionCtx`. -/
theorem initBobCtx_code {pl : LinkPlacement} {ctx : SepProp}
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl) :
    ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
  Entails.trans hbob (by unfold ProtocolInitBobSessionCtx; sep_cancel)

theorem initBobCtx_ro470 {pl : LinkPlacement} {ctx : SepProp}
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded cst16_off470Atom.bytes :=
  Entails.trans hbob (Entails.trans (by unfold ProtocolInitBobSessionCtx; sep_cancel)
    (roDataAtomLoaded_noRelocs (atom := cst16_off470Atom) (by decide) (by decide)))

theorem initBobCtx_ro490 {pl : LinkPlacement} {ctx : SepProp}
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes :=
  Entails.trans hbob (Entails.trans (by unfold ProtocolInitBobSessionCtx; sep_cancel)
    (roDataAtomLoaded_noRelocs (atom := cst16_off490Atom) (by decide) (by decide)))

theorem cst16_off470_eq_v1 :
    cst16_off470Atom.bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 1#32)) := by
  decide

end

end BugInjection.Proofs.Computational.SynPqxdh.InitBobKit
