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
public import VerifiedLibraries.RustStd
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SignalMsgNewDecomp
import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Parameterized `SignalMessage::new` Bridge (`SignalMsgNewMutant`)

Lifts ANY mutant `SignalMessage::compute_mac` contract (`computeMacSpecOf` with
an 8-byte MAC function `macFn` valid on non-empty messages `1 ≤ msg.length`)
through ProofLib V5 (`ProtoV5SignalMsgNewDecomp` / `signalMessageNewAtom`),
yielding `OtrEncryptMutant.signalMessageNewCallSpecOf` with zero `Protocol*Ctx`
or `ProtocolPlacementCore` dependencies.

Serves `Natural/Bug25` (combined with `Bug25ComputeMac` and `OtrEncryptMutant`).
-/

public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp ptsTo
  ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists
  sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey SignalMessage serializeContent versionByte
)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt ProtocolAddressOwn PublicKeyAt SignalMessageResultOwn
  vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptU32WordAt OptWireVecSlotAt ProtoWireSignalMessageAt
  ProtoWireSignalMessageHdr protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  OtrAddressesOwn SerializeAddressesPost serializeAddressesSpec
  serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr mallocSlotsCost_le_32
  signalMessageNewAtom signalMessageNewPhysNeed vecU8CapOwn_close_copy
  vecU8CapOwn_close_push1 vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac (
  computeMacSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
open ProofLib.V4 (AllocaId BlockId SymId Val wpBlockTerm)
open ProofLib.Core.V5 (MidProg midAllocaRes progArch)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc FrameChunksAbLayoutAt arm64V4Arch
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open GeneratedLean.VDec.ProtoV5SignalMsgNewDecomp (
  protoSignalMsgNew_atom_no_tpidr_ok protoSignalMsgNew_atom_ok
  protoSignalMsgNew_cc protoSignalMsgNew_ccTable protoSignalMsgNew_hints
  protoSignalMsgNew_l1 protoSignalMsgNew_l2
)

/-- Parameterized `SignalMessage::new` model with custom MAC function `macFn`. -/
@[expose] def smNewOfMac
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  let content := serializeContent protoSignalCodec ver srk counter prevCounter
    ct pqMsg serializedAddrs
  let mac := macFn localIk remoteIk macKey content
  ({ messageVersion := ver
     senderRatchetKey := srk
     counter := counter
     previousCounter := prevCounter
     ciphertext := ct
     pqRatchet := pqMsg
     addresses := serializedAddrs
     serialized := content ++ mac },
   serializedAddrs)

/-! ## 1. Address Precondition, V5 Callee Env, & Shared Proof Context -/

@[expose] def ValidOtrAddrOwn (block : BitVec 64 → Nat → SepProp)
    (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
  (localAddrOptPtr ≠ 0#64 ∧
    ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev ∧
      addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn block remoteAddrPtr dqR rName rDev)) ∨
  addrOwn = OtrAddressesOwn block uuidParse localAddrOptPtr remoteAddrPtr
    serializedAddrs

private abbrev addrPhysOf (a : Bool) : Nat := if a then mallocPhysCost 36 else 0
private abbrev addrSlotsOf (a : Bool) : Nat := if a then mallocSlotsCost 36 else 0

private theorem addrPhysOf_le (a : Bool) : addrPhysOf a ≤ 1081344 := by
  cases a <;> decide

private theorem addrSlotsOf_le (a : Bool) : addrSlotsOf a ≤ 32 := by
  cases a
  · decide
  · exact mallocSlotsCost_le_32 36

private theorem smMut_ver_byte (v : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| (v.zeroExtend 32 <<< 4)) = versionByte v := by
  unfold versionByte; bv_solve

private theorem smMut_midAlloca_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic protoSignalMsgNew_l2.allocas ab =
      (⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 320) := by
  have hAl : protoSignalMsgNew_l2.allocas = protoSignalMsgNew_l1.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased protoSignalMsgNew_l1 {}).2.2
  rw [hAl]
  change (⌜(ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 320 ∗ emp) = _
  rw [sepConj_emp]

private def smMutSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId
  | 1  => pl.symAddr publicKeySerializeSym
  | 2  => pl.symAddr rustNoAllocShimSym
  | 3  => pl.symAddr rustAllocSym
  | 4  => pl.symAddr "memcpy"
  | 5  => pl.atomAddr rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  | 6  => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 7  => pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  | 8  => pl.atomAddr rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  | 9  => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
  | 10 => pl.symAddr rustDeallocSym
  | 11 => pl.atomAddr { unit := "libsignal_protocol", idx := 50 }
  | _  => 0#64

private def smMutStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 10 => m.freeStackNeed
  | _  => smNewStackNeed m - 416

private abbrev smMutExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  smNewAbiEnvCtx (onExit := onExit) ctx protoSignalMsgNew_ccTable
    (smMutSymAddr pl) (smMutStackOf m)

attribute [local irreducible]
  smNewOfMac serializeContent protoSignalCodec signalMessageNewPhysNeed

private structure SmNewMutCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] where
  macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) → List (BitVec 8)
  hmacLen8 : ∀ sIk rIk mk msg, (macFn sIk rIk mk msg).length = 8
  m : MallocngIface onExit pl
  sp0 : BitVec 64
  ab : AllocaId → BitVec 64
  hAb : FrameChunksAbLayoutAt sp0 416 protoSignalMsgNew_hints.chunks ab
  macKeyPtr : BitVec 64
  localAddrOptPtr : BitVec 64
  remoteAddrPtr : BitVec 64
  srkPtr : BitVec 64
  ctPtr : BitVec 64
  localIkPtr : BitVec 64
  remoteIkPtr : BitVec 64
  pqMsgPtr : BitVec 64
  sretPtr : BitVec 64
  dqMac : Dfrac
  dqSrk : Dfrac
  dqCt : Dfrac
  dqLik : Dfrac
  dqRik : Dfrac
  dqPq : Dfrac
  ver : BitVec 8
  macKey : BitVec 256
  addrOwn : SepProp
  serializedAddrs : Option (List (BitVec 8))
  srk : PublicKey
  counter : BitVec 32
  prevCounter : BitVec 32
  ct : List (BitVec 8)
  pqMsg : List (BitVec 8)
  localIk : IdentityKey
  remoteIk : IdentityKey
  physAvail : Nat
  slotsAvail : Nat
  hsp48 : sp0.toNat + 48 ≤ 2 ^ 64
  hmacNw : macKeyPtr.toNat + 32 ≤ 2 ^ 64
  hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64
  hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64
  hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64
  hlenMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ
  hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail
  hslots : smNewSlotsNeed ≤ slotsAvail
  hab0_bd : (ab 0).toNat + 320 ≤ 2 ^ 64
  halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
    (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
  hdealloc : ∀ ptr size pa sa, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
    (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed)
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  hpkSer : ∀ pkPtr dq pk pa sa, AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
    (publicKeySerializeSpec m pkPtr dq pk pa sa)
  hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hencVar : ∀ val vecPtr bufPtr cap bs, AbiCallOk onExit
    (pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId)
    ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)
  hmacOk : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId)
      ctx (computeMacSpecOf macFn (fun bs => 1 ≤ bs.length) m sretPtr sIkPtr rIkPtr mkPtr
        msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa)
  hserAddr : ∀ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId)
      ctx (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa)
  hencLen : ∀ ptr dq hdr, AbiCallOk onExit
    (pl.atomAddr rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
    ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)

section CtxHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev SmNewMutCtx.smPair (c : @SmNewMutCtx onExit pl ctx _) :
    SignalMessage × Option (List (BitVec 8)) :=
  smNewOfMac c.macFn c.ver c.macKey c.serializedAddrs c.srk c.counter c.prevCounter
    c.ct c.localIk c.remoteIk c.pqMsg

private abbrev SmNewMutCtx.fp (c : @SmNewMutCtx onExit pl ctx _) : BitVec 64 :=
  c.ab 0 + 320#64

private theorem SmNewMutCtx.fp_b0 (c : @SmNewMutCtx onExit pl ctx _) :
    c.fp + 0xffffffffffffffb0#64 = c.ab 0 + 240#64 := by dsimp [SmNewMutCtx.fp]; bv_omega
private theorem SmNewMutCtx.fp_b8 (c : @SmNewMutCtx onExit pl ctx _) :
    c.fp + 0xffffffffffffffb8#64 = c.ab 0 + 248#64 := by dsimp [SmNewMutCtx.fp]; bv_omega
private theorem SmNewMutCtx.fp_c0 (c : @SmNewMutCtx onExit pl ctx _) :
    c.fp + 0xffffffffffffffc0#64 = c.ab 0 + 256#64 := by dsimp [SmNewMutCtx.fp]; bv_omega
private theorem SmNewMutCtx.fp_c8 (c : @SmNewMutCtx onExit pl ctx _) :
    c.fp + 0xffffffffffffffc8#64 = c.ab 0 + 264#64 := by dsimp [SmNewMutCtx.fp]; bv_omega
private theorem SmNewMutCtx.fp_sub50 (c : @SmNewMutCtx onExit pl ctx _) :
    c.fp - 0x50#64 = c.ab 0 + 240#64 := by dsimp [SmNewMutCtx.fp]; bv_omega
private theorem SmNewMutCtx.fp_sub38 (c : @SmNewMutCtx onExit pl ctx _) :
    c.fp - 0x38#64 = c.ab 0 + 264#64 := by dsimp [SmNewMutCtx.fp]; bv_omega

private abbrev SmNewMutCtx.ext (c : @SmNewMutCtx onExit pl ctx _) : Arm64EnvCtx :=
  smMutExt ctx c.m

private abbrev SmNewMutCtx.stackArgs6 (c : @SmNewMutCtx onExit pl ctx _) : SepProp :=
  ptsToU64 c.sp0 .full c.ctPtr ∗
  ptsToU64 (c.sp0 + 8#64) .full (BitVec.ofNat 64 c.ct.length) ∗
  ptsToU64 (c.sp0 + 16#64) .full c.localIkPtr ∗
  ptsToU64 (c.sp0 + 24#64) .full c.remoteIkPtr ∗
  ptsToU64 (c.sp0 + 32#64) .full c.pqMsgPtr ∗
  ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 c.pqMsg.length)

private abbrev SmNewMutCtx.roFrame (c : @SmNewMutCtx onExit pl ctx _) : SepProp :=
  c.stackArgs6 ∗
  ptsTo c.macKeyPtr c.dqMac (keyToBytes32 c.macKey) ∗ c.addrOwn ∗
  PublicKeyAt c.srkPtr c.dqSrk c.srk ∗ ptsTo c.ctPtr c.dqCt c.ct ∗
  IdentityKeyAt c.localIkPtr c.dqLik c.localIk ∗
  IdentityKeyAt c.remoteIkPtr c.dqRik c.remoteIk ∗
  ptsTo c.pqMsgPtr c.dqPq c.pqMsg

private abbrev SmNewMutCtx.ctOwn (c : @SmNewMutCtx onExit pl ctx _) (ptr : BitVec 64) : SepProp :=
  if c.ct.length = 0 then emp else ptsTo ptr .full c.ct ∗ c.m.Block ptr c.ct.length

private abbrev SmNewMutCtx.pqOwn (c : @SmNewMutCtx onExit pl ctx _) (ptr : BitVec 64) : SepProp :=
  if c.pqMsg.length = 0 then emp else ptsTo ptr .full c.pqMsg ∗ c.m.Block ptr c.pqMsg.length

private abbrev SmNewMutCtx.addrBuf (c : @SmNewMutCtx onExit pl ctx _) (ptr : BitVec 64) : SepProp :=
  smNewOptAddrBufOwn c.m.Block 36 ptr c.serializedAddrs

private abbrev SmNewMutCtx.cutPost (c : @SmNewMutCtx onExit pl ctx _) : List Val → SepProp :=
  smNewTailCutPost
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoSignalMsgNew_l2.allocas c.ab ∗
      (smNewV5Spec protoSignalMsgNew_l1.cc c.smPair c.m.Heap c.m.Block c.macKeyPtr
        c.localAddrOptPtr c.remoteAddrPtr c.srkPtr c.ctPtr c.localIkPtr c.remoteIkPtr
        c.pqMsgPtr c.sretPtr c.dqMac c.dqSrk c.dqCt c.dqLik c.dqRik c.dqPq
        c.ver c.macKey c.addrOwn c.srk c.counter c.prevCounter c.ct c.pqMsg
        c.localIk c.remoteIk c.physAvail c.slotsAvail c.sp0).post [] rets))
    (smNewDeallocTailPre protoSignalMsgNew_l2.allocas c.ab c.m.Heap c.m.Block
      c.physAvail c.slotsAvail c.ct.length c.pqMsg.length
      (ptsToU64 c.sp0 .full c.ctPtr ∗
       ptsToU64 (c.sp0 + 8#64) .full (BitVec.ofNat 64 c.ct.length) ∗
       ptsToU64 (c.sp0 + 16#64) .full c.localIkPtr ∗
       ptsToU64 (c.sp0 + 24#64) .full c.remoteIkPtr ∗
       ptsToU64 (c.sp0 + 32#64) .full c.pqMsgPtr ∗
       ptsToU64 (c.sp0 + 40#64) .full (BitVec.ofNat 64 c.pqMsg.length) ∗
       SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗
       ptsTo c.macKeyPtr c.dqMac (keyToBytes32 c.macKey) ∗
       c.addrOwn ∗
       PublicKeyAt c.srkPtr c.dqSrk c.srk ∗
       ptsTo c.ctPtr c.dqCt c.ct ∗
       IdentityKeyAt c.localIkPtr c.dqLik c.localIk ∗
       IdentityKeyAt c.remoteIkPtr c.dqRik c.remoteIk ∗
       ptsTo c.pqMsgPtr c.dqPq c.pqMsg))

private abbrev SmNewMutCtx.wpBlk (c : @SmNewMutCtx onExit pl ctx _)
    (k : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (progArch arm64V4Arch .erased MidProg.empty c.ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased c.ext { tlsBase := 0#64 } (cutTailRetFn 10 1 protoSignalMsgNew_l2) c.ab
    c.cutPost (fun _ => ⌜False⌝) (fun o _ => onExit o) k args

private abbrev SmNewMutCtx.preStack0 (c : @SmNewMutCtx onExit pl ctx _) : SepProp :=
  ptsToUninit (c.ab 0) 8 ∗
  ptsToUninit (c.ab 0 + 8#64) 8 ∗
  ptsToUninit (c.ab 0 + 16#64) 8 ∗
  ptsToUninit (c.ab 0 + 24#64) 8 ∗
  ptsToUninit (c.ab 0 + 32#64) 4 ∗
  ptsToUninit (c.ab 0 + 36#64) 4 ∗
  ptsToUninit (c.ab 0 + 40#64) 8 ∗
  ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
  ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
  ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
  ptsToU64 (c.ab 0 + 72#64) .full 32#64 ∗
  ptsToUninit (c.ab 0 + 80#64) 4 ∗
  ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
  ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
  ptsToUninit (c.ab 0 + 96#64) 8

private abbrev SmNewMutCtx.preAddrSlots (c : @SmNewMutCtx onExit pl ctx _)
    (addrCapWord addrBufPtr addrLenWord : BitVec 64) : SepProp :=
  ptsToU64 (c.ab 0 + 104#64) .full addrCapWord ∗
  ptsToU64 (c.ab 0 + 112#64) .full addrBufPtr ∗
  ptsToU64 (c.ab 0 + 120#64) .full addrLenWord ∗
  ptsToUninit (c.ab 0 + 128#64) 192

private theorem SmNewMutCtx.hmax63 (_c : @SmNewMutCtx onExit pl ctx _) :
    MAX_MALLOC_REQ < 2 ^ 58 := by decide

private theorem SmNewMutCtx.hctMax (c : @SmNewMutCtx onExit pl ctx _) :
    c.ct.length ≤ MAX_MALLOC_REQ := by have := c.hlenMax; omega

private theorem SmNewMutCtx.hpqMax (c : @SmNewMutCtx onExit pl ctx _) :
    c.pqMsg.length ≤ MAX_MALLOC_REQ := by have := c.hlenMax; omega

private theorem SmNewMutCtx.hct63 (c : @SmNewMutCtx onExit pl ctx _) :
    c.ct.length < 2 ^ 63 := by have := c.hctMax; have := c.hmax63; omega

private theorem SmNewMutCtx.hpq63 (c : @SmNewMutCtx onExit pl ctx _) :
    c.pqMsg.length < 2 ^ 63 := by have := c.hpqMax; have := c.hmax63; omega

private theorem SmNewMutCtx.callSerAddr (c : @SmNewMutCtx onExit pl ctx _)
    (sretPtr sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (sName rName : List (BitVec 8)) (sDev rDev : BitVec 32) (pa sa : Nat) :
    c.ext.calls 0 1 (mkV4GprSpec 1 3 0
      (fun xs => (serializeAddressesSpec c.m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa).pre (smNewRegsOfGprs xs))
      (fun xs rs => (serializeAddressesSpec c.m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    0 1 3 0 rfl (smNew_stackNeed_bounds c.m 416 (by decide)).2.2.2.2.1
    (c.hserAddr sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callPkSer (c : @SmNewMutCtx onExit pl ctx _)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    c.ext.calls 1 2 (mkV4GprSpec 2 1 2
      (fun xs => (publicKeySerializeSpec c.m pkPtr dq pk pa sa).pre (smNewRegsOfGprs xs))
      (fun xs rs => (publicKeySerializeSpec c.m pkPtr dq pk pa sa).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    1 2 1 2 rfl (by have := (smNew_stackNeed_bounds c.m 416 (by decide)).2.2.2.2.2.2.1; change 32 + c.m.mallocStackNeed ≤ smNewStackNeed c.m - 416; omega)
    (c.hpkSer pkPtr dq pk pa sa) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callShim (c : @SmNewMutCtx onExit pl ctx _) :
    c.ext.calls 2 3 (mkV4GprSpec 3 0 0
      (fun xs => rustNoAllocShimSpec.pre (smNewRegsOfGprs xs))
      (fun xs rs => rustNoAllocShimSpec.post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    2 3 0 0 rfl (Nat.zero_le _) c.hshim (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callAlloc (c : @SmNewMutCtx onExit pl ctx _) (pa sa : Nat) :
    c.ext.calls 3 4 (mkV4GprSpec 4 2 1
      (fun xs => (rdlAllocSpec c.m.Heap c.m.Block pa sa c.m.mallocStackNeed).pre (smNewRegsOfGprs xs))
      (fun xs rs => (rdlAllocSpec c.m.Heap c.m.Block pa sa c.m.mallocStackNeed).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    3 4 2 1 rfl (smNew_stackNeed_bounds c.m 416 (by decide)).2.1
    (c.halloc pa sa) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callMemcpy (c : @SmNewMutCtx onExit pl ctx _)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    c.ext.calls 4 5 (mkV4GprSpec 5 3 1
      (fun xs => (memcpyUninitSpec dq srcBs).pre (smNewRegsOfGprs xs))
      (fun xs rs => (memcpyUninitSpec dq srcBs).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    4 5 3 1 rfl (Nat.zero_le _) (c.hmemcpy dq srcBs) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callEncLen (c : @SmNewMutCtx onExit pl ctx _)
    (ptr : BitVec 64) (dq : Dfrac) (hdr : ProtoWireSignalMessageHdr) :
    c.ext.calls 5 6 (mkV4GprSpec 6 1 1
      (fun xs => (wireSignalMessageEncodedLenSpec ptr dq hdr).pre (smNewRegsOfGprs xs))
      (fun xs rs => (wireSignalMessageEncodedLenSpec ptr dq hdr).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    5 6 1 1 rfl (by have := (smNew_stackNeed_bounds c.m 416 (by decide)).2.2.2.2.2.2.2; change 16 ≤ smNewStackNeed c.m - 416; omega)
    (c.hencLen ptr dq hdr) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callEncVar (c : @SmNewMutCtx onExit pl ctx _)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    c.ext.calls 7 4 (mkV4GprSpec 4 2 1
      (fun xs => (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).pre (smNewRegsOfGprs xs))
      (fun xs rs => (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    7 4 2 1 rfl (by have := (smNew_stackNeed_bounds c.m 416 (by decide)).2.2.2.2.2.2.2; change 48 ≤ smNewStackNeed c.m - 416; omega)
    (c.hencVar val vecPtr bufPtr cap bs) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callMac (c : @SmNewMutCtx onExit pl ctx _)
    (sretPtr sIkPtr rIkPtr mkPtr msgPtr : BitVec 64) (dqS dqR dqK dqM : Dfrac)
    (sIk rIk : IdentityKey) (mk : BitVec 256) (msg : List (BitVec 8)) (pa sa : Nat) :
    c.ext.calls 8 8 (mkV4GprSpec 8 7 1
      (fun xs => (computeMacSpecOf c.macFn (fun bs => 1 ≤ bs.length) c.m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa).pre (smNewRegsOfGprs xs))
      (fun xs rs => (computeMacSpecOf c.macFn (fun bs => 1 ≤ bs.length) c.m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    8 8 7 1 rfl (smNew_stackNeed_bounds c.m 416 (by decide)).2.2.2.2.2.1
    (c.hmacOk sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa)
    (fun _ => rfl) (fun _ _ => rfl)).2

private theorem SmNewMutCtx.callDealloc (c : @SmNewMutCtx onExit pl ctx _)
    (ptr : BitVec 64) (size pa sa : Nat) :
    c.ext.calls 10 1 (mkV4GprSpec 1 3 0
      (fun xs => (freeBlockNoRefundSpec c.m.Heap c.m.Block ptr size pa sa c.m.freeStackNeed).pre (smNewRegsOfGprs xs))
      (fun xs rs => (freeBlockNoRefundSpec c.m.Heap c.m.Block ptr size pa sa c.m.freeStackNeed).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs))) :=
  (smNewAbiEnvCtx_calls_gpr protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf c.m)
    10 1 3 0 rfl (Nat.le_refl _) (c.hdealloc ptr size pa sa) (fun _ => rfl) (fun _ _ => rfl)).2

end CtxHelpers

local macro "unfold_ctx" : tactic => `(tactic|
  dsimp only [SmNewMutCtx.roFrame, SmNewMutCtx.stackArgs6,
    SmNewMutCtx.preStack0, SmNewMutCtx.preAddrSlots])

local macro "unfold_gpr" : tactic => `(tactic|
  dsimp only [smNewRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some])

local macro "sm_step" : tactic => `(tactic| (
  sm_enter_cut protoSignalMsgNew_l1
  try prog_steps_block))

private theorem elim_pure_l {P F Q : SepProp} {φ : Prop}
    (hk : φ → (P ∗ F) ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ F) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left hk)

private theorem elim_pure_pull {P F Q : SepProp} (φ : Prop)
    (hPull : P ⊢ ⌜φ⌝ ∗ F) (hk : φ → F ⊢ Q) : P ⊢ Q :=
  Entails.trans hPull (pure_sepConj_elim_left hk)

private theorem elim_exists_l {α : Type _} {f : α → SepProp} {F Q : SepProp}
    (hk : ∀ x, (f x ∗ F) ⊢ Q) : ((∃ₛ x, f x) ∗ F) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim hk)

private theorem elim_exists_2 {α : Type _} {A : SepProp} {f : α → SepProp} {F Q : SepProp}
    (hk : ∀ x, (A ∗ f x ∗ F) ⊢ Q) : (A ∗ (∃ₛ x, f x) ∗ F) ⊢ Q :=
  Entails.trans (sepConj_mono_right A (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)))
    (Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_right _ _)) (sepExists_elim hk))

private theorem elim_pure_2 {A P F Q : SepProp} {φ : Prop}
    (hk : φ → (A ∗ P ∗ F) ⊢ Q) : (A ∗ (⌜φ⌝ ∗ P) ∗ F) ⊢ Q :=
  Entails.trans (sepConj_mono_right A (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)))
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm A _))
      (Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun h =>
          Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ A)) (hk h))))

private theorem elim_exists_pull {α : Type _} {P F Q : SepProp} (f : α → SepProp)
    (hPull : P ⊢ (∃ₛ x, f x) ∗ F) (hk : ∀ x, (f x ∗ F) ⊢ Q) : P ⊢ Q :=
  Entails.trans hPull (elim_exists_l hk)

private theorem vecU8CapOwn_open_push1_plain (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) :=
  Entails.trans (vecU8CapOwn_open_push1 vecPtr bufPtr cap bs hle) (AtomSep.sepConj_elim_right _ _)

private theorem vecU8CapOwn_open_copy_plain (vecPtr bufPtr : BitVec 64) (cap n : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n))) :=
  Entails.trans (vecU8CapOwn_open_copy vecPtr bufPtr cap n bs hle) (AtomSep.sepConj_elim_right _ _)

private theorem drop_memcpy_eq {P1 P2 F Q : SepProp} {φ : Prop}
    (hk : (P1 ∗ P2 ∗ F) ⊢ Q) : ((P1 ∗ P2 ∗ ⌜φ⌝) ∗ F) ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
    (Entails.trans (sepConj_mono_right _ (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (AtomSep.sepConj_elim_right _ _))) hk))

private theorem materialize_before_call
    {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {P R : SepProp} (addr : BitVec 64) (len : Nat)
    (hPull : P ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
          .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hPull <|
    (ProofLib.Core.V5.instElimUninitWpOpsProgCall arm64V4Arch MidProg.empty ext cfg ab
      (fun o _ => onExit o) sym cc argVars rest env k).elim_uninit addr len R hCont

private theorem bupd_frame_pull {P A B R Q F : SepProp}
    (hUpd : A ⊢ |==> B) (hPull : P ⊢ A ∗ R) (hPost : (B ∗ R) ⊢ Q ∗ F) :
    P ⊢ |==> (Q ∗ F) :=
  Entails.trans hPull
    (Entails.trans (sepConj_mono hUpd (AtomSep.bupd_intro R))
      (Entails.trans (AtomSep.bupd_sepConj B R) (AtomSep.bupd_mono hPost)))

private theorem msb_mask_low_bits :
    ∀ k : Fin 63, (9223372036854775808#64)[k.val] = false := by decide

private theorem smNew_and_msb_zero (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 9223372036854775808#64 == 0#64) = true := by
  have h0 : (BitVec.ofNat 64 n &&& 9223372036854775808#64) = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases h63 : i = 63
    · subst h63
      have : (BitVec.ofNat 64 n)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        exact Nat.testBit_lt_two_pow h
      simp [this]
    · have : (9223372036854775808#64)[i] = false := msb_mask_low_bits ⟨i, by omega⟩
      simp [this]
  simp [h0]

private theorem smNew_uadd1_no_ovf (n : Nat) (h : n < 2 ^ 63) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 n) 1#64 = false := by
  change BitVec.uaddOverflow (BitVec.ofNat 64 n) 1#64 = false
  rw [BitVec.uaddOverflow_eq, BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, not_le, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 65)]
  omega

private theorem smNew_ult_max_false (n : Nat) (h : n < 2 ^ 63 - 2) :
    (9223372036854775806#64).ult (BitVec.ofNat 64 n) = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

private theorem entails_ite_false {P A B : SepProp} {b : Bool} (hb : b = false)
    (h : P ⊢ B) : P ⊢ (if b = true then A else B) := by
  subst hb; exact h

private theorem smNew_sub_ult_false (cap len n : Nat) (hcap : cap < 2 ^ 63) (hle : len + n ≤ cap) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 len).ult (BitVec.ofNat 64 n) = false := by
  rw [smNew_bv64_sub_ofNat cap len hcap (by omega)]
  simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : cap - len < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem smNew_ofNat_beq_false (a b : Nat) (ha : a < 2 ^ 63) (hlt : b < a) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)] at this
  omega

/-! ## 2. Staged ProofLib V5 Block Lemmas (`B73` → `B66` → `B46` → `B39` → `B35` → `B27` → `B9` → `B2/B7` → `B6/B1`) -/

private theorem smMut_b73 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _) (pa' sa' : Nat)
    (hpa' : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa')
    (hsa' : c.slotsAvail - smNewSlotsNeed ≤ sa') :
    ((|==> ptsToUninit (c.ab 0) 320) ∗
      SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗
      c.roFrame ∗ c.m.Heap pa' sa') ⊢ c.wpBlk 73 [] := by
  sm_step
  refine smNew_tailCutPost_normal ?_
  rw [smMut_midAlloca_eq]
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_intro _))
    (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
  refine sepConj_mono (pure_sepConj_intro_left c.hab0_bd (Entails.refl _)) ?_
  dsimp only [smNewV5Spec]
  unfold_ctx
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ ?_))))))
  refine Entails.trans ?_ (sepExists_intro _ pa')
  refine Entails.trans ?_ (sepExists_intro _ sa')
  exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ (by sep_perm)

-- Stage 4: B66..B73 — write 120B SignalMessage to sretPtr, free temp buffers
private theorem smMut_b66_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrOutPtr
      addrOutLen pqCapWord : BitVec 64)
    (pa sa : Nat) (content : List (BitVec 8)) (deadAlloca : SepProp)
    (hReclaim :
      (deadAlloca ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
        ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
        ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord) ⊢ |==> ptsToUninit (c.ab 0) 320)
    (hcontent : content = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hserLen63 : content.length + 8 < 2 ^ 63)
    (hrkNe : rkPtr ≠ 0#64) (_hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64 ∧ ctOutPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64 ∧
      ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord ∧ pqOutPtr = 1#64)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64 ∧
      pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrOutPtr = 0#64)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrOutPtr ≠ 0#64 ∧
      addrOutPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrOutLen = 36#64)
    (hpa : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa)
    (hsa : c.slotsAvail - smNewSlotsNeed ≤ sa) :
    (deadAlloca ∗
      ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
      ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
      ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
      ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
      ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
      ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
      ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.pqOwn pqOutPtr ∗ c.ctOwn ctOutPtr ∗
      ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
      c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrOutPtr ∗ c.roFrame ∗
      c.m.Heap pa sa) ⊢
    c.wpBlk 66
      [.int .w64 addrOutPtr, .int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 addrOutLen,
       .int .w64 pqOutPtr, .int .w64 c.sretPtr, .int .w64 ctOutPtr,
       .int .w64 (BitVec.ofNat 64 c.pqMsg.length), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 (content.length + 8)), .int .w64 serPtr] := by
  have hsret120 := c.hsret120
  unfold_ctx
  prog_alloca_split c.sretPtr into [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
  have hsrk32 : c.srk.bytes.toList.length = 32 := c.srk.bytes.toList_length
  have hPkUnfold : PublicKeyAt c.srkPtr c.dqSrk c.srk =
      (⌜c.srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo c.srkPtr c.dqSrk c.srk.bytes.toList) := rfl
  rw [hPkUnfold]
  refine elim_pure_pull (c.srkPtr.toNat + 32 ≤ 2 ^ 64) (by sep_cancel; exact Entails.refl _)
    fun hsrkBd => ?_
  rw [smNew_ptsTo_split32_2Q c.srkPtr c.dqSrk c.srk.bytes.toList hsrk32]
  sm_step
  rw [smNew_insertBits32_pack]
  rw [← smNew_ptsTo_split32_2Q c.srkPtr c.dqSrk c.srk.bytes.toList hsrk32]
  -- B67: materialize 7-byte pad at sretPtr + 113, pack SignalMessageResultOwn, free srk.serialize
  sm_step
  refine materialize_before_call (c.sretPtr + 113#64) 7 (by sep_cancel; exact Entails.refl _)
    fun pad7 hpad7 => ?_
  have hSretSrk : (ptsToU128 (c.sretPtr + 56#64) .full (word128OfBytesLE c.srk.bytes.toList 0) ∗
      ptsToU128 (c.sretPtr + 72#64) .full (word128OfBytesLE c.srk.bytes.toList 16)) =
      ptsTo (c.sretPtr + 56#64) .full c.srk.bytes.toList := by
    rw [smNew_ptsTo_split32_2Q (c.sretPtr + 56#64) .full c.srk.bytes.toList hsrk32,
      BitVec.add_assoc]; rfl
  have hsm_eq : c.smPair = (
      { messageVersion := c.ver, senderRatchetKey := c.srk, counter := c.counter,
        previousCounter := c.prevCounter, ciphertext := c.ct, pqRatchet := c.pqMsg,
        addresses := c.serializedAddrs,
        serialized := content ++ c.macFn c.localIk c.remoteIk c.macKey content },
      c.serializedAddrs) := by
    dsimp only [SmNewMutCtx.smPair]; unfold smNewOfMac; rw [← hcontent]
  have hsm_own := smNew_pack_resultOwn c.m.Block c.sretPtr c.ver c.srk c.counter c.prevCounter
    c.ct c.pqMsg content (c.macFn c.localIk c.remoteIk c.macKey content)
    c.serializedAddrs 36 pqOutPtr ctOutPtr serPtr addrOutPtr addrOutLen pad7
    c.hsret120 hpad7 c.hct63 c.hpq63 hserLen63 (c.hmacLen8 _ _ _ _)
    (fun h => (hct0 h).2) (fun h => ⟨(hctNz h).2.2.1, (hctNz h).2.2.2⟩)
    (fun h => (hpq0 h).2) (fun h => ⟨(hpqNz h).2.2.2.1, (hpqNz h).2.2.2.2⟩)
    hserNe hserBd ha0
    (fun ab_ h => ⟨by decide, by decide, (haSome ab_ h).1, (haSome ab_ h).2.1,
      (haSome ab_ h).2.2.1, (haSome ab_ h).2.2.2⟩)
  rw [← hsm_eq] at hsm_own
  have hPkPack : ptsTo c.srkPtr c.dqSrk c.srk.bytes.toList ⊢ PublicKeyAt c.srkPtr c.dqSrk c.srk :=
    pure_sepConj_intro_left hsrkBd Entails.rfl
  refine Entails.trans (by
    rw [show (0x70#64 : BitVec 64) = 112#64 from rfl,
      show (0x68#64 : BitVec 64) = 104#64 from rfl,
      show (0x60#64 : BitVec 64) = 96#64 from rfl,
      show (0x58#64 : BitVec 64) = 88#64 from rfl,
      show (0x48#64 : BitVec 64) = 72#64 from rfl,
      show (0x38#64 : BitVec 64) = 56#64 from rfl,
      show (0x30#64 : BitVec 64) = 48#64 from rfl,
      show (0x28#64 : BitVec 64) = 40#64 from rfl,
      show (0x20#64 : BitVec 64) = 32#64 from rfl,
      show (0x18#64 : BitVec 64) = 24#64 from rfl,
      show (0x10#64 : BitVec 64) = 16#64 from rfl,
      show (0x08#64 : BitVec 64) = 8#64 from rfl]
    simp only [
      show ∀ a x, ptsTo a .full (Val.encodeLE .w64 (.int .w64 x)) = ptsToU64 a .full x from fun _ _ => rfl,
      show ∀ a x, ptsTo a .full (Val.encodeLE .w8 (.int .w8 x)) = ptsToU8 a .full x from fun _ _ => rfl,
      show ∀ a x, ptsTo a .full (Val.encodeLE .w128 (.v128 x)) = ptsToU128 a .full x from fun _ _ => rfl]
    sep_rw [Entails.of_eq hSretSrk]
    sep_apply hsm_own
    sep_apply hPkPack
    exact Entails.refl _) ?_
  apply wpCall_gpr0_bupd_auto (c.callDealloc rkPtr 33 pa sa) (xs := [_, _, _]) rfl rfl
  · dsimp only [freeBlockNoRefundSpec]; unfold_gpr
    apply sep_pull_pure_bupd_frame ⟨rfl, hrkNe⟩
    have hRkUn : ptsTo rkPtr .full c.srk.serialize ⊢ |==> ptsToUninit rkPtr 33 := by
      rw [show (33 : Nat) = c.srk.serialize.length from (smNew_pkSer_len c.srk).symm]
      exact ptsTo_uninit_of_full _ _
    apply bupd_frame_pull hRkUn
    · sep_cancel; exact Entails.refl _
    · sep_cancel; exact Entails.refl _
  · dsimp only [freeBlockNoRefundSpec]
    prog_steps_block
    -- B68..B73: free ctTmpPtr (if non-empty) and pqTmpPtr (if non-empty)
    have hb70_pq :
        (deadAlloca ∗
          ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
          ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
          ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
          ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
          ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
          ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
          ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
          ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
          c.pqOwn pqTmpPtr ∗ SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗
          c.roFrame ∗ c.m.Heap pa sa) ⊢ c.wpBlk 70 [.int .w64 pqTmpPtr] := by
      sm_step
      by_cases hp0 : c.pqMsg.length = 0
      · simp only [SmNewMutCtx.pqOwn, hp0, ↓reduceIte]
        prog_branch_true by rw [(hpq0 hp0).1]; decide
        refine Entails.trans ?_ (smMut_b73 c pa sa hpa hsa)
        refine Entails.trans ?_ (sepConj_mono_left _ hReclaim)
        sep_cancel
      · obtain ⟨hcap_eq, hne, _, _, _⟩ := hpqNz hp0
        simp only [SmNewMutCtx.pqOwn, hp0, ↓reduceIte]
        prog_branch_false by
          rw [hcap_eq]; simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have := c.hpq63; bv_omega
        sm_step
        sm_step
        refine smNew_tailCutPost_tail ?_
        dsimp only [smNewDeallocTailPre]
        rw [smMut_midAlloca_eq]
        refine Entails.trans ?_ (sepExists_intro _ pqTmpPtr)
        refine Entails.trans ?_ (sepExists_intro _ c.pqMsg.length)
        refine Entails.trans ?_ (sepExists_intro _ pa)
        refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨by rw [hcap_eq], hne, hpa, hsa⟩ ?_
        unfold_ctx
        have hRecBd : (deadAlloca ∗
            ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
            ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗ ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
            ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
            ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
            ptsToU64 (c.ab 0 + 96#64) .full pqCapWord) ⊢
            |==> (⌜(c.ab 0).toNat + 320 ≤ 2 ^ 64⌝ ∗ ptsToUninit (c.ab 0) 320) :=
          Entails.trans hReclaim
            (AtomSep.bupd_mono (pure_sepConj_intro_left c.hab0_bd (Entails.refl _)))
        refine Entails.trans ?_
          (sepConj_mono hRecBd (sepConj_mono (ptsTo_uninit_of_full pqTmpPtr c.pqMsg) (Entails.refl _)))
        sep_cancel
    by_cases hc0 : c.ct.length = 0
    · rw [show c.ctOwn ctTmpPtr = emp by simp [SmNewMutCtx.ctOwn, hc0]]
      prog_branch_true by simp [hc0]
      refine Entails.trans ?_ hb70_pq
      unfold_ctx; sep_cancel
    · obtain ⟨hne, _, _, _⟩ := hctNz hc0
      rw [show c.ctOwn ctTmpPtr = (ptsTo ctTmpPtr .full c.ct ∗ c.m.Block ctTmpPtr c.ct.length) by
        simp [SmNewMutCtx.ctOwn, hc0]]
      prog_branch_false by
        rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0]
      sm_step
      apply wpCall_gpr0_bupd_auto (c.callDealloc ctTmpPtr c.ct.length pa sa) (xs := [_, _, _]) rfl rfl
      · dsimp only [freeBlockNoRefundSpec]; unfold_gpr
        apply sep_pull_pure_bupd_frame ⟨rfl, hne⟩
        apply bupd_frame_pull (ptsTo_uninit_of_full ctTmpPtr c.ct)
        · sep_cancel; exact Entails.refl _
        · sep_cancel; exact Entails.refl _
      · dsimp only [freeBlockNoRefundSpec]
        prog_steps 1
        refine Entails.trans ?_ hb70_pq
        unfold_ctx; sep_cancel

-- Stage 3b: B46/B47/B63 -> B48/B64 -> B66 (clone final pqMsg & dispatch addr)
private theorem smMut_b46_pq_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
      addrCapWord addrLenWord pqCapWord ctOutPtr : BitVec 64)
    (pa2 sa2 : Nat) (content : List (BitVec 8)) (deadAlloca : SepProp)
    (hReclaim :
      (deadAlloca ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
        ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
        ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
        ptsToU64 (c.ab 0 + 216#64) .full aLen) ⊢ |==> ptsToUninit (c.ab 0) 320)
    (hcontent : content = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hserLen63 : content.length + 8 < 2 ^ 63)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hco0 : c.ct.length = 0 → ctOutPtr = 1#64)
    (hcoNz : c.ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
      addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (haBufEq : ∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord)
    (hpa_pq : mallocPhysCost c.pqMsg.length ≤ pa2)
    (hsa_pq : mallocSlotsCost c.pqMsg.length ≤ sa2)
    (hpa3 : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      pa2 - mallocPhysCost c.pqMsg.length)
    (hsa3 : c.slotsAvail - smNewSlotsNeed ≤ sa2 - mallocSlotsCost c.pqMsg.length) :
    let preP : SepProp :=
      deadAlloca ∗
      ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
      ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
      ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
      ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
      ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
      ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
      ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
      ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
      ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
      ptsToUninit c.sretPtr 120 ∗
      ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.ctOwn ctOutPtr ∗
      ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
      c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa2 sa2
    let args9 : List Val :=
      [.int .w64 (BitVec.ofNat 64 c.ct.length),
       .int .w64 (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0),
       .int .w64 addrCapWord, .int .w64 c.sretPtr, .int .w64 ctOutPtr,
       .int .w64 (BitVec.ofNat 64 c.pqMsg.length), .int .w64 33#64,
       .int .w64 (BitVec.ofNat 64 (content.length + 8)), .int .w64 serPtr]
    (c.pqMsg.length ≠ 0 → preP ⊢ c.wpBlk 46 args9) ∧
    (c.pqMsg.length = 0 → preP ⊢ c.wpBlk 63 args9) := by
  intro preP args9
  have hpqNw := c.hpqNw
  let dead66 : SepProp :=
    deadAlloca ∗ ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
    ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen
  have hRec66 :
      (dead66 ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗ ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord) ⊢ |==> ptsToUninit (c.ab 0) 320 :=
    Entails.trans (by dsimp only [dead66]; sep_perm) hReclaim
  have hb64_none : ∀ (pqOutPtr junkWord : BitVec 64) (pa3 sa3 : Nat),
      c.serializedAddrs = none →
      (c.pqMsg.length = 0 → pqOutPtr = 1#64) →
      (c.pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + c.pqMsg.length ≤ 2 ^ 64) →
      c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa3 →
      c.slotsAvail - smNewSlotsNeed ≤ sa3 →
      (dead66 ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗ ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.pqOwn pqOutPtr ∗ c.ctOwn ctOutPtr ∗
        ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
        c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa3 sa3) ⊢
      c.wpBlk 64
        [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 junkWord, .int .w64 pqOutPtr,
         .int .w64 c.sretPtr, .int .w64 ctOutPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
         .int .w64 33#64, .int .w64 (BitVec.ofNat 64 (content.length + 8)), .int .w64 serPtr] := by
    intro pqOutPtr junkWord pa3 sa3 hnone hpo0 hpoNz hpa3' hsa3'
    sm_step
    exact Entails.trans (by simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hnone, Option.elim]; sep_perm)
      (smMut_b66_sret c rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr 0#64 junkWord
        pqCapWord pa3 sa3 content dead66 hRec66 hcontent hserLen63 hrkNe hrkBd
        (fun h => ⟨hct0 h, hco0 h⟩)
        (fun h => ⟨(hctNz h).1, (hctNz h).2, (hcoNz h).1, (hcoNz h).2⟩)
        (fun h => ⟨hpq0 h, hpo0 h⟩)
        (fun h => ⟨(hpqNz h).1, (hpqNz h).2.1, (hpqNz h).2.2, (hpoNz h).1, (hpoNz h).2⟩)
        hserNe hserBd (fun _ => rfl) (fun _ hs => by rw [hnone] at hs; cases hs) hpa3' hsa3')
  have hb48_some : ∀ (pqOutPtr : BitVec 64) (pa3 sa3 : Nat) (ab_ : List (BitVec 8)),
      c.serializedAddrs = some ab_ →
      (c.pqMsg.length = 0 → pqOutPtr = 1#64) →
      (c.pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + c.pqMsg.length ≤ 2 ^ 64) →
      c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa3 →
      c.slotsAvail - smNewSlotsNeed ≤ sa3 →
      (deadAlloca ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗ ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.pqOwn pqOutPtr ∗ c.ctOwn ctOutPtr ∗
        ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
        c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa3 sa3) ⊢
      c.wpBlk 48
        [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 addrCapWord, .int .w64 pqOutPtr,
         .int .w64 c.sretPtr, .int .w64 ctOutPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
         .int .w64 33#64, .int .w64 (BitVec.ofNat 64 (content.length + 8)), .int .w64 serPtr] := by
    intro pqOutPtr pa3 sa3 ab_ hsome hpo0 hpoNz hpa3' hsa3'
    obtain ⟨hacap, _, _, _, halen⟩ := haSome ab_ hsome
    obtain ⟨habuf, halenEq⟩ := haBufEq ab_ hsome
    rw [hacap, habuf, halenEq, halen]
    sm_step
    exact Entails.trans (by dsimp only [dead66]; rw [habuf, halenEq, halen]; sep_cancel)
      (smMut_b66_sret c rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrBufPtr 36#64
        pqCapWord pa3 sa3 content dead66 hRec66 hcontent hserLen63 hrkNe hrkBd
        (fun h => ⟨hct0 h, hco0 h⟩)
        (fun h => ⟨(hctNz h).1, (hctNz h).2, (hcoNz h).1, (hcoNz h).2⟩)
        (fun h => ⟨hpq0 h, hpo0 h⟩)
        (fun h => ⟨(hpqNz h).1, (hpqNz h).2.1, (hpqNz h).2.2, (hpoNz h).1, (hpoNz h).2⟩)
        hserNe hserBd (fun hn => by rw [hsome] at hn; cases hn)
        (fun ab2 hs2 => by rw [hsome] at hs2; cases hs2; exact ⟨(haSome ab_ hsome).2.1,
          (haSome ab_ hsome).2.2.1, (haSome ab_ hsome).2.2.2.1, rfl⟩)
        hpa3' hsa3')
  constructor
  · intro hpq_ne
    dsimp only [preP, args9]; unfold_ctx
    sm_step
    apply wpCall_gpr0_auto c.callShim (xs := []) rfl rfl
    · dsimp only [rustNoAllocShimSpec]; exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.refl _)
    · dsimp only [rustNoAllocShimSpec]; rw [AtomSep.emp_sepConj]
      prog_steps_block
      have hpq_toNat : (BitVec.ofNat 64 c.pqMsg.length).toNat = c.pqMsg.length := by
        have := c.hpq63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply wpCall_gpr1_auto (c.callAlloc pa2 sa2) (xs := [_, _]) rfl rfl
      · dsimp only [rdlAllocSpec]; unfold_gpr
        refine sep_pull_pure_frame ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact c.hpqMax,
          by decide, by rw [hpq_toNat]; change 1 ≤ c.pqMsg.length; omega,
          by rw [hpq_toNat]; exact hpa_pq, by rw [hpq_toNat]; exact hsa_pq⟩ (by sep_cancel; exact Entails.refl _)
      · intro pqOut
        dsimp only [rdlAllocSpec]; unfold_gpr; simp only [hpq_toNat]
        refine elim_pure_l fun ⟨hpqOutNe, _, _, hpqOutBd⟩ => ?_
        prog_steps_block
        prog_branch_false by simp [hpqOutNe]
        sm_step
        rw [show ptsToUninit pqOut c.pqMsg.length =
          ptsToUninit pqOut (BitVec.ofNat 64 c.pqMsg.length).toNat by rw [hpq_toNat]]
        apply wpCall_gpr1_auto (c.callMemcpy c.dqPq c.pqMsg) (xs := [_, _, _]) rfl rfl
        · dsimp only [memcpyUninitSpec]; unfold_gpr
          exact sep_pull_pure_frame ⟨by rw [hpq_toNat], by rw [hpq_toNat]; exact hpqOutBd,
            by rw [hpq_toNat]; exact hpqNw⟩ (by sep_cancel; exact Entails.refl _)
        · intro _mc
          dsimp only [memcpyUninitSpec]; unfold_gpr
          refine drop_memcpy_eq ?_
          prog_steps_block
          rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
          · rw [ha0 ha]
            prog_branch_true
            exact Entails.trans
              (by dsimp only [dead66]; unfold_ctx; simp only [SmNewMutCtx.pqOwn, hpq_ne, ↓reduceIte]; sep_cancel)
              (hb64_none pqOut _ (pa2 - mallocPhysCost c.pqMsg.length)
                (sa2 - mallocSlotsCost c.pqMsg.length) ha
                (fun h => absurd h hpq_ne) (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hpa3 hsa3)
          · prog_branch_false by rw [(haSome ab_ ha).1]; decide
            exact Entails.trans
              (by unfold_ctx; simp only [SmNewMutCtx.pqOwn, hpq_ne, ↓reduceIte]; sep_cancel)
              (hb48_some pqOut (pa2 - mallocPhysCost c.pqMsg.length)
                (sa2 - mallocSlotsCost c.pqMsg.length) ab_ ha
                (fun h => absurd h hpq_ne) (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hpa3 hsa3)
  · intro hpq_0
    dsimp only [preP, args9]
    sm_step
    rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
    · rw [ha0 ha]
      prog_branch_false
      exact Entails.trans
        (by dsimp only [dead66]; simp only [SmNewMutCtx.pqOwn, hpq_0, ↓reduceIte]; sep_cancel)
        (hb64_none 1#64 _ pa2 sa2 ha (fun _ => rfl) (fun h => absurd hpq_0 h) (by omega) (by omega))
    · prog_branch_true by rw [(haSome ab_ ha).1]; decide
      exact Entails.trans
        (by simp only [SmNewMutCtx.pqOwn, hpq_0, ↓reduceIte]; sep_cancel)
        (hb48_some 1#64 pa2 sa2 ab_ ha (fun _ => rfl) (fun h => absurd hpq_0 h) (by omega) (by omega))

-- Stage 3a: B39..B45/B62 — compute_mac, append 8B MAC, clone ctOutPtr -> B46/B63
private theorem smMut_b39_mac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
      addrCapWord addrLenWord pqCapWord : BitVec 64)
    (pa sa : Nat) (content : List (BitVec 8)) (deadAlloca : SepProp)
    (hReclaim :
      (deadAlloca ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
        ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
        ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
        ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
        ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
        ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
        ptsToUninit (c.ab 0 + 240#64) 24 ∗
        ptsToUninit (c.ab 0 + 264#64) 56) ⊢ |==> ptsToUninit (c.ab 0) 320)
    (hcontent : content = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hserLen63 : content.length + 8 < 2 ^ 63) (hcontent58 : content.length < 2 ^ 58)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
      addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (haBufEq : ∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord)
    (hpaMac : 2 * mallocPhysCost 33 + mallocPhysCost c.ct.length + mallocPhysCost c.pqMsg.length ≤ pa)
    (hsaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost c.ct.length + mallocSlotsCost c.pqMsg.length ≤ sa)
    (hpaMin : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      computeMacPhysAfter pa - mallocPhysCost c.ct.length - mallocPhysCost c.pqMsg.length)
    (hsaMin : c.slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter sa - mallocSlotsCost c.ct.length - mallocSlotsCost c.pqMsg.length) :
    (deadAlloca ∗
      ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
      ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
      ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
      ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
      ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
      ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
      ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
      ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
      ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
      ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
      ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
      ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
      ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
      VecU8CapOwn (c.ab 0 + 240#64) serPtr (content.length + 8) content ∗
      ptsToUninit (c.ab 0 + 264#64) 56 ∗ ptsToUninit c.sretPtr 120 ∗
      ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.m.Block serPtr (content.length + 8) ∗
      c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa sa) ⊢
    c.wpBlk 39
      [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 32#64, .int .w64 addrCapWord,
       .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 content.length),
       .int .w64 (BitVec.ofNat 64 c.pqMsg.length), .int .w64 c.fp, .int .w64 33#64] := by
  have hab0_bd := c.hab0_bd; have hmacNw := c.hmacNw; have hctNw := c.hctNw
  unfold_ctx
  have hVecUnf : VecU8CapOwn (c.ab 0 + 240#64) serPtr (content.length + 8) content =
      (⌜(c.ab 0 + 240#64).toNat + 24 ≤ 2 ^ 64 ∧ content.length ≤ content.length + 8 ∧
        0 < content.length + 8 ∧ content.length + 8 < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧
        serPtr.toNat + (content.length + 8) ≤ 2 ^ 64⌝ ∗
      ptsToU64 (c.ab 0 + 240#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsToU64 (c.ab 0 + 240#64 + 8#64) .full serPtr ∗
      ptsToU64 (c.ab 0 + 240#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
      ptsTo serPtr .full content ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (content.length + 8 - content.length)) := rfl
  have hVecPlain : VecU8CapOwn (c.ab 0 + 240#64) serPtr (content.length + 8) content ⊢
      (ptsToU64 (c.ab 0 + 240#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsToU64 (c.ab 0 + 248#64) .full serPtr ∗
      ptsToU64 (c.ab 0 + 256#64) .full (BitVec.ofNat 64 content.length) ∗
      ptsTo serPtr .full content ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 content.length) 8) := by
    rw [hVecUnf,
      show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
      show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega,
      show content.length + 8 - content.length = 8 by omega]
    exact AtomSep.sepConj_elim_right _ _
  sep_apply hVecPlain
  prog_alloca_split (c.ab 0 + 264#64) into [48, 8]
  sm_enter_cut protoSignalMsgNew_l1
  prog_steps_block
  rw [c.fp_sub38]
  apply wpCall_gpr1_auto (c.callMac (c.ab 0 + 264#64) c.localIkPtr c.remoteIkPtr c.macKeyPtr
    serPtr c.dqLik c.dqRik c.dqMac .full c.localIk c.remoteIk c.macKey content pa sa)
    (xs := [_, _, _, _, _, _, _]) rfl rfl
  · dsimp only [computeMacSpecOf]; unfold_gpr
    exact sep_pull_pure_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by bv_omega, hmacNw, by omega,
      hcontent58, by rw [hcontent]; simp [serializeContent], by omega, by omega⟩
      (by sep_cancel; exact Entails.refl _)
  · intro _macRet
    dsimp only [computeMacSpecOf]
    rw [smNew_ptsToU64_of_len8 (c.ab 0 + 264#64 + 8#64) _
      (c.hmacLen8 c.localIk c.remoteIk c.macKey content),
      show c.ab 0 + 264#64 + 8#64 = c.ab 0 + 272#64 by bv_omega,
      show c.ab 0 + 264#64 + 16#64 = c.ab 0 + 280#64 by bv_omega]
    prog_steps_block
    prog_branch_false
    -- B40
    sm_enter_cut protoSignalMsgNew_l1
    prog_steps_block
    prog_branch_false by
      rw [smNew_bv64_sub_ofNat (content.length + 8) content.length hserLen63 (by omega),
        show content.length + 8 - content.length = 8 by omega]
      decide
    -- B41
    sm_step
    have hser_app : (ptsTo serPtr .full content ∗
        ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full
          (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0)) =
        ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) := by
      have hml := c.hmacLen8 c.localIk c.remoteIk c.macKey content
      rw [← smNew_ptsToU64_of_len8 _ _ hml, ptsTo_append (by omega)]
    rw [show BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 (content.length + 8) by
      simp [BitVec.ofNat_add]]
    prog_branch_true
    -- Pack retired B39..B41 slots into dead46
    let dead46 : SepProp :=
      deadAlloca ∗
      ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
      ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
      ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
      ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
      ptsToU64 (c.ab 0 + 240#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsToU64 (c.ab 0 + 248#64) .full serPtr ∗
      ptsToU64 (c.ab 0 + 256#64) .full (BitVec.ofNat 64 content.length) ∗
      ptsToU64 (c.ab 0 + 264#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
      ptsToU64 (c.ab 0 + 272#64) .full (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0) ∗
      ptsToUninit (c.ab 0 + 280#64) 32 ∗
      ptsToUninit (c.ab 0 + 312#64) 8
    have hVecRec :
        (ptsToU64 (c.ab 0 + 240#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
         ptsToU64 (c.ab 0 + 248#64) .full serPtr ∗
         ptsToU64 (c.ab 0 + 256#64) .full (BitVec.ofNat 64 content.length)) ⊢
        |==> ptsToUninit (c.ab 0 + 240#64) 24 := by
      have : (c.ab 0 + 240#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      rw [show c.ab 0 + 248#64 = c.ab 0 + 240#64 + 8#64 by bv_omega,
        show c.ab 0 + 256#64 = c.ab 0 + 240#64 + 16#64 by bv_omega]
      prog_alloca_reclaim
    have hMacRec :
        (ptsToU64 (c.ab 0 + 264#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
         ptsToU64 (c.ab 0 + 272#64) .full (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0) ∗
         ptsToUninit (c.ab 0 + 280#64) 32 ∗
         ptsToUninit (c.ab 0 + 312#64) 8) ⊢
        |==> ptsToUninit (c.ab 0 + 264#64) 56 := by
      have : (c.ab 0 + 264#64).toNat + 56 ≤ 2 ^ 64 := by bv_omega
      rw [show c.ab 0 + 272#64 = c.ab 0 + 264#64 + 8#64 by bv_omega,
        show c.ab 0 + 280#64 = c.ab 0 + 264#64 + 16#64 by bv_omega,
        show c.ab 0 + 312#64 = c.ab 0 + 264#64 + 48#64 by bv_omega]
      prog_alloca_reclaim
    have hRec46 :
        (dead46 ∗
          ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
          ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗ ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
          ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
          ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
          ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗ ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
          ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen) ⊢
        |==> ptsToUninit (c.ab 0) 320 := by
      refine Entails.trans (by dsimp only [dead46]; sep_perm)
        (Entails.trans (sepConj_mono hVecRec (sepConj_mono hMacRec (AtomSep.bupd_intro _))) ?_)
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))
        (Entails.trans (AtomSep.bupd_sepConj _ _)
          (Entails.trans (AtomSep.bupd_mono (Entails.trans (by sep_perm) hReclaim))
            (Entails.of_eq (AtomSep.bupd_trans _))))
    -- B43
    sm_step
    let pa1 := computeMacPhysAfter pa
    let sa1 := computeMacSlotsAfter sa
    have hpa_ct : mallocPhysCost c.ct.length ≤ pa1 := by dsimp only [pa1, computeMacPhysAfter]; omega
    have hsa_ct : mallocSlotsCost c.ct.length ≤ sa1 := by dsimp only [sa1, computeMacSlotsAfter]; omega
    by_cases hc0 : c.ct.length = 0
    · prog_branch_true by simp [hc0]
      sm_step
      have hpq := smMut_b46_pq_out c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
        addrCapWord addrLenWord pqCapWord 1#64 pa1 sa1 content dead46 hRec46 hcontent hserLen63
        hrkNe hrkBd hct0 hctNz (fun _ => rfl) (fun h => absurd hc0 h) hpq0 hpqNz hserNe hserBd
        ha0 haSome haBufEq (by dsimp only [pa1, computeMacPhysAfter]; omega)
        (by dsimp only [sa1, computeMacSlotsAfter]; omega) (by omega) (by omega)
      by_cases hp0 : c.pqMsg.length = 0
      · prog_branch_false by simp [hp0]
        refine Entails.trans ?_ (hpq.2 hp0)
        dsimp only [dead46]; unfold_ctx
        simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]
        sep_rw [Entails.of_eq hser_app]; sep_cancel
      · prog_branch_true by
          have hnz := smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0
          simp [bne, hnz]
        refine Entails.trans ?_ (hpq.1 hp0)
        dsimp only [dead46]; unfold_ctx
        simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]
        sep_rw [Entails.of_eq hser_app]; sep_cancel
    · prog_branch_false by
        rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0]
      sm_step
      apply wpCall_gpr0_auto c.callShim (xs := []) rfl rfl
      · dsimp only [rustNoAllocShimSpec]; exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.refl _)
      · dsimp only [rustNoAllocShimSpec]; rw [AtomSep.emp_sepConj]
        prog_steps_block
        have hct_toNat : (BitVec.ofNat 64 c.ct.length).toNat = c.ct.length := by
          have := c.hct63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        apply wpCall_gpr1_auto (c.callAlloc pa1 sa1) (xs := [_, _]) rfl rfl
        · dsimp only [rdlAllocSpec]; unfold_gpr
          refine sep_pull_pure_frame ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact c.hctMax,
            by decide, by rw [hct_toNat]; change 1 ≤ c.ct.length; omega,
            by rw [hct_toNat]; exact hpa_ct, by rw [hct_toNat]; exact hsa_ct⟩ (by sep_cancel; exact Entails.refl _)
        · intro ctOut
          dsimp only [rdlAllocSpec]; unfold_gpr; simp only [hct_toNat]
          refine elim_pure_l fun ⟨hctOutNe, _, _, hctOutBd⟩ => ?_
          prog_steps_block
          prog_branch_false by simp [hctOutNe]
          sm_step
          rw [show ptsToUninit ctOut c.ct.length =
            ptsToUninit ctOut (BitVec.ofNat 64 c.ct.length).toNat by rw [hct_toNat]]
          apply wpCall_gpr1_auto (c.callMemcpy c.dqCt c.ct) (xs := [_, _, _]) rfl rfl
          · dsimp only [memcpyUninitSpec]; unfold_gpr
            exact sep_pull_pure_frame ⟨by rw [hct_toNat], by rw [hct_toNat]; exact hctOutBd,
              by rw [hct_toNat]; exact hctNw⟩ (by sep_cancel; exact Entails.refl _)
          · intro _mc
            dsimp only [memcpyUninitSpec]; unfold_gpr
            refine drop_memcpy_eq ?_
            prog_steps_block
            have hpq := smMut_b46_pq_out c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
              addrCapWord addrLenWord pqCapWord ctOut (pa1 - mallocPhysCost c.ct.length)
              (sa1 - mallocSlotsCost c.ct.length) content dead46 hRec46 hcontent hserLen63
              hrkNe hrkBd hct0 hctNz (fun h => absurd h hc0) (fun _ => ⟨hctOutNe, hctOutBd⟩)
              hpq0 hpqNz hserNe hserBd ha0 haSome haBufEq
              (by dsimp only [pa1, computeMacPhysAfter]; omega)
              (by dsimp only [sa1, computeMacSlotsAfter]; omega) (by omega) (by omega)
            by_cases hp0 : c.pqMsg.length = 0
            · prog_branch_true by simp [hp0]
              refine Entails.trans ?_ (hpq.2 hp0)
              dsimp only [dead46]; unfold_ctx
              simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]
              sep_rw [Entails.of_eq hser_app]; sep_cancel
            · prog_branch_false by
                rw [smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0]
              refine Entails.trans ?_ (hpq.1 hp0)
              dsimp only [dead46]; unfold_ctx
              simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]
              sep_rw [Entails.of_eq hser_app]; sep_cancel

-- Stage 2c: B35..B38 — Field 6 addresses (36B) when serializedAddrs = some ab_
private theorem smMut_b35_addr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
      addrCapWord addrLenWord pqCapWord : BitVec 64)
    (pa sa cap : Nat) (bs5 bs6 ab_ : List (BitVec 8)) (deadAlloca : SepProp)
    (hReclaim :
      (deadAlloca ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
        ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
        ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
        ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
        ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
        ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
        ptsToUninit (c.ab 0 + 240#64) 24 ∗
        ptsToUninit (c.ab 0 + 264#64) 56) ⊢ |==> ptsToUninit (c.ab 0) 320)
    (hsome : c.serializedAddrs = some ab_)
    (hbs6_def : bs6 = bs5 ++ encodeBytesField 6 c.serializedAddrs)
    (hbs6_eq : bs6 = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hcapEq : cap = bs6.length + 8) (hcap63 : cap < 2 ^ 63) (hbs6_58 : bs6.length < 2 ^ 58)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (haCap : addrCapWord = 36#64) (habNe : addrBufPtr ≠ 0#64)
    (habBd : addrBufPtr.toNat + 36 ≤ 2 ^ 64) (hab36 : ab_.length = 36)
    (haLen : addrLenWord = 36#64) (haBufEq : aBuf = addrBufPtr) (haLenEq : aLen = addrLenWord)
    (hpaMac : 2 * mallocPhysCost 33 + mallocPhysCost c.ct.length + mallocPhysCost c.pqMsg.length ≤
      pa - mallocPhysCost cap)
    (hsaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost c.ct.length + mallocSlotsCost c.pqMsg.length ≤
      sa - mallocSlotsCost cap)
    (hpaMin : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      computeMacPhysAfter (pa - mallocPhysCost cap) - mallocPhysCost c.ct.length -
        mallocPhysCost c.pqMsg.length)
    (hsaMin : c.slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter (sa - mallocSlotsCost cap) - mallocSlotsCost c.ct.length -
        mallocSlotsCost c.pqMsg.length) :
    (deadAlloca ∗
      ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗
      ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
      ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
      ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
      ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
      ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
      ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
      ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
      ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
      ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
      ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
      ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
      ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
      VecU8CapOwn (c.ab 0 + 240#64) serPtr cap bs5 ∗
      ptsToUninit (c.ab 0 + 264#64) 56 ∗ ptsToUninit c.sretPtr 120 ∗
      ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.m.Block serPtr cap ∗ c.addrBuf addrBufPtr ∗
      c.roFrame ∗ c.m.Heap (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap)) ⊢
    c.wpBlk 35
      [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 32#64, .int .w64 addrCapWord,
       .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 bs5.length),
       .int .w64 (BitVec.ofNat 64 c.pqMsg.length), .int .w64 c.fp, .int .w64 33#64] := by
  have hab0_bd := c.hab0_bd
  subst haBufEq; subst haLenEq
  have hbs5_lt : bs5.length < cap := by
    have : bs5.length ≤ bs6.length := by rw [hbs6_def, List.length_append]; omega
    omega
  sep_apply (vecU8CapOwn_open_push1_plain (c.ab 0 + 240#64) serPtr cap bs5 (by omega))
  rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
    show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
  -- B35
  sm_enter_cut protoSignalMsgNew_l1
  prog_steps_block
  prog_branch_false by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs5.length < 2 ^ 64)] at this
    omega
  -- B36
  sm_enter_cut protoSignalMsgNew_l1
  prog_steps_block
  rw [c.fp_sub50, c.fp_c0]
  rw [show BitVec.ofNat 64 bs5.length + 1#64 = BitVec.ofNat 64 (bs5.length + 1) by
    simp [BitVec.ofNat_add]]
  have hClose6 := vecU8CapOwn_close_push1 (c.ab 0 + 240#64) serPtr cap bs5 0x32#8
    (by bv_omega) (by omega) hcap63 hserNe hserBd
  rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
    show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose6
  have hf6_eq : encodeBytesField 6 (some ab_) = [0x32#8] ++ encodeVarint 36#64 ++ ab_ := by
    rw [encodeBytesField_eq_spqr rfl, hab36]; rfl
  have hf6_len : (bs5 ++ [0x32#8]).length + (encodeVarint 36#64).length + 36 ≤ cap := by
    have h6 : bs6.length = bs5.length + (encodeBytesField 6 (some ab_)).length := by
      rw [hbs6_def, hsome, List.length_append]
    rw [hf6_eq] at h6; simp only [List.length_append, hab36] at h6 ⊢; omega
  rw [haLen]
  sep_apply hClose6
  apply wpCall_gpr1_auto (c.callEncVar 36#64 (c.ab 0 + 240#64) serPtr cap (bs5 ++ [0x32#8]))
    (xs := [_, _]) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; unfold_gpr
    exact sep_pull_pure_frame ⟨rfl, rfl, by omega⟩ (by sep_cancel; exact Entails.refl _)
  · intro _ev6
    dsimp only [prostEncodeVarintCapSpec]
    set bs5a := (bs5 ++ [0x32#8]) ++ encodeVarint 36#64
    have hbs5a_le : bs5a.length + 36 ≤ cap := by
      dsimp only [bs5a]; simp only [List.length_append] at hf6_len ⊢; omega
    sep_apply (vecU8CapOwn_open_copy_plain (c.ab 0 + 240#64) serPtr cap 36 bs5a hbs5a_le)
    rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
      show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
    prog_steps_block
    prog_branch_false by
      exact smNew_sub_ult_false cap bs5a.length 36 hcap63 hbs5a_le
    -- B37
    sm_step
    -- B38
    sm_enter_cut protoSignalMsgNew_l1
    prog_steps_block
    try rw [c.fp_b8]
    try prog_steps_block
    rw [show c.addrBuf aBuf = (ptsTo aBuf .full ab_ ∗ c.m.Block aBuf 36) by
      simp [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hsome]]
    apply wpCall_gpr1_auto (c.callMemcpy .full ab_) (xs := [_, _, _]) rfl rfl
    · dsimp only [memcpyUninitSpec]; unfold_gpr
      exact sep_pull_pure_frame ⟨by rw [hab36]; rfl,
        smNew_bv64_add_bound serPtr bs5a.length 36 cap hserBd hbs5a_le, habBd⟩
        (by sep_cancel; exact Entails.refl _)
    · intro _mc6
      dsimp only [memcpyUninitSpec]; unfold_gpr
      refine drop_memcpy_eq ?_
      prog_steps 3
      rw [show BitVec.ofNat 64 bs5a.length + 36#64 = BitVec.ofNat 64 (bs5a.length + ab_.length) by
        rw [hab36]; simp [BitVec.ofNat_add],
        show ptsToUninit (serPtr + BitVec.ofNat 64 (bs5a.length + 36)) (cap - (bs5a.length + 36)) =
          ptsToUninit (serPtr + BitVec.ofNat 64 (bs5a.length + ab_.length))
            (cap - (bs5a.length + ab_.length)) by rw [hab36]]
      have hCloseC := vecU8CapOwn_close_copy (c.ab 0 + 240#64) serPtr cap bs5a ab_
        (by bv_omega) (by rw [hab36]; exact hbs5a_le) (by omega) hcap63 hserNe hserBd
      rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
        show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hCloseC
      have hbs6_app : bs5a ++ ab_ = bs6 := by
        dsimp only [bs5a]; rw [hbs6_def, hsome, hf6_eq]; simp [List.append_assoc]
      rw [show bs5a.length + ab_.length = bs6.length by rw [← List.length_append, hbs6_app]] at hCloseC ⊢
      refine Entails.trans ?_
        (smMut_b39_mac c rkPtr ctTmpPtr pqTmpPtr serPtr aBuf aBuf aLen addrCapWord
          aLen pqCapWord (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap) bs6 deadAlloca
          hReclaim hbs6_eq (by omega) hbs6_58 hrkNe hrkBd hct0 hctNz
          hpq0 hpqNz hserNe (by omega) (fun hn => by rw [hsome] at hn; cases hn)
          (fun ab2 hs2 => by rw [hsome] at hs2; cases hs2; exact ⟨haCap, habNe, habBd, hab36, haLen⟩)
          (fun _ _ => ⟨rfl, rfl⟩) hpaMac hsaMac hpaMin hsaMin)
      sep_apply hCloseC
      rw [hbs6_app, hcapEq,
        show ptsToU64 (c.ab 0 + 216#64) .full 36#64 = ptsToU64 (c.ab 0 + 216#64) .full aLen by rw [haLen]]
      simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hsome, Option.elim]
      sep_cancel

-- Stage 2b: B27..B34 — Field 5 pqRatchet + Field 6 dispatch
private theorem smMut_b27_rest {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
      addrCapWord addrLenWord pqCapWord : BitVec 64)
    (pa sa cap : Nat) (bs4 bs5 bs6 : List (BitVec 8)) (deadAlloca : SepProp)
    (hReclaim : ∀ v8 v72 : BitVec 64,
      (deadAlloca ∗
        ptsToU64 (c.ab 0 + 8#64) .full v8 ∗
        ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
        ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
        ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
        ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
        ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 72#64) .full v72 ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
        ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
        ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
        ptsToUninit (c.ab 0 + 240#64) 24 ∗
        ptsToUninit (c.ab 0 + 264#64) 56) ⊢ |==> ptsToUninit (c.ab 0) 320)
    (hbs5_def : bs5 = bs4 ++ encodeBytesField 5 (if c.pqMsg.isEmpty then none else some c.pqMsg))
    (hbs6_def : bs6 = bs5 ++ encodeBytesField 6 c.serializedAddrs)
    (hbs6_eq : bs6 = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hcapEq : cap = bs6.length + 8) (hcap63 : cap < 2 ^ 63) (hbs6_58 : bs6.length < 2 ^ 58)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
      addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (haBufEq : ∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord)
    (hpaMac : 2 * mallocPhysCost 33 + mallocPhysCost c.ct.length + mallocPhysCost c.pqMsg.length ≤
      pa - mallocPhysCost cap)
    (hsaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost c.ct.length + mallocSlotsCost c.pqMsg.length ≤
      sa - mallocSlotsCost cap)
    (hpaMin : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      computeMacPhysAfter (pa - mallocPhysCost cap) - mallocPhysCost c.ct.length -
        mallocPhysCost c.pqMsg.length)
    (hsaMin : c.slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter (sa - mallocSlotsCost cap) - mallocSlotsCost c.ct.length -
        mallocSlotsCost c.pqMsg.length) :
    (deadAlloca ∗
      ptsToUninit (c.ab 0 + 8#64) 8 ∗
      ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
      ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗
      ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
      ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗
      ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
      ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
      ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
      ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
      ptsToU64 (c.ab 0 + 72#64) .full 32#64 ∗
      ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
      ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
      ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗
      ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗
      ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
      VecU8CapOwn (c.ab 0 + 240#64) serPtr cap bs4 ∗
      ptsToUninit (c.ab 0 + 264#64) 56 ∗ ptsToUninit c.sretPtr 120 ∗
      ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.m.Block serPtr cap ∗ c.addrBuf addrBufPtr ∗
      c.roFrame ∗ c.m.Heap (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap)) ⊢
    c.wpBlk 27
      [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 pqCapWord, .int .w64 c.sretPtr,
       .int .w64 (BitVec.ofNat 64 bs4.length), .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
       .int .w64 c.fp, .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr] := by
  have hab0_bd := c.hab0_bd
  let deadNext : SepProp := deadAlloca ∗ ptsToU64 (c.ab 0 + 200#64) .full addrCapWord
  have hRecNext :
      (deadNext ∗
        ptsToU64 (c.ab 0 + 8#64) .full rkPtr ∗ ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗ ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
        ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗ ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
        ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗ ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
        ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full ctTmpPtr ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗ ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
        ptsToUninit (c.ab 0 + 240#64) 24 ∗ ptsToUninit (c.ab 0 + 264#64) 56) ⊢
      |==> ptsToUninit (c.ab 0) 320 :=
    Entails.trans (by dsimp only [deadNext]; sep_perm) (hReclaim rkPtr ctTmpPtr)
  sm_step
  by_cases hp0 : c.pqMsg.length = 0
  · have hpq_emp : c.pqMsg = [] := List.eq_nil_of_length_eq_zero hp0
    have hbs5_eq4 : bs5 = bs4 := by rw [hbs5_def]; simp [hpq_emp, encodeBytesField]
    prog_branch_true by rw [hpq0 hp0]; decide
    -- B34
    sm_step
    rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
    · have hbs6_eq4 : bs6 = bs4 := by rw [hbs6_def, ha, hbs5_eq4]; simp [encodeBytesField]
      prog_branch_true by rw [ha0 ha]; decide
      rw [← hbs6_eq4]
      refine Entails.trans ?_
        (smMut_b39_mac c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen addrCapWord
          addrLenWord pqCapWord (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap)
          bs6 deadNext hRecNext hbs6_eq (by omega) hbs6_58
          hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe (by omega)
          ha0 haSome haBufEq hpaMac hsaMac hpaMin hsaMin)
      dsimp only [deadNext]; rw [hcapEq]
      simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, Option.elim]
      sep_cancel
    · obtain ⟨hac, habNe, habBd, hab36, hal⟩ := haSome ab_ ha
      obtain ⟨haBuf, haLen⟩ := haBufEq ab_ ha
      prog_branch_false by rw [hac]; decide
      rw [← hbs5_eq4]
      refine Entails.trans ?_
        (smMut_b35_addr c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen addrCapWord
          addrLenWord pqCapWord pa sa cap bs5 bs6 ab_ deadNext hRecNext ha hbs6_def hbs6_eq
          hcapEq hcap63 hbs6_58 hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd hac habNe
          habBd hab36 hal haBuf haLen hpaMac hsaMac hpaMin hsaMin)
      dsimp only [deadNext]; sep_cancel
  · obtain ⟨hpqCapEq, hpqNe, hpqBd⟩ := hpqNz hp0
    have hpq_ne_emp : c.pqMsg.isEmpty = false := by cases h : c.pqMsg <;> simp [h] at hp0 ⊢
    prog_branch_false by
      rw [hpqCapEq]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := c.hpq63; bv_omega
    have hbs4_lt : bs4.length < cap := by
      have : bs4.length ≤ bs6.length := by rw [hbs6_def, hbs5_def, List.length_append, List.length_append]; omega
      omega
    sep_apply (vecU8CapOwn_open_push1_plain (c.ab 0 + 240#64) serPtr cap bs4 (by omega))
    rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
      show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
    -- B28
    sm_enter_cut protoSignalMsgNew_l1
    prog_steps_block
    prog_branch_false by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bs4.length < 2 ^ 64)] at this
      omega
    -- B29
    sm_enter_cut protoSignalMsgNew_l1
    prog_steps_block
    rw [c.fp_sub50, c.fp_c0]
    rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by
      simp [BitVec.ofNat_add]]
    have hClose5 := vecU8CapOwn_close_push1 (c.ab 0 + 240#64) serPtr cap bs4 0x2a#8
      (by bv_omega) (by omega) hcap63 hserNe hserBd
    rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
      show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose5
    have hf5_eq : encodeBytesField 5 (some c.pqMsg) =
        [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 c.pqMsg.length) ++ c.pqMsg := by
      rw [encodeBytesField_eq_spqr rfl]; rfl
    have hf5_len : (bs4 ++ [0x2a#8]).length +
        (encodeVarint (BitVec.ofNat 64 c.pqMsg.length)).length + c.pqMsg.length ≤ cap := by
      have h5 : bs5.length ≤ bs6.length := by rw [hbs6_def, List.length_append]; omega
      rw [hbs5_def, hpq_ne_emp] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
      rw [hf5_eq] at h5; simp only [List.length_append] at h5 ⊢; omega
    sep_apply hClose5
    apply wpCall_gpr1_auto (c.callEncVar (BitVec.ofNat 64 c.pqMsg.length)
      (c.ab 0 + 240#64) serPtr cap (bs4 ++ [0x2a#8])) (xs := [_, _]) rfl rfl
    · dsimp only [prostEncodeVarintCapSpec]; unfold_gpr
      exact sep_pull_pure_frame ⟨rfl, rfl, by omega⟩ (by sep_cancel; exact Entails.refl _)
    · intro _ev5
      dsimp only [prostEncodeVarintCapSpec]
      set bs4a := (bs4 ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 c.pqMsg.length)
      have hbs4a_le : bs4a.length + c.pqMsg.length ≤ cap := by
        dsimp only [bs4a]; simp only [List.length_append] at hf5_len ⊢; omega
      sep_apply (vecU8CapOwn_open_copy_plain (c.ab 0 + 240#64) serPtr cap c.pqMsg.length bs4a hbs4a_le)
      rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
        show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
      prog_steps_block
      prog_branch_false by
        exact smNew_sub_ult_false cap bs4a.length c.pqMsg.length hcap63 hbs4a_le
      -- B30
      sm_step
      prog_branch_false by
        rw [smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0]
      -- B31
      sm_enter_cut protoSignalMsgNew_l1
      prog_steps_block
      try rw [c.fp_b8]
      try prog_steps_block
      rw [show c.pqOwn pqTmpPtr = (ptsTo pqTmpPtr .full c.pqMsg ∗ c.m.Block pqTmpPtr c.pqMsg.length) by
        simp [SmNewMutCtx.pqOwn, hp0]]
      have hpq_toNat : (BitVec.ofNat 64 c.pqMsg.length).toNat = c.pqMsg.length := by
        have := c.hpq63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) c.pqMsg.length =
        ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) (BitVec.ofNat 64 c.pqMsg.length).toNat by
        rw [hpq_toNat]]
      apply wpCall_gpr1_auto (c.callMemcpy .full c.pqMsg) (xs := [_, _, _]) rfl rfl
      · dsimp only [memcpyUninitSpec]; unfold_gpr
        exact sep_pull_pure_frame ⟨by rw [hpq_toNat],
          by rw [hpq_toNat]; exact smNew_bv64_add_bound serPtr bs4a.length c.pqMsg.length cap hserBd hbs4a_le,
          by rw [hpq_toNat]; exact hpqBd⟩ (by sep_cancel; exact Entails.refl _)
      · intro _mc5
        dsimp only [memcpyUninitSpec]; unfold_gpr
        refine drop_memcpy_eq ?_
        prog_steps_block
        try rw [c.fp_c0]
        try prog_steps_block
        rw [show BitVec.ofNat 64 bs4a.length + BitVec.ofNat 64 c.pqMsg.length =
          BitVec.ofNat 64 (bs4a.length + c.pqMsg.length) by simp [BitVec.ofNat_add]]
        have hClose5c := vecU8CapOwn_close_copy (c.ab 0 + 240#64) serPtr cap bs4a c.pqMsg
          (by bv_omega) hbs4a_le (by omega) hcap63 hserNe hserBd
        rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
          show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose5c
        have hbs5_app : bs4a ++ c.pqMsg = bs5 := by
          dsimp only [bs4a]; rw [hbs5_def, hpq_ne_emp]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hf5_eq]; simp [List.append_assoc]
        -- B32 (already stepped by prog_steps_block above)
        have hbs5_len : bs4a.length + c.pqMsg.length = bs5.length := by
          rw [← List.length_append, hbs5_app]
        rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
        · have hbs6_eq5 : bs6 = bs5 := by rw [hbs6_def, ha]; simp [encodeBytesField]
          prog_branch_false by rw [ha0 ha]; decide
          sm_enter_cut protoSignalMsgNew_l1
          prog_steps 1
          rw [hbs5_len, ← hbs6_eq5] at hClose5c ⊢
          refine Entails.trans ?_
            (smMut_b39_mac c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen addrCapWord
              addrLenWord pqCapWord (pa - mallocPhysCost cap)
              (sa - mallocSlotsCost cap) bs6 deadNext hRecNext hbs6_eq (by omega) hbs6_58
              hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe (by omega)
              ha0 haSome haBufEq hpaMac hsaMac hpaMin hsaMin)
          dsimp only [deadNext]
          sep_apply hClose5c
          rw [hbs5_app, ← hbs6_eq5, hcapEq]
          simp only [SmNewMutCtx.pqOwn, SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hp0, ha, Option.elim, ↓reduceIte]
          sep_cancel
        · obtain ⟨hac, habNe, habBd, hab36, hal⟩ := haSome ab_ ha
          obtain ⟨haBuf, haLen⟩ := haBufEq ab_ ha
          prog_branch_true by rw [hac]; decide
          rw [hbs5_len] at hClose5c ⊢
          refine Entails.trans ?_
            (smMut_b35_addr c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen addrCapWord
              addrLenWord pqCapWord pa sa cap bs5 bs6 ab_ deadNext hRecNext ha hbs6_def hbs6_eq
              hcapEq hcap63 hbs6_58 hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd hac habNe
              habBd hab36 hal haBuf haLen hpaMac hsaMac hpaMin hsaMin)
          dsimp only [deadNext]
          sep_apply hClose5c
          rw [hbs5_app]
          simp only [SmNewMutCtx.pqOwn, hp0, ↓reduceIte]
          sep_cancel

-- Stage 2a: B9..B26 — wire encoded_len, alloc serPtr, encode fields 1..4 -> B27
set_option maxHeartbeats 600000 in
private theorem smMut_b9_wire {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr ctTmpPtr pqTmpPtr addrBufPtr pqCapWord addrCapWord addrLenWord : BitVec 64)
    (addrSome : Bool) (pa sa : Nat)
    (ha0 : c.serializedAddrs = none → addrSome = false ∧ addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrSome = true ∧ addrCapWord = 36#64 ∧
      addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hpaEq : pa = smNewPaD c.ct.length c.pqMsg.length c.physAvail (addrPhysOf addrSome))
    (hsaEq : sa = smNewSaD c.ct.length c.pqMsg.length c.slotsAvail (addrSlotsOf addrSome)) :
    (ptsToUninit (c.ab 0) 8 ∗
      ptsToUninit (c.ab 0 + 8#64) 8 ∗
      ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
      ptsToUninit (c.ab 0 + 24#64) 8 ∗
      ptsToUninit (c.ab 0 + 32#64) 4 ∗
      ptsToUninit (c.ab 0 + 36#64) 4 ∗
      ptsToUninit (c.ab 0 + 40#64) 8 ∗
      ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
      ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
      ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
      ptsToU64 (c.ab 0 + 72#64) .full 32#64 ∗
      ptsToUninit (c.ab 0 + 80#64) 4 ∗
      ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗
      ptsToUninit (c.ab 0 + 96#64) 8 ∗
      c.preAddrSlots addrCapWord addrBufPtr addrLenWord ∗
      ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa sa) ⊢
    c.wpBlk 9
      [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 c.srkPtr,
       .int .w64 (c.prevCounter.zeroExtend 64), .int .w64 (c.counter.zeroExtend 64),
       .int .w64 c.sretPtr, .int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
       .int .w64 c.fp, .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr, .int .w64 pqCapWord] := by
  have hab0_bd := c.hab0_bd; have hctMax := c.hctMax; have hpqMax := c.hpqMax
  have hmax63 := c.hmax63; have hlenMax := c.hlenMax
  unfold_ctx
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨c.ct.length, ctTmpPtr, c.ct.length⟩
      pqRatchet := if c.pqMsg.isEmpty then none else some ⟨c.pqMsg.length, pqTmpPtr, c.pqMsg.length⟩
      addresses := c.serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩
      counter := some c.counter, previousCounter := some c.prevCounter }
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ c.ct.length + c.pqMsg.length + 135 :=
    smNew_wireLen_le hdr c.ct.length c.pqMsg.length rfl rfl
      (by dsimp only [hdr]; cases c.pqMsg <;> rfl)
      (fun s hs => by
        dsimp only [hdr] at hs; cases ha : c.serializedAddrs with
        | none => simp [ha] at hs | some _ => simp [ha] at hs; subst hs; simp)
  set wireLen := protoWireSignalMessageEncodedLen hdr
  set cap := wireLen + 9
  have hcap63 := smNew_cap_le_63 c.ct.length c.pqMsg.length cap hctMax hpqMax (by omega)
  have hbud := smNew_budgets_ok c.ct.length c.pqMsg.length cap c.physAvail c.slotsAvail
    (addrPhysOf addrSome) (addrSlotsOf addrSome) (addrPhysOf_le addrSome)
    (addrSlotsOf_le addrSome) (by omega) c.hphys c.hslots
  have hcontent_len : (serializeContent protoSignalCodec c.ver c.srk c.counter c.prevCounter
      c.ct c.pqMsg c.serializedAddrs).length = 1 + wireLen :=
    smNew_content_len_eq c.ver c.srk c.counter c.prevCounter c.ct c.pqMsg c.serializedAddrs 36
      rkPtr ctTmpPtr pqTmpPtr addrBufPtr (fun ab_ hs => (haSome ab_ hs).2.2.2.2.1)
  prog_alloca_split (c.ab 0 + 128#64) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 4, 4, 4, 4, 80]
  have hPair104 : (ptsToU64 (c.ab 0 + 104#64) .full addrCapWord ∗
      ptsToU64 (c.ab 0 + 112#64) .full addrBufPtr) =
      ptsToU128 (c.ab 0 + 104#64) .full
        (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) := by
    rw [← smNew_u64_pair_eq_u128, BitVec.add_assoc]; rfl
  refine Entails.trans (by sep_rw [Entails.of_eq hPair104]; exact Entails.refl _) ?_
  -- B9
  sm_step
  have htr_c : BitVec.truncate 32 (c.counter.zeroExtend 64) = c.counter := by bv_omega
  have htr_pc : BitVec.truncate 32 (c.prevCounter.zeroExtend 64) = c.prevCounter := by bv_omega
  try rw [htr_c]
  try rw [htr_pc]
  have hPair200 : ptsToU128 (c.ab 0 + 200#64) .full
      (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) =
      (ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗
        ptsToU64 (c.ab 0 + 208#64) .full addrBufPtr) := by
    rw [← smNew_u64_pair_eq_u128, BitVec.add_assoc]; rfl
  have hCnt224 : (ptsToU32 (c.ab 0 + 224#64) .full 1#32 ∗ ptsToU32 (c.ab 0 + 228#64) .full c.counter) =
      ptsToU64 (c.ab 0 + 224#64) .full (1#64 ||| (c.counter.zeroExtend 64 <<< 32)) := by
    rw [show c.ab 0 + 228#64 = (c.ab 0 + 224#64) + 4#64 by bv_omega,
      ← smNew_u32_pair_of_pack (c.ab 0 + 224#64) 1#32 c.counter]; rfl
  have hPcnt232 : (ptsToU32 (c.ab 0 + 232#64) .full 1#32 ∗ ptsToU32 (c.ab 0 + 236#64) .full c.prevCounter) =
      ptsToU64 (c.ab 0 + 232#64) .full (1#64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) := by
    rw [show c.ab 0 + 236#64 = (c.ab 0 + 232#64) + 4#64 by bv_omega,
      ← smNew_u32_pair_of_pack (c.ab 0 + 232#64) 1#32 c.prevCounter]; rfl
  have hhdr_at :
      (ptsToU64 (c.ab 0 + 128#64) .full 33#64 ∗ ptsToU64 (c.ab 0 + 136#64) .full rkPtr ∗
       ptsToU64 (c.ab 0 + 144#64) .full 33#64 ∗
       ptsToU64 (c.ab 0 + 152#64) .full (BitVec.ofNat 64 c.ct.length) ∗
       ptsToU64 (c.ab 0 + 160#64) .full ctTmpPtr ∗
       ptsToU64 (c.ab 0 + 168#64) .full (BitVec.ofNat 64 c.ct.length) ∗
       ptsToU64 (c.ab 0 + 176#64) .full pqCapWord ∗ ptsToU64 (c.ab 0 + 184#64) .full pqTmpPtr ∗
       ptsToU64 (c.ab 0 + 192#64) .full (BitVec.ofNat 64 c.pqMsg.length) ∗
       ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗ ptsToU64 (c.ab 0 + 208#64) .full addrBufPtr ∗
       ptsToU64 (c.ab 0 + 216#64) .full addrLenWord ∗
       ptsToU64 (c.ab 0 + 224#64) .full (1#64 ||| (c.counter.zeroExtend 64 <<< 32)) ∗
       ptsToU64 (c.ab 0 + 232#64) .full (1#64 ||| (c.prevCounter.zeroExtend 64 <<< 32))) ⊢
      ProtoWireSignalMessageAt (c.ab 0 + 128#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    have h1 := smNew_pack_optSlot_some (c.ab 0 + 128#64) rkPtr 33 (by bv_omega) (by decide)
    have h2 := smNew_pack_optSlot_some (c.ab 0 + 128#64 + 0x18#64) ctTmpPtr c.ct.length
      (by bv_omega) c.hct63
    have h3 : (ptsToU64 (c.ab 0 + 176#64) .full pqCapWord ∗ ptsToU64 (c.ab 0 + 184#64) .full pqTmpPtr ∗
        ptsToU64 (c.ab 0 + 192#64) .full (BitVec.ofNat 64 c.pqMsg.length)) ⊢
        OptWireVecSlotAt (c.ab 0 + 128#64 + 0x30#64) .full hdr.pqRatchet := by
      dsimp only [hdr]; rw [show c.ab 0 + 128#64 + 0x30#64 = c.ab 0 + 176#64 by bv_omega]
      cases hp : c.pqMsg with
      | nil =>
        dsimp only [List.isEmpty]; rw [hpq0 (by simp [hp])]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_none_words (c.ab 0 + 176#64) pqTmpPtr
            (BitVec.ofNat 64 ([] : List (BitVec 8)).length) (by bv_omega)
      | cons a tl =>
        dsimp only [List.isEmpty]; rw [(hpqNz (by simp [hp])).1, hp]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_some (c.ab 0 + 176#64) pqTmpPtr (a :: tl).length
            (by bv_omega) (by rw [hp] at hpqMax; omega)
    have h4 : (ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗ ptsToU64 (c.ab 0 + 208#64) .full addrBufPtr ∗
        ptsToU64 (c.ab 0 + 216#64) .full addrLenWord) ⊢
        OptWireVecSlotAt (c.ab 0 + 128#64 + 0x48#64) .full hdr.addresses := by
      dsimp only [hdr]; rw [show c.ab 0 + 128#64 + 0x48#64 = c.ab 0 + 200#64 by bv_omega]
      cases ha : c.serializedAddrs with
      | none =>
        dsimp only [Option.map]; rw [(ha0 ha).2]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_none_words (c.ab 0 + 200#64) addrBufPtr addrLenWord (by bv_omega)
      | some ab_ =>
        dsimp only [Option.map]; obtain ⟨_, hac, _, _, _, hal⟩ := haSome ab_ ha
        rw [hac, hal]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_some (c.ab 0 + 200#64) addrBufPtr 36 (by bv_omega) (by decide)
    have h5 := smNew_pack_optU32 (c.ab 0 + 128#64 + 0x60#64) c.counter (by bv_omega)
    have h6 := smNew_pack_optU32 (c.ab 0 + 128#64 + 0x68#64) c.prevCounter (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hdr] at h1 h2 h3 h4 h5 h6 ⊢
    sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
  sep_rw [Entails.of_eq hPair200, Entails.of_eq hCnt224, Entails.of_eq hPcnt232]
  sep_apply hhdr_at
  apply wpCall_gpr1_auto (c.callEncLen (c.ab 0 + 128#64) .full hdr) (xs := [_]) rfl rfl
  · dsimp only [wireSignalMessageEncodedLenSpec]; unfold_gpr
    exact sep_pull_pure_frame ⟨rfl, by omega⟩ (by sep_cancel; exact Entails.refl _)
  · intro wlenRet
    dsimp only [wireSignalMessageEncodedLenSpec]; unfold_gpr
    refine elim_pure_l fun hwlen => ?_
    subst wlenRet
    have hwl63 : wireLen < 2 ^ 63 := by omega
    prog_steps_block
    prog_branch_false by
      exact smNew_uadd1_no_ovf _ hwl63
    -- B10
    sm_step
    prog_branch_false by
      have hlt : protoWireSignalMessageEncodedLen hdr < 2 ^ 63 := hwl63
      generalize protoWireSignalMessageEncodedLen hdr = wl at hlt ⊢
      simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, BitVec.toNat_add,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      rw [Nat.mod_eq_of_lt (by omega : wl < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : wl + 9 < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : wl + 1 < 18446744073709551616)]
      omega
    -- B11
    sm_step
    rw [show BitVec.ofNat 64 (protoWireSignalMessageEncodedLen hdr) + 9#64 = BitVec.ofNat 64 cap by
      simp [cap, wireLen, BitVec.ofNat_add]]
    prog_branch_true by
      exact smNew_and_msb_zero cap hcap63.1
    -- B14: store (counter, prevCounter) at ab 0 + 32/36, alloc serPtr of size cap
    sm_step
    try rw [htr_c]
    try rw [htr_pc]
    apply wpCall_gpr0_auto c.callShim (xs := []) rfl rfl
    · dsimp only [rustNoAllocShimSpec]; exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.refl _)
    · dsimp only [rustNoAllocShimSpec]; rw [AtomSep.emp_sepConj]
      prog_steps_block
      have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply wpCall_gpr1_auto (c.callAlloc pa sa) (xs := [_, _]) rfl rfl
      · dsimp only [rdlAllocSpec]; unfold_gpr
        exact sep_pull_pure_frame ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
          by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
          by rw [hcap_toNat, hpaEq]; exact hbud.paCap,
          by rw [hcap_toNat, hsaEq]; exact hbud.saCap⟩ (by sep_cancel; exact Entails.refl _)
      · intro serPtr
        dsimp only [rdlAllocSpec]; unfold_gpr; simp only [hcap_toNat]
        refine elim_pure_l fun ⟨hserNe, _, _, hserBd⟩ => ?_
        prog_steps_block
        prog_branch_false by simp [hserNe]
        -- B15: init VecU8CapOwn at ab 0 + 240, write versionByte, call encoded_len again
        rw [show c.ab 0 + 128#64 + 112#64 = c.ab 0 + 240#64 by bv_omega]
        prog_alloca_split (c.ab 0 + 240#64) into [8, 8, 8, 56]
        have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by omega)
        rw [show 1 + (cap - 1) = cap by omega] at hser_sp1
        rw [hser_sp1]
        sm_enter_cut protoSignalMsgNew_l1
        prog_steps_block
        apply wpCall_gpr1_auto (c.callEncLen (c.ab 0 + 128#64) .full hdr) (xs := [_]) rfl rfl
        · dsimp only [wireSignalMessageEncodedLenSpec]; unfold_gpr
          exact sep_pull_pure_frame ⟨rfl, by omega⟩ (by sep_cancel; exact Entails.refl _)
        · intro wlen2
          dsimp only [wireSignalMessageEncodedLenSpec]; unfold_gpr
          refine elim_pure_l fun hwlen2 => ?_
          subst wlen2
          prog_steps_block
          refine entails_ite_false
            (smNew_ult_max_false _ (by have := hcap63.1; dsimp only [cap, wireLen] at this; omega)) ?_
          refine Entails.trans (by
            have hv : ptsTo serPtr .full (Val.encodeLE .w8 (.int .w8
                (BitVec.truncate 8 (4#32 ||| BitVec.zeroExtend 32 c.ver <<< 4)))) =
                ptsToU8 serPtr .full (versionByte c.ver) := by
              change ptsTo serPtr .full [BitVec.truncate 8 (4#32 ||| BitVec.zeroExtend 32 c.ver <<< 4)] = _
              rw [smMut_ver_byte]; rfl
            sep_rw [Entails.of_eq hv]; exact Entails.refl _) ?_
          have hInitVec := smNew_init_vec0 (c.ab 0 + 240#64) serPtr cap c.ver (by bv_omega)
            (by omega) hcap63.1 hserNe hserBd
          have haddr_out : OptWireVecSlotAt (c.ab 0 + 128#64 + 0x48#64) .full hdr.addresses ⊢
              (∃ₛ aBuf aLen : BitVec 64,
                ⌜∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord⌝ ∗
                ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗
                ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen) := by
            dsimp only [hdr]; rw [show c.ab 0 + 128#64 + 0x48#64 = c.ab 0 + 200#64 by bv_omega]
            cases ha : c.serializedAddrs with
            | none =>
              dsimp only [Option.map, OptWireVecSlotAt]
              refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
              refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE t 0))
              refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE t 8))
              refine pure_sepConj_intro_left (fun _ hs => by cases hs) ?_
              rw [(ha0 ha).2, show (c.ab 0 + 200#64) + 8#64 = c.ab 0 + 208#64 by bv_omega,
                smNew_ptsTo_split16_2U64 (c.ab 0 + 208#64) t ht,
                show (c.ab 0 + 208#64) + 8#64 = c.ab 0 + 216#64 by bv_omega]; sep_perm
            | some ab_ =>
              dsimp only [Option.map, OptWireVecSlotAt]
              obtain ⟨_, hac, _, _, _, hal⟩ := haSome ab_ ha
              refine pure_sepConj_elim_left fun _ => ?_
              refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
              refine Entails.trans ?_ (sepExists_intro _ addrLenWord)
              refine pure_sepConj_intro_left (fun _ _ => ⟨rfl, rfl⟩) ?_
              rw [hac, hal, show (c.ab 0 + 200#64) + 8#64 = c.ab 0 + 208#64 by bv_omega,
                show (c.ab 0 + 200#64) + 16#64 = c.ab 0 + 216#64 by bv_omega]; sep_perm
          have hHdrPlain : ProtoWireSignalMessageAt (c.ab 0 + 128#64) .full hdr ⊢
              (OptWireVecSlotAt (c.ab 0 + 128#64) .full hdr.ratchetKey ∗
                OptWireVecSlotAt (c.ab 0 + 128#64 + 0x18#64) .full hdr.ciphertext ∗
                OptWireVecSlotAt (c.ab 0 + 128#64 + 0x30#64) .full hdr.pqRatchet ∗
                OptWireVecSlotAt (c.ab 0 + 128#64 + 0x48#64) .full hdr.addresses ∗
                OptU32WordAt (c.ab 0 + 128#64 + 0x60#64) .full hdr.counter ∗
                OptU32WordAt (c.ab 0 + 128#64 + 0x68#64) .full hdr.previousCounter) :=
            AtomSep.sepConj_elim_right _ _
          sep_apply hHdrPlain
          sep_apply hInitVec
          sep_apply haddr_out
          refine elim_exists_pull
            (fun aBuf : BitVec 64 => ∃ₛ aLen : BitVec 64,
              ⌜∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord⌝ ∗
              ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗
              ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen)
            (by sep_cancel; exact Entails.refl _)
            fun aBuf => elim_exists_l fun aLen => elim_pure_l fun haBufEq => ?_
          -- Dead alloca slots retired at B15 + unified 320-byte reclaim lemma
          let dead27 : SepProp :=
            ptsToUninit (c.ab 0) 8 ∗
            ptsToUninit (c.ab 0 + 80#64) 4 ∗
            ptsToU128 (c.ab 0 + 104#64) .full (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) ∗
            ptsToU64 (c.ab 0 + 120#64) .full addrLenWord ∗
            OptWireVecSlotAt (c.ab 0 + 128#64) .full hdr.ratchetKey ∗
            OptWireVecSlotAt (c.ab 0 + 128#64 + 0x18#64) .full hdr.ciphertext ∗
            OptWireVecSlotAt (c.ab 0 + 128#64 + 0x30#64) .full hdr.pqRatchet ∗
            OptU32WordAt (c.ab 0 + 128#64 + 0x60#64) .full hdr.counter ∗
            OptU32WordAt (c.ab 0 + 128#64 + 0x68#64) .full hdr.previousCounter
          have hReclaim27 : ∀ v8 v72 : BitVec 64,
              (dead27 ∗
                ptsToU64 (c.ab 0 + 8#64) .full v8 ∗ ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗
                ptsToU64 (c.ab 0 + 24#64) .full pqTmpPtr ∗ ptsToU32 (c.ab 0 + 32#64) .full c.counter ∗
                ptsToU32 (c.ab 0 + 36#64) .full c.prevCounter ∗ ptsToU64 (c.ab 0 + 40#64) .full c.srkPtr ∗
                ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗ ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗
                ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗ ptsToU64 (c.ab 0 + 72#64) .full v72 ∗
                ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
                ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗ ptsToU64 (c.ab 0 + 96#64) .full pqCapWord ∗
                ptsToU64 (c.ab 0 + 200#64) .full addrCapWord ∗
                ptsToU64 (c.ab 0 + 208#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 216#64) .full aLen ∗
                ptsToUninit (c.ab 0 + 240#64) 24 ∗ ptsToUninit (c.ab 0 + 264#64) 56) ⊢
              |==> ptsToUninit (c.ab 0) 320 := by
            intro v8 v72
            dsimp only [dead27]
            have h1 := smNew_optSlot_uninit (c.ab 0 + 128#64) hdr.ratchetKey
            have h2 := smNew_optSlot_uninit (c.ab 0 + 128#64 + 0x18#64) hdr.ciphertext
            have h3 := smNew_optSlot_uninit (c.ab 0 + 128#64 + 0x30#64) hdr.pqRatchet
            have h4 := smNew_optU32_uninit (c.ab 0 + 128#64 + 0x60#64) c.counter
            have h5 := smNew_optU32_uninit (c.ab 0 + 128#64 + 0x68#64) c.prevCounter
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3
                (sepConj_mono h4 (sepConj_mono h5 (AtomSep.bupd_intro _)))))) ?_)
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
            refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
            refine Entails.trans (AtomSep.bupd_sepConj _ _)
              (Entails.trans (AtomSep.bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _)))
            rw [show c.ab 0 + 128#64 + 0x18#64 = c.ab 0 + 152#64 by bv_omega,
              show c.ab 0 + 128#64 + 0x30#64 = c.ab 0 + 176#64 by bv_omega,
              show c.ab 0 + 128#64 + 0x60#64 = c.ab 0 + 224#64 by bv_omega,
              show c.ab 0 + 128#64 + 0x68#64 = c.ab 0 + 232#64 by bv_omega]
            prog_alloca_reclaim
          -- B16..B26: encode fields 1..4 into VecU8CapOwn
          set bs0 : List (BitVec 8) := [versionByte c.ver]
          set bs1 : List (BitVec 8) := bs0 ++ encodeBytesField 1 (some c.srk.serialize)
          set bs2 : List (BitVec 8) := bs1 ++ encodeUint32Field 2 (some c.counter)
          set bs3 : List (BitVec 8) := bs2 ++ encodeUint32Field 3 (some c.prevCounter)
          set bs4 : List (BitVec 8) := bs3 ++ encodeBytesField 4 (some c.ct)
          set bs5 : List (BitVec 8) := bs4 ++ encodeBytesField 5 (if c.pqMsg.isEmpty then none else some c.pqMsg)
          set bs6 : List (BitVec 8) := bs5 ++ encodeBytesField 6 c.serializedAddrs
          have hbs6_eq : bs6 = serializeContent protoSignalCodec c.ver c.srk c.counter
              c.prevCounter c.ct c.pqMsg c.serializedAddrs := by
            dsimp only [bs6, bs5, bs4, bs3, bs2, bs1, bs0]
            unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hbs6_len : bs6.length = 1 + wireLen := by rw [hbs6_eq]; exact hcontent_len
          have hbs0_le : bs0.length + 1 ≤ cap := by simp [bs0, cap]
          -- Field 1: ratchetKey (33B)
          sm_step
          prog_branch_false by
            exact smNew_ofNat_beq_false cap 1 hcap63.1 (by dsimp only [cap]; omega)
          sm_step
          sep_apply (vecU8CapOwn_open_push1_plain (c.ab 0 + 240#64) serPtr cap bs0 hbs0_le)
          rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
            show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega,
            show bs0.length = 1 from rfl]
          sm_enter_cut protoSignalMsgNew_l1
          prog_steps_block
          rw [c.fp_sub50, c.fp_c0]
          have hClose1 := vecU8CapOwn_close_push1 (c.ab 0 + 240#64) serPtr cap bs0 0x0a#8
            (by bv_omega) hbs0_le hcap63.1 hserNe hserBd
          rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
            show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega,
            show bs0.length = 1 from rfl] at hClose1
          have hsrk_len : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
          have hf1_eq : encodeBytesField 1 (some c.srk.serialize) = [0x0a#8] ++ encodeVarint 33#64 ++ c.srk.serialize := by
            rw [encodeBytesField_eq_spqr rfl, hsrk_len]; rfl
          have hf1_len : (bs0 ++ [0x0a#8]).length + (encodeVarint 33#64).length + 33 ≤ cap := by
            have : bs1.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; omega
            dsimp only [bs1] at this; rw [hf1_eq] at this; simp only [List.length_append, hsrk_len] at this ⊢; omega
          sep_apply hClose1
          apply wpCall_gpr1_auto (c.callEncVar 33#64 (c.ab 0 + 240#64) serPtr cap (bs0 ++ [0x0a#8]))
            (xs := [_, _]) rfl rfl
          · dsimp only [prostEncodeVarintCapSpec]; unfold_gpr
            exact sep_pull_pure_frame ⟨rfl, rfl, by omega⟩ (by sep_cancel; exact Entails.refl _)
          · intro _ev1
            dsimp only [prostEncodeVarintCapSpec]
            set bs0a := (bs0 ++ [0x0a#8]) ++ encodeVarint 33#64
            have hbs0a_le : bs0a.length + 33 ≤ cap := by dsimp only [bs0a]; simp only [List.length_append] at hf1_len ⊢; omega
            sep_apply (vecU8CapOwn_open_copy_plain (c.ab 0 + 240#64) serPtr cap 33 bs0a hbs0a_le)
            rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
              show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
            prog_steps_block
            prog_branch_false by
              exact smNew_sub_ult_false cap bs0a.length 33 hcap63.1 hbs0a_le
            -- B19
            sm_step
            -- B20
            sm_enter_cut protoSignalMsgNew_l1
            prog_steps_block
            try rw [c.fp_b8]
            try prog_steps_block
            apply wpCall_gpr1_auto (c.callMemcpy .full c.srk.serialize) (xs := [_, _, _]) rfl rfl
            · dsimp only [memcpyUninitSpec]; unfold_gpr
              exact sep_pull_pure_frame ⟨by rw [hsrk_len]; rfl,
                smNew_bv64_add_bound serPtr bs0a.length 33 cap hserBd hbs0a_le, hrkBd⟩
                (by sep_cancel; exact Entails.refl _)
            · intro _mc1
              dsimp only [memcpyUninitSpec]; unfold_gpr
              refine drop_memcpy_eq ?_
              prog_steps 3
              have hbs0a_len3 : bs0a.length = 3 := by dsimp only [bs0a, bs0]; rfl
              have hbs1_eq : bs0a ++ c.srk.serialize = bs1 := by dsimp only [bs0a, bs1]; rw [hf1_eq]; simp [List.append_assoc]
              have hbs1_len : bs0a.length + c.srk.serialize.length = bs1.length := by rw [← List.length_append, hbs1_eq]
              have hbs1_len36 : bs1.length = 36 := by omega
              rw [show ptsTo (c.ab 0 + 256#64) .full (leBytes64 36#64) =
                  ptsToU64 (c.ab 0 + 256#64) .full (BitVec.ofNat 64 (bs0a.length + c.srk.serialize.length)) by
                  rw [hbs0a_len3, hsrk_len]; rfl,
                show ptsToUninit (serPtr + BitVec.ofNat 64 (bs0a.length + 33)) (cap - (bs0a.length + 33)) =
                  ptsToUninit (serPtr + BitVec.ofNat 64 (bs0a.length + c.srk.serialize.length))
                    (cap - (bs0a.length + c.srk.serialize.length)) by rw [hsrk_len]]
              have hClose1c := vecU8CapOwn_close_copy (c.ab 0 + 240#64) serPtr cap bs0a c.srk.serialize
                (by bv_omega) (by rw [hsrk_len]; exact hbs0a_le) (by omega) hcap63.1 hserNe hserBd
              rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose1c
              sep_apply hClose1c
              rw [hbs1_eq]
              -- Field 2: counter (B21..B22)
              prog_steps 1; sm_step
              have hbs1_lt : bs1.length < cap := by
                have : bs1.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; omega
                omega
              prog_branch_false by
                exact smNew_ofNat_beq_false cap 36 hcap63.1 (by omega)
              sep_apply (vecU8CapOwn_open_push1_plain (c.ab 0 + 240#64) serPtr cap bs1 (by omega))
              rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega,
                show bs1.length = 36 from hbs1_len36]
              sm_enter_cut protoSignalMsgNew_l1
              prog_steps_block
              rw [c.fp_sub50, c.fp_c0]
              have hClose2 := vecU8CapOwn_close_push1 (c.ab 0 + 240#64) serPtr cap bs1 0x10#8
                (by bv_omega) (by omega) hcap63.1 hserNe hserBd
              rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega,
                show bs1.length = 36 from hbs1_len36] at hClose2
              have hf2_eq : encodeUint32Field 2 (some c.counter) = [0x10#8] ++ encodeVarint (c.counter.zeroExtend 64) := by
                rw [encodeUint32Field_eq_spqr rfl]; rfl
              have hbs2_le : (bs1 ++ [0x10#8]).length + (encodeVarint (c.counter.zeroExtend 64)).length ≤ cap := by
                have : bs2.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3]; simp only [List.length_append]; omega
                dsimp only [bs2] at this; rw [hf2_eq] at this; simp only [List.length_append] at this ⊢; omega
              sep_apply hClose2
              apply wpCall_gpr1_auto (c.callEncVar (c.counter.zeroExtend 64) (c.ab 0 + 240#64) serPtr cap (bs1 ++ [0x10#8]))
                (xs := [_, _]) rfl rfl
              · dsimp only [prostEncodeVarintCapSpec]; unfold_gpr
                exact sep_pull_pure_frame ⟨rfl, rfl, hbs2_le⟩ (by sep_cancel; exact Entails.refl _)
              · intro _ev2
                dsimp only [prostEncodeVarintCapSpec]
                have hbs2_eq : (bs1 ++ [0x10#8]) ++ encodeVarint (c.counter.zeroExtend 64) = bs2 := by
                  dsimp only [bs2]; rw [hf2_eq]; simp [List.append_assoc]
                rw [hbs2_eq]
                have hbs2_lt : bs2.length < cap := by
                  have : bs2.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3]; simp only [List.length_append]; omega
                  omega
                sep_apply (vecU8CapOwn_open_push1_plain (c.ab 0 + 240#64) serPtr cap bs2 (by omega))
                rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                  show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
                prog_steps_block
                prog_branch_false by
                  exact smNew_ofNat_beq_false cap bs2.length hcap63.1 hbs2_lt
                -- Field 3: prevCounter (B23)
                sm_enter_cut protoSignalMsgNew_l1
                prog_steps_block
                rw [c.fp_sub50, c.fp_c0]
                rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by simp [BitVec.ofNat_add]]
                have hClose3 := vecU8CapOwn_close_push1 (c.ab 0 + 240#64) serPtr cap bs2 0x18#8
                  (by bv_omega) (by omega) hcap63.1 hserNe hserBd
                rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                  show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose3
                have hf3_eq : encodeUint32Field 3 (some c.prevCounter) = [0x18#8] ++ encodeVarint (c.prevCounter.zeroExtend 64) := by
                  rw [encodeUint32Field_eq_spqr rfl]; rfl
                have hbs3_le : (bs2 ++ [0x18#8]).length + (encodeVarint (c.prevCounter.zeroExtend 64)).length ≤ cap := by
                  have : bs3.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4]; simp only [List.length_append]; omega
                  dsimp only [bs3] at this; rw [hf3_eq] at this; simp only [List.length_append] at this ⊢; omega
                sep_apply hClose3
                apply wpCall_gpr1_auto (c.callEncVar (c.prevCounter.zeroExtend 64) (c.ab 0 + 240#64) serPtr cap (bs2 ++ [0x18#8]))
                  (xs := [_, _]) rfl rfl
                · dsimp only [prostEncodeVarintCapSpec]; unfold_gpr
                  exact sep_pull_pure_frame ⟨by bv_omega, rfl, hbs3_le⟩ (by sep_cancel; exact Entails.refl _)
                · intro _ev3
                  dsimp only [prostEncodeVarintCapSpec]
                  have hbs3_eq : (bs2 ++ [0x18#8]) ++ encodeVarint (c.prevCounter.zeroExtend 64) = bs3 := by
                    dsimp only [bs3]; rw [hf3_eq]; simp [List.append_assoc]
                  rw [hbs3_eq]
                  have hbs3_lt : bs3.length < cap := by
                    have : bs3.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4]; simp only [List.length_append]; omega
                    omega
                  sep_apply (vecU8CapOwn_open_push1_plain (c.ab 0 + 240#64) serPtr cap bs3 (by omega))
                  rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                    show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
                  prog_steps_block
                  prog_branch_false by
                    exact smNew_ofNat_beq_false cap bs3.length hcap63.1 hbs3_lt
                  -- Field 4: ciphertext (B24..B26)
                  sm_enter_cut protoSignalMsgNew_l1
                  prog_steps_block
                  rw [c.fp_sub50, c.fp_c0]
                  rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by simp [BitVec.ofNat_add]]
                  have hClose4 := vecU8CapOwn_close_push1 (c.ab 0 + 240#64) serPtr cap bs3 0x22#8
                    (by bv_omega) (by omega) hcap63.1 hserNe hserBd
                  rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                    show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose4
                  have hf4_eq : encodeBytesField 4 (some c.ct) = [0x22#8] ++ encodeVarint (BitVec.ofNat 64 c.ct.length) ++ c.ct := by
                    rw [encodeBytesField_eq_spqr rfl]; rfl
                  have hf4_len : (bs3 ++ [0x22#8]).length + (encodeVarint (BitVec.ofNat 64 c.ct.length)).length + c.ct.length ≤ cap := by
                    have : bs4.length ≤ bs6.length := by dsimp only [bs6, bs5]; simp only [List.length_append]; omega
                    dsimp only [bs4] at this; rw [hf4_eq] at this; simp only [List.length_append] at this ⊢; omega
                  sep_apply hClose4
                  apply wpCall_gpr1_auto (c.callEncVar (BitVec.ofNat 64 c.ct.length) (c.ab 0 + 240#64) serPtr cap (bs3 ++ [0x22#8]))
                    (xs := [_, _]) rfl rfl
                  · dsimp only [prostEncodeVarintCapSpec]; unfold_gpr
                    exact sep_pull_pure_frame ⟨rfl, rfl, by omega⟩ (by sep_cancel; exact Entails.refl _)
                  · intro _ev4
                    dsimp only [prostEncodeVarintCapSpec]
                    set bs3a := (bs3 ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 c.ct.length)
                    have hbs3a_le : bs3a.length + c.ct.length ≤ cap := by
                      dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; omega
                    sep_apply (vecU8CapOwn_open_copy_plain (c.ab 0 + 240#64) serPtr cap c.ct.length bs3a hbs3a_le)
                    rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                      show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
                    prog_steps_block
                    prog_branch_false by
                      exact smNew_sub_ult_false cap bs3a.length c.ct.length hcap63.1 hbs3a_le
                    have hb27 := smMut_b27_rest c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
                      addrCapWord addrLenWord pqCapWord pa sa cap bs4 bs5 bs6 dead27 hReclaim27
                      rfl rfl hbs6_eq (by omega) hcap63.1 (by omega) hrkNe hrkBd hct0 hctNz hpq0 hpqNz
                      hserNe hserBd (fun hn => (ha0 hn).2) (fun ab2 hs2 => (haSome ab2 hs2).2) haBufEq
                      (by rw [hpaEq]; exact hbud.paMac) (by rw [hsaEq]; exact hbud.saMac)
                      (by rw [hpaEq]; exact hbud.paFin) (by rw [hsaEq]; exact hbud.saFin)
                    -- B25
                    sm_step
                    by_cases hc0 : c.ct.length = 0
                    · have hct_nil : c.ct = [] := List.eq_nil_of_length_eq_zero hc0
                      prog_branch_true by simp [hc0]
                      have hbs4_app0 : bs3a = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq, hct_nil]; simp [List.append_assoc]
                      have hVec4 : (ptsToU64 (c.ab 0 + 240#64) .full (BitVec.ofNat 64 cap) ∗
                          ptsToU64 (c.ab 0 + 248#64) .full serPtr ∗
                          ptsToU64 (c.ab 0 + 256#64) .full (BitVec.ofNat 64 bs4.length) ∗
                          ptsTo serPtr .full bs4 ∗
                          ptsToUninit (serPtr + BitVec.ofNat 64 bs4.length) (cap - bs4.length)) ⊢
                          VecU8CapOwn (c.ab 0 + 240#64) serPtr cap bs4 := by
                        unfold VecU8CapOwn
                        rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                          show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega]
                        exact pure_sepConj_intro_left ⟨by bv_omega, by rw [← hbs4_app0]; omega,
                          by omega, hcap63.1, hserNe, hserBd⟩ Entails.rfl
                      rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) c.ct.length = emp by
                            rw [hc0, AtomSep.ptsToUninit_zero],
                          show ptsToUninit (serPtr + BitVec.ofNat 64 (bs3a.length + c.ct.length))
                            (cap - (bs3a.length + c.ct.length)) =
                            ptsToUninit (serPtr + BitVec.ofNat 64 bs4.length) (cap - bs4.length) by
                            rw [hc0, Nat.add_zero, hbs4_app0],
                          hbs4_app0]
                      refine Entails.trans ?_ hb27
                      dsimp only [dead27]; unfold_ctx
                      sep_apply hVec4; sep_cancel
                    · prog_branch_false by
                        rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0]
                      -- B26
                      sm_enter_cut protoSignalMsgNew_l1
                      prog_steps_block
                      try rw [c.fp_b8]
                      try prog_steps_block
                      rw [show c.ctOwn ctTmpPtr = (ptsTo ctTmpPtr .full c.ct ∗ c.m.Block ctTmpPtr c.ct.length) by
                        simp [SmNewMutCtx.ctOwn, hc0]]
                      have hct_toNat : (BitVec.ofNat 64 c.ct.length).toNat = c.ct.length := by
                        have := c.hct63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) c.ct.length =
                        ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) (BitVec.ofNat 64 c.ct.length).toNat by
                        rw [hct_toNat]]
                      apply wpCall_gpr1_auto (c.callMemcpy .full c.ct) (xs := [_, _, _]) rfl rfl
                      · dsimp only [memcpyUninitSpec]; unfold_gpr
                        exact sep_pull_pure_frame ⟨by rw [hct_toNat],
                          by rw [hct_toNat]; exact smNew_bv64_add_bound serPtr bs3a.length c.ct.length cap hserBd hbs3a_le,
                          by rw [hct_toNat]; exact (hctNz hc0).2⟩ (by sep_cancel; exact Entails.refl _)
                      · intro _mc4
                        dsimp only [memcpyUninitSpec]; unfold_gpr
                        refine drop_memcpy_eq ?_
                        prog_steps 3
                        rw [show BitVec.ofNat 64 bs3a.length + BitVec.ofNat 64 c.ct.length =
                          BitVec.ofNat 64 (bs3a.length + c.ct.length) by simp [BitVec.ofNat_add]]
                        have hClose4c := vecU8CapOwn_close_copy (c.ab 0 + 240#64) serPtr cap bs3a c.ct
                          (by bv_omega) hbs3a_le (by omega) hcap63.1 hserNe hserBd
                        rw [show c.ab 0 + 240#64 + 8#64 = c.ab 0 + 248#64 by bv_omega,
                          show c.ab 0 + 240#64 + 16#64 = c.ab 0 + 256#64 by bv_omega] at hClose4c
                        have hbs4_app : bs3a ++ c.ct = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq]; simp [List.append_assoc]
                        rw [show bs3a.length + c.ct.length = bs4.length by rw [← List.length_append, hbs4_app]] at hClose4c ⊢
                        refine Entails.trans ?_ hb27
                        dsimp only [dead27]; unfold_ctx
                        sep_apply hClose4c
                        rw [hbs4_app]
                        rw [show c.ctOwn ctTmpPtr = (ptsTo ctTmpPtr .full c.ct ∗ c.m.Block ctTmpPtr c.ct.length) by
                          simp [SmNewMutCtx.ctOwn, hc0]]
                        sep_cancel

-- Stage 1: B2/B7 -> B4/B5/B8 -> B9 (clone temp ct & pqMsg)
private theorem smMut_tmp_clones {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _)
    (rkPtr addrBufPtr addrCapWord addrLenWord : BitVec 64) (addrSome : Bool)
    (ha0 : c.serializedAddrs = none → addrSome = false ∧ addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrSome = true ∧ addrCapWord = 36#64 ∧
      addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64) :
    let preP : SepProp :=
      c.preStack0 ∗ c.preAddrSlots addrCapWord addrBufPtr addrLenWord ∗
      ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.addrBuf addrBufPtr ∗ c.roFrame ∗
      c.m.Heap (smNewPaB c.physAvail (addrPhysOf addrSome))
        (smNewSaB c.slotsAvail (addrSlotsOf addrSome))
    let args10 : List Val :=
      [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 c.srkPtr,
       .int .w64 (c.prevCounter.zeroExtend 64), .int .w64 (c.counter.zeroExtend 64),
       .int .w64 c.sretPtr, .int .w64 c.ctPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
       .int .w64 c.fp, .int .w64 33#64, .int .w64 rkPtr]
    (c.ct.length ≠ 0 → preP ⊢ c.wpBlk 2 args10) ∧
    (c.ct.length = 0 → preP ⊢ c.wpBlk 7 args10) := by
  intro preP args10
  have hctNw := c.hctNw; have hpqNw := c.hpqNw
  have hb_b := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    (addrPhysOf addrSome) (addrSlotsOf addrSome) (addrPhysOf_le addrSome)
    (addrSlotsOf_le addrSome) (by omega) c.hphys c.hslots
  have hb_pq_tmp : ∀ (ctTmpPtr : BitVec 64),
      (c.ct.length = 0 → ctTmpPtr = 1#64) →
      (c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64) →
      let pqPre : SepProp :=
        ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8 ∗
        ptsToU64 (c.ab 0 + 16#64) .full c.ctPtr ∗ ptsToUninit (c.ab 0 + 24#64) 8 ∗
        ptsToUninit (c.ab 0 + 32#64) 4 ∗ ptsToUninit (c.ab 0 + 36#64) 4 ∗
        ptsToUninit (c.ab 0 + 40#64) 8 ∗ ptsToU64 (c.ab 0 + 48#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.remoteIkPtr ∗ ptsToU64 (c.ab 0 + 64#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 72#64) .full 32#64 ∗ ptsToUninit (c.ab 0 + 80#64) 4 ∗
        ptsToU32 (c.ab 0 + 84#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 88#64) .full c.pqMsgPtr ∗ ptsToUninit (c.ab 0 + 96#64) 8 ∗
        c.preAddrSlots addrCapWord addrBufPtr addrLenWord ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗
        c.m.Heap (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome))
          (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome))
      (c.pqMsg.length ≠ 0 → pqPre ⊢ c.wpBlk 4
        [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 c.srkPtr,
         .int .w64 (c.prevCounter.zeroExtend 64), .int .w64 (c.counter.zeroExtend 64),
         .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
         .int .w64 c.fp, .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr]) ∧
      (c.pqMsg.length = 0 → pqPre ⊢ c.wpBlk 8
        [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 c.srkPtr,
         .int .w64 (c.prevCounter.zeroExtend 64), .int .w64 (c.counter.zeroExtend 64),
         .int .w64 c.sretPtr, .int .w64 c.ctPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
         .int .w64 c.fp, .int .w64 33#64, .int .w64 rkPtr, .int .w64 ctTmpPtr]) := by
    intro ctTmpPtr hct0 hctNz pqPre
    constructor
    · intro hpq_ne
      dsimp only [pqPre]; unfold_ctx
      sm_step
      apply wpCall_gpr0_auto c.callShim (xs := []) rfl rfl
      · dsimp only [rustNoAllocShimSpec]; exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.refl _)
      · dsimp only [rustNoAllocShimSpec]; rw [AtomSep.emp_sepConj]
        prog_steps_block
        have hpq_toNat : (BitVec.ofNat 64 c.pqMsg.length).toNat = c.pqMsg.length := by
          have := c.hpq63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        apply wpCall_gpr1_auto (c.callAlloc
          (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome))
          (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome))) (xs := [_, _]) rfl rfl
        · dsimp only [rdlAllocSpec]; unfold_gpr
          exact sep_pull_pure_frame ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact c.hpqMax,
            by decide, by rw [hpq_toNat]; change 1 ≤ c.pqMsg.length; omega,
            by rw [hpq_toNat]; exact hb_b.paPq, by rw [hpq_toNat]; exact hb_b.saPq⟩
            (by sep_cancel; exact Entails.refl _)
        · intro pqTmp
          dsimp only [rdlAllocSpec]; unfold_gpr; simp only [hpq_toNat]
          refine elim_pure_l fun ⟨hpqTmpNe, _, _, hpqTmpBd⟩ => ?_
          prog_steps_block
          prog_branch_false by simp [hpqTmpNe]
          sm_step
          rw [show ptsToUninit pqTmp c.pqMsg.length =
            ptsToUninit pqTmp (BitVec.ofNat 64 c.pqMsg.length).toNat by rw [hpq_toNat]]
          apply wpCall_gpr1_auto (c.callMemcpy c.dqPq c.pqMsg) (xs := [_, _, _]) rfl rfl
          · dsimp only [memcpyUninitSpec]; unfold_gpr
            exact sep_pull_pure_frame ⟨by rw [hpq_toNat], by rw [hpq_toNat]; exact hpqTmpBd,
              by rw [hpq_toNat]; exact hpqNw⟩ (by sep_cancel; exact Entails.refl _)
          · intro _mc
            dsimp only [memcpyUninitSpec]; unfold_gpr
            refine drop_memcpy_eq ?_
            prog_steps_block
            exact Entails.trans (by unfold_ctx; simp only [SmNewMutCtx.pqOwn, hpq_ne, ↓reduceIte]; sep_cancel)
              (smMut_b9_wire c rkPtr ctTmpPtr pqTmp addrBufPtr (BitVec.ofNat 64 c.pqMsg.length)
                addrCapWord addrLenWord addrSome
                (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome) - mallocPhysCost c.pqMsg.length)
                (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome) - mallocSlotsCost c.pqMsg.length)
                ha0 haSome hrkNe hrkBd hct0 hctNz
                (fun h => absurd h hpq_ne) (fun _ => ⟨rfl, hpqTmpNe, hpqTmpBd⟩)
                (by dsimp only [smNewPaD]; simp [hpq_ne]) (by dsimp only [smNewSaD]; simp [hpq_ne]))
    · intro hpq_0
      dsimp only [pqPre]
      sm_step
      exact Entails.trans (by simp only [SmNewMutCtx.pqOwn, hpq_0, ↓reduceIte]; sep_cancel)
        (smMut_b9_wire c rkPtr ctTmpPtr c.ctPtr addrBufPtr vecNoneNicheWord addrCapWord
          addrLenWord addrSome
          (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome))
          (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome))
          ha0 haSome hrkNe hrkBd hct0 hctNz (fun _ => rfl) (fun h => absurd hpq_0 h)
          (by dsimp only [smNewPaD]; simp [hpq_0]) (by dsimp only [smNewSaD]; simp [hpq_0]))
  constructor
  · intro hct_ne
    dsimp only [preP, args10]; unfold_ctx
    sm_step
    apply wpCall_gpr0_auto c.callShim (xs := []) rfl rfl
    · dsimp only [rustNoAllocShimSpec]; exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.refl _)
    · dsimp only [rustNoAllocShimSpec]; rw [AtomSep.emp_sepConj]
      prog_steps_block
      have hct_toNat : (BitVec.ofNat 64 c.ct.length).toNat = c.ct.length := by
        have := c.hct63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply wpCall_gpr1_auto (c.callAlloc
        (smNewPaB c.physAvail (addrPhysOf addrSome))
        (smNewSaB c.slotsAvail (addrSlotsOf addrSome))) (xs := [_, _]) rfl rfl
      · dsimp only [rdlAllocSpec]; unfold_gpr
        exact sep_pull_pure_frame ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact c.hctMax,
          by decide, by rw [hct_toNat]; change 1 ≤ c.ct.length; omega,
          by rw [hct_toNat]; exact hb_b.paCt, by rw [hct_toNat]; exact hb_b.saCt⟩
          (by sep_cancel; exact Entails.refl _)
      · intro ctTmp
        dsimp only [rdlAllocSpec]; unfold_gpr; simp only [hct_toNat]
        refine elim_pure_l fun ⟨hctTmpNe, _, _, hctTmpBd⟩ => ?_
        prog_steps_block
        prog_branch_false by simp [hctTmpNe]
        sm_step
        rw [show ptsToUninit ctTmp c.ct.length =
          ptsToUninit ctTmp (BitVec.ofNat 64 c.ct.length).toNat by rw [hct_toNat]]
        apply wpCall_gpr1_auto (c.callMemcpy c.dqCt c.ct) (xs := [_, _, _]) rfl rfl
        · dsimp only [memcpyUninitSpec]; unfold_gpr
          exact sep_pull_pure_frame ⟨by rw [hct_toNat], by rw [hct_toNat]; exact hctTmpBd,
            by rw [hct_toNat]; exact hctNw⟩ (by sep_cancel; exact Entails.refl _)
        · intro _mc
          dsimp only [memcpyUninitSpec]; unfold_gpr
          refine drop_memcpy_eq ?_
          prog_steps_block
          by_cases hp0 : c.pqMsg.length = 0
          · prog_branch_true by simp [hp0]
            exact Entails.trans
              (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hct_ne, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
              ((hb_pq_tmp ctTmp (fun h => absurd h hct_ne) (fun _ => ⟨hctTmpNe, hctTmpBd⟩)).2 hp0)
          · prog_branch_false by
              rw [smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0]
            exact Entails.trans
              (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hct_ne, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
              ((hb_pq_tmp ctTmp (fun h => absurd h hct_ne) (fun _ => ⟨hctTmpNe, hctTmpBd⟩)).1 hp0)
  · intro hct_0
    dsimp only [preP, args10]; unfold_ctx
    sm_step
    by_cases hp0 : c.pqMsg.length = 0
    · prog_branch_false by simp [hp0]
      exact Entails.trans
        (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hct_0, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
        ((hb_pq_tmp 1#64 (fun _ => rfl) (fun h => absurd hct_0 h)).2 hp0)
    · prog_branch_true by
        have hnz := smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0
        simp [bne, hnz]
      exact Entails.trans
        (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hct_0, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
        ((hb_pq_tmp 1#64 (fun _ => rfl) (fun h => absurd hct_0 h)).1 hp0)

-- Stage 0a: B6 (localAddrOptPtr = 0 -> serializedAddrs = none)
private theorem smMut_b6_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _) (hnone : c.serializedAddrs = none) :
    (c.preStack0 ∗ ptsToUninit (c.ab 0 + 104#64) 24 ∗ ptsToUninit (c.ab 0 + 128#64) 192 ∗
      ptsToUninit c.sretPtr 120 ∗ c.roFrame ∗ c.m.Heap c.physAvail c.slotsAvail) ⊢
    c.wpBlk 6
      [.int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 c.srkPtr,
       .int .w64 (c.prevCounter.zeroExtend 64), .int .w64 (c.counter.zeroExtend 64),
       .int .w64 c.sretPtr, .int .w64 c.ctPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
       .int .w64 c.fp] := by
  have hab0_bd := c.hab0_bd
  have hb_f := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    0 0 (by decide) (by decide) (by omega) c.hphys c.hslots
  unfold_ctx
  prog_alloca_split (c.ab 0 + 104#64) into [8, 8, 8]
  rw [show c.ab 0 + 104#64 + 8#64 = c.ab 0 + 112#64 by bv_omega,
    show c.ab 0 + 104#64 + 16#64 = c.ab 0 + 120#64 by bv_omega]
  sm_step
  refine materialize_before_call (c.ab 0 + 112#64) 8 (by sep_cancel; exact Entails.refl _)
    fun padA hpadA => ?_
  refine materialize_before_call (c.ab 0 + 120#64) 8 (by sep_cancel; exact Entails.refl _)
    fun padB hpadB => ?_
  rw [smNew_ptsToU64_of_len8 (c.ab 0 + 112#64) padA hpadA,
    smNew_ptsToU64_of_len8 (c.ab 0 + 120#64) padB hpadB]
  apply wpCall_gpr2_auto (c.callPkSer c.srkPtr c.dqSrk c.srk c.physAvail c.slotsAvail)
    (xs := [_]) rfl rfl
  · dsimp only [publicKeySerializeSpec]; unfold_gpr
    exact sep_pull_pure_frame ⟨rfl, hb_f.pa33, hb_f.sa33⟩ (by sep_cancel; exact Entails.refl _)
  · intro rkPtr rkLen
    dsimp only [publicKeySerializeSpec]; unfold_gpr
    have hBoxUnf : BoxSliceRegsOwn c.m.Block rkPtr rkLen c.srk.serialize =
        (⌜c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
          rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
          rkLen = BitVec.ofNat 64 c.srk.serialize.length⌝ ∗
        (if c.srk.serialize.length = 0 then emp else
          ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr c.srk.serialize.length)) := rfl
    rw [hBoxUnf]
    refine elim_pure_pull
      (c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
        rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
        rkLen = BitVec.ofNat 64 c.srk.serialize.length)
      (by sep_cancel; exact Entails.refl _) fun ⟨_, hrkNe, hrkBd, hrkLen⟩ => ?_
    have h33 : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
    rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
    simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
    prog_steps_block
    have hcl := smMut_tmp_clones c rkPtr (word64OfBytesLE padA 0) vecNoneNicheWord
      (word64OfBytesLE padB 0) false (fun _ => ⟨rfl, rfl⟩)
      (fun _ hs => by rw [hnone] at hs; cases hs) hrkNe hrkBd
    by_cases hc0 : c.ct.length = 0
    · prog_branch_false by simp [hc0]
      exact Entails.trans
        (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hnone, Option.elim, smNewPaB, smNewSaB,
              addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
        (hcl.2 hc0)
    · prog_branch_true by
        have hnz := smNew_ofNat_ne_zero c.ct.length c.hct63 hc0
        simp [bne, hnz]
      exact Entails.trans
        (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hnone, Option.elim, smNewPaB, smNewSaB,
              addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
        (hcl.1 hc0)

-- Stage 0b: B1 (localAddrOptPtr ≠ 0 -> call serialize_addresses)
private theorem smMut_b1_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : @SmNewMutCtx onExit pl ctx _) (dqL dqR : Dfrac) (lName rName : List (BitVec 8))
    (lDev rDev : BitVec 32)
    (hser : c.serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev)
    (hpackAddr : (ProtocolAddressOwn c.m.Block c.localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn c.m.Block c.remoteAddrPtr dqR rName rDev) ⊢ c.addrOwn) :
    (c.preStack0 ∗ ptsToUninit (c.ab 0 + 104#64) 24 ∗ ptsToUninit (c.ab 0 + 128#64) 192 ∗
      ptsToUninit c.sretPtr 120 ∗ c.stackArgs6 ∗
      ptsTo c.macKeyPtr c.dqMac (keyToBytes32 c.macKey) ∗
      ProtocolAddressOwn c.m.Block c.localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn c.m.Block c.remoteAddrPtr dqR rName rDev ∗
      PublicKeyAt c.srkPtr c.dqSrk c.srk ∗ ptsTo c.ctPtr c.dqCt c.ct ∗
      IdentityKeyAt c.localIkPtr c.dqLik c.localIk ∗
      IdentityKeyAt c.remoteIkPtr c.dqRik c.remoteIk ∗
      ptsTo c.pqMsgPtr c.dqPq c.pqMsg ∗ c.m.Heap c.physAvail c.slotsAvail) ⊢
    c.wpBlk 1
      [.int .w64 c.localAddrOptPtr, .int .w64 c.remoteAddrPtr,
       .int .w64 (BitVec.ofNat 64 c.ct.length), .int .w64 c.srkPtr,
       .int .w64 (c.prevCounter.zeroExtend 64), .int .w64 (c.counter.zeroExtend 64),
       .int .w64 c.sretPtr, .int .w64 c.ctPtr, .int .w64 (BitVec.ofNat 64 c.pqMsg.length),
       .int .w64 c.fp] := by
  have hab0_bd := c.hab0_bd
  have hb_t := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    (mallocPhysCost 36) (mallocSlotsCost 36) smNew_mallocPhys36_le (mallocSlotsCost_le_32 36)
    (by omega) c.hphys c.hslots
  have hb_f := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    0 0 (by decide) (by decide) (by omega) c.hphys c.hslots
  sm_step
  apply wpCall_gpr0_auto (c.callSerAddr (c.ab 0 + 104#64) c.localAddrOptPtr c.remoteAddrPtr
    dqL dqR lName rName lDev rDev c.physAvail c.slotsAvail) (xs := [_, _, _]) rfl rfl
  · dsimp only [serializeAddressesSpec]; unfold_gpr
    exact sep_pull_pure_frame ⟨rfl, rfl, rfl, by bv_omega, hb_t.paAddr, hb_t.saAddr⟩
      (by sep_cancel; exact Entails.refl _)
  · dsimp only [serializeAddressesSpec]
    refine Entails.trans (by sep_apply hpackAddr; exact Entails.refl _) ?_
    rw [← hser]
    cases ha : c.serializedAddrs with
    | none =>
      dsimp only [SerializeAddressesPost]
      refine elim_exists_2 fun tail16 => elim_pure_2 fun ⟨_, htail16⟩ => ?_
      rw [show ptsTo (c.ab 0 + 104#64 + 8#64) .full tail16 =
        (ptsToU64 (c.ab 0 + 112#64) .full (word64OfBytesLE tail16 0) ∗
          ptsToU64 (c.ab 0 + 120#64) .full (word64OfBytesLE tail16 8)) by
        rw [show c.ab 0 + 104#64 + 8#64 = c.ab 0 + 112#64 by bv_omega,
          smNew_ptsTo_split16_2U64 (c.ab 0 + 112#64) tail16 htail16,
          show (c.ab 0 + 112#64) + 8#64 = c.ab 0 + 120#64 by bv_omega]]
      prog_steps_block
      apply wpCall_gpr2_auto (c.callPkSer c.srkPtr c.dqSrk c.srk c.physAvail c.slotsAvail)
        (xs := [_]) rfl rfl
      · dsimp only [publicKeySerializeSpec]; unfold_gpr
        exact sep_pull_pure_frame ⟨rfl, hb_f.pa33, hb_f.sa33⟩ (by sep_cancel; exact Entails.refl _)
      · intro rkPtr rkLen
        dsimp only [publicKeySerializeSpec]; unfold_gpr
        have hBoxUnf : BoxSliceRegsOwn c.m.Block rkPtr rkLen c.srk.serialize =
            (⌜c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
              rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
              rkLen = BitVec.ofNat 64 c.srk.serialize.length⌝ ∗
            (if c.srk.serialize.length = 0 then emp else
              ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr c.srk.serialize.length)) := rfl
        rw [hBoxUnf]
        refine elim_pure_pull
          (c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
            rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
            rkLen = BitVec.ofNat 64 c.srk.serialize.length)
          (by sep_cancel; exact Entails.refl _) fun ⟨_, hrkNe, hrkBd, hrkLen⟩ => ?_
        have h33 : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
        rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
        simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
        prog_steps_block
        have hcl := smMut_tmp_clones c rkPtr (word64OfBytesLE tail16 0) vecNoneNicheWord
          (word64OfBytesLE tail16 8) false (fun _ => ⟨rfl, rfl⟩)
          (fun _ hs => by rw [ha] at hs; cases hs) hrkNe hrkBd
        by_cases hc0 : c.ct.length = 0
        · prog_branch_true by simp [hc0]
          exact Entails.trans
            (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, Option.elim, smNewPaB, smNewSaB,
                  addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
            (hcl.2 hc0)
        · prog_branch_false by
            rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0]
          exact Entails.trans
            (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, Option.elim, smNewPaB, smNewSaB,
                  addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
            (hcl.1 hc0)
    | some ab_ =>
      dsimp only [SerializeAddressesPost]
      refine elim_exists_2 fun addrBufPtr => elim_pure_2 fun ⟨_, hab36, habNe, habBd⟩ => ?_
      prog_steps_block
      apply wpCall_gpr2_auto (c.callPkSer c.srkPtr c.dqSrk c.srk
        (c.physAvail - mallocPhysCost 36) (c.slotsAvail - mallocSlotsCost 36)) (xs := [_]) rfl rfl
      · dsimp only [publicKeySerializeSpec]; unfold_gpr
        exact sep_pull_pure_frame ⟨rfl, hb_t.pa33, hb_t.sa33⟩ (by sep_cancel; exact Entails.refl _)
      · intro rkPtr rkLen
        dsimp only [publicKeySerializeSpec]; unfold_gpr
        have hBoxUnf : BoxSliceRegsOwn c.m.Block rkPtr rkLen c.srk.serialize =
            (⌜c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
              rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
              rkLen = BitVec.ofNat 64 c.srk.serialize.length⌝ ∗
            (if c.srk.serialize.length = 0 then emp else
              ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr c.srk.serialize.length)) := rfl
        rw [hBoxUnf]
        refine elim_pure_pull
          (c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
            rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
            rkLen = BitVec.ofNat 64 c.srk.serialize.length)
          (by sep_cancel; exact Entails.refl _) fun ⟨_, hrkNe, hrkBd, hrkLen⟩ => ?_
        have h33 : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
        rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
        simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [show c.ab 0 + 104#64 + 8#64 = c.ab 0 + 112#64 by bv_omega,
          show c.ab 0 + 104#64 + 16#64 = c.ab 0 + 120#64 by bv_omega]
        prog_steps_block
        have hcl := smMut_tmp_clones c rkPtr addrBufPtr 36#64 36#64 true
          (fun hn => by rw [ha] at hn; cases hn)
          (fun ab2 hs2 => by rw [ha] at hs2; cases hs2; exact ⟨rfl, rfl, habNe, habBd, hab36, rfl⟩)
          hrkNe hrkBd
        by_cases hc0 : c.ct.length = 0
        · prog_branch_true by simp [hc0]
          exact Entails.trans
            (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, Option.elim, smNewPaB, smNewSaB,
                  addrPhysOf, addrSlotsOf, ↓reduceIte]; sep_cancel)
            (hcl.2 hc0)
        · prog_branch_false by
            rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0]
          exact Entails.trans
            (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, Option.elim, smNewPaB, smNewSaB,
                  addrPhysOf, addrSlotsOf, ↓reduceIte]; sep_cancel)
            (hcl.1 hc0)

/-! ## 3. Core `P032` `SignalMessage::new` Proof via ProofLib V5 (`0-sorry`) -/

set_option maxRecDepth 20000 in
theorem signal_message_new_mutant_core_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (hmacLen8 : ∀ sIk rIk mk msg, (macFn sIk rIk mk msg).length = 8)
    (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
      pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : ValidOtrAddrOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr
      serializedAddrs addrOwn)
    (hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt signalMessageNewAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hpkSer : ∀ pkPtr dq pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dq pk pa sa))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hencVar : ∀ val vecPtr bufPtr cap bs,
      AbiCallOk onExit
        (pl.atomAddr
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hmacOk : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk
        msg pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId)
        ctx
        (computeMacSpecOf macFn (fun bs => 1 ≤ bs.length) m sretPtr sIkPtr
          rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa))
    (hserAddr : ∀ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId)
        ctx
        (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev
          rDev pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpecOf (smNewOfMac macFn) m.Heap m.Block macKeyPtr
        localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded signalMessageNewAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hnoVen)
  have hNoTls : ProofLib.Arm64.V4.fnUsesTlsBase protoSignalMsgNew_l1 = false := by decide
  have hNoOpTail : ∀ b ∈ protoSignalMsgNew_l1.blocks, ∀ op ∈ b.ops,
      ∀ cc args, op ≠ .call smNewTailDeallocSym cc args := by
    have hDec : (protoSignalMsgNew_l1.blocks.all fun b =>
        b.ops.all fun op => match op with | .call 99 _ _ => false | _ => true) = true := by
      decide
    intro b hb op hop cc args hEq
    have h := List.all_eq_true.mp (List.all_eq_true.mp hDec b hb) op hop
    rw [hEq] at h; cases h
  have hNoTailL1 : ∀ i, i ≠ 72 → ∀ b, protoSignalMsgNew_l1.blocks[i]? = some b →
      ∀ cc avs, b.term ≠ .tailCall 10 cc avs := by
    have hDec : (protoSignalMsgNew_l1.blocks.zipIdx.all fun (blk, idx) =>
        idx == 72 || match blk.term with | .tailCall 10 _ _ => false | _ => true) = true := by
      decide
    intro i hi b hb cc avs htm
    have hlt : i < protoSignalMsgNew_l1.blocks.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
    rw [List.getElem?_eq_getElem hlt] at hb; cases hb
    have hMem : (protoSignalMsgNew_l1.blocks[i], i) ∈ protoSignalMsgNew_l1.blocks.zipIdx := by
      have hLen : i < protoSignalMsgNew_l1.blocks.zipIdx.length := by simp [hlt]
      have hEq : protoSignalMsgNew_l1.blocks.zipIdx[i]'hLen = (protoSignalMsgNew_l1.blocks[i], i) := by
        rw [List.getElem_zipIdx]; simp only [Nat.zero_add]; rfl
      exact hEq ▸ List.getElem_mem hLen
    have h := List.all_eq_true.mp hDec _ hMem
    simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, htm] at h
    cases h
  have hRetLenL1 : ∀ b ∈ protoSignalMsgNew_l1.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3 := by
    have hDec : (protoSignalMsgNew_l1.blocks.all fun b =>
        match b.term with | .ret rvs => rvs.length != 3 | _ => true) = true := by decide
    intro b hb rvs htm
    have h := List.all_eq_true.mp hDec b hb
    rw [htm] at h; simpa using h
  have hTailLenL1 : ∀ b ∈ protoSignalMsgNew_l1.blocks, ∀ s cc avs,
      b.term = .tailCall s cc avs → s = 10 ∧ cc = 1 ∧ avs.length = 3 := by
    have hDec : (protoSignalMsgNew_l1.blocks.all fun b =>
        match b.term with | .tailCall s cc avs => s == 10 && cc == 1 && avs.length == 3 | _ => true) = true := by
      decide
    intro b hb s cc avs htm
    have h := List.all_eq_true.mp hDec b hb
    rw [htm] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine smNew_v5_lift_ok m signalMessageNewAtom protoSignalMsgNew_ccTable protoSignalMsgNew_cc
    protoSignalMsgNew_hints protoSignalMsgNew_l1 protoSignalMsgNew_l2 10 1 72
    (smMutExt ctx m) (smMutStackOf m) (smNewOfMac macFn)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
    ct pqMsg localIk remoteIk physAvail slotsAvail
    hcode hVen protoSignalMsgNew_atom_ok hNoTls rfl rfl ⟨rfl, rfl⟩
    (fun _ hl => hl) (fun dc h => by cases h; exact ⟨rfl, rfl⟩) rfl
    (by dsimp [protoSignalMsgNew_hints, smNewStackNeed]; omega)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
    hNoOpTail hNoTailL1 ⟨_, rfl, rfl⟩ hRetLenL1 hTailLenL1
    (smNew_stackNeed_bounds m 416 (by decide)).2.2.1
    (by
      intro d hd
      have hfs : protoSignalMsgNew_hints.frameSize = 416 := rfl
      rw [hfs]
      have hFree := (smNew_stackNeed_bounds m 416 (by decide)).2.2.1
      dsimp only [protoSignalMsgNew_hints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [smMutStackOf]; split <;> omega))
    (by
      intro d hd
      dsimp only [protoSignalMsgNew_hints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget, smMutSymAddr, smMutExt, smNewAbiEnvCtx,
          publicKeySerializeSym, rustNoAllocShimSym, rustAllocSym, rustDeallocSym,
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId,
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId,
          rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId,
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId,
          LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId])
    rfl
    (smNewAbiEnvCtx_sound protoSignalMsgNew_ccTable (smMutSymAddr pl) (smMutStackOf m))
    hdealloc ?_
  intro sp0 args ab hAb
  dsimp only [smNewV5Spec]
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (smMut_midAlloca_eq ab))) ?_
  refine elim_exists_l fun w6 => elim_exists_l fun w7 =>
    elim_pure_l fun ⟨hargs, hw6, hw7, hsp48, hmacNw, hctNw, hpqNw, hsretAl, hsret120,
      hlenMax, hphys, hslots⟩ => ?_
  subst hargs
  refine elim_pure_pull ((ab 0).toNat + 320 ≤ 2 ^ 64)
    (by sep_cancel; exact Entails.refl _) fun hab0_bd => ?_
  let c : @SmNewMutCtx onExit pl ctx _ :=
    { macFn, hmacLen8, m, sp0, ab, hAb, macKeyPtr, localAddrOptPtr, remoteAddrPtr, srkPtr, ctPtr,
      localIkPtr, remoteIkPtr, pqMsgPtr, sretPtr, dqMac, dqSrk, dqCt, dqLik, dqRik, dqPq,
      ver, macKey, addrOwn, serializedAddrs, srk, counter, prevCounter, ct, pqMsg,
      localIk, remoteIk, physAvail, slotsAvail, hsp48, hmacNw, hctNw, hpqNw, hsret120,
      hlenMax, hphys, hslots, hab0_bd, halloc, hdealloc, hshim, hpkSer, hmemcpy, hencVar,
      hmacOk, hserAddr, hencLen }
  have hsp0 : c.fp + 0x60#64 = sp0 := by
    have h := hAb.ab0_add_frameSize_eq_sp0 (by decide)
    dsimp only [c, SmNewMutCtx.fp, protoSignalMsgNew_hints] at h ⊢
    bv_omega
  have hsp8 : c.fp + 0x68#64 = sp0 + 8#64 := by bv_omega
  have hsp16 : c.fp + 0x70#64 = sp0 + 16#64 := by bv_omega
  have hsp24 : c.fp + 0x78#64 = sp0 + 24#64 := by bv_omega
  have hsp32 : c.fp + 0x80#64 = sp0 + 32#64 := by bv_omega
  have hsp40 : c.fp + 0x88#64 = sp0 + 40#64 := by bv_omega
  -- Entry is block 0 (fold c.wpBlk 0 BEFORE splitting ab 0 so RHS midAllocaRes is untouched)
  unfold ProofLib.V4.wpFnTerm
  rw [show (cutTailRetFn 10 1 protoSignalMsgNew_l2).entry = 0 from rfl]
  change _ ⊢ c.wpBlk 0 _
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 4, 4, 8, 8, 24, 192]
  rw [← hsp40, ← hsp32, ← hsp24, ← hsp16, ← hsp8, ← hsp0]
  sm_enter_cut protoSignalMsgNew_l1
  prog_steps_block
  rw [hsp0, hsp8, hsp16, hsp24, hsp32, hsp40, hw6, hw7, smNew_ver_trunc32_zext64]
  rcases haddr with ⟨h0, hnone, _⟩ | ⟨hne, dqL, dqR, lName, rName, lDev, rDev, hser, haeq⟩ | haeq
  · prog_branch_true by simp [h0]
    exact Entails.trans (by dsimp only [c]; unfold_ctx; sep_cancel) (smMut_b6_run c hnone)
  · prog_branch_false by simp [hne]
    rw [haeq]
    exact Entails.trans (by dsimp only [c]; unfold_ctx; sep_cancel)
      (smMut_b1_run c dqL dqR lName rName lDev rDev hser (Entails.of_eq haeq.symm))
  · by_cases h0 : localAddrOptPtr = 0#64
    · prog_branch_true by simp [h0]
      have hnone_of : OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr
          serializedAddrs ⊢
          (⌜serializedAddrs = none⌝ ∗
            OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs) := by
        unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]
        refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
        exact pure_sepConj_elim_left fun hn => pure_sepConj_intro_left hn (AtomSep.pure_intro hn)
      rw [haeq]
      refine elim_pure_pull (serializedAddrs = none)
        (by sep_apply hnone_of; sep_cancel; exact Entails.refl _) fun hnone => ?_
      rw [← haeq]
      exact Entails.trans (by dsimp only [c]; unfold_ctx; sep_cancel) (smMut_b6_run c hnone)
    · prog_branch_false by simp [h0]
      rw [haeq, show OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr
          serializedAddrs =
        (∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
          ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev⌝ ∗
          ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) by
        unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]]
      refine elim_exists_pull
        (fun dqL : Dfrac => ∃ₛ dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
          ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev⌝ ∗
          ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)
        (by sep_cancel; exact Entails.refl _) fun dqL =>
        elim_exists_l fun dqR => elim_exists_l fun lName => elim_exists_l fun rName =>
        elim_exists_l fun lDev => elim_exists_l fun rDev => elim_pure_l fun hser => ?_
      have hpack : (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) ⊢ addrOwn := by
        rw [haeq]; unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ dqL)
        refine Entails.trans ?_ (sepExists_intro _ dqR)
        refine Entails.trans ?_ (sepExists_intro _ lName)
        refine Entails.trans ?_ (sepExists_intro _ rName)
        refine Entails.trans ?_ (sepExists_intro _ lDev)
        refine Entails.trans ?_ (sepExists_intro _ rDev)
        exact pure_sepConj_intro_left hser Entails.rfl
      exact Entails.trans (by dsimp only [c]; unfold_ctx; sep_cancel) (smMut_b1_run c dqL dqR lName rName lDev rDev hser hpack)

end BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant
