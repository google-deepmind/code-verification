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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoSignalMsgNewDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify3a
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Specifications.LibsignalSignalMessage
meta import Lean

/-!
# `SignalMessage::new` Top-Level Contract (`P032`, `Protocol.CodecsWireMsg5`)

Proves the `0-sorry` layout-generic `AbiCallOk` contracts `signal_message_new_atom_ok`,
`signal_message_new_sym_ok`, and `signal_message_new_valid_sym_ok` for `P032`
(`SignalMessage::new`) via `ProofLib.VDec` (`GeneratedLean.VDec.ProtoSignalMsgNewDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey IdentityKey SignalMessage ProtoSignalMessage
  versionByte serializeContent computeMac
)
open CryptoVerification.LibsignalProtoCodec (
  protoSignalCodec encodeBytesField encodeUint32Field encodeKey
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx ProtocolCodecsCtx sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word PublicKeyAt IdentityKeyAt ProtocolAddressOwn
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys ProtocolProstPrimitives prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds optU32FieldLen optBytesFieldLen
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWireSignalMessageHdr ProtoWireSignalMessageAt protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec wire_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  serializeProtocolAddresses serializeProtocolAddresses_some_length
  OtrAddressesOwn SerializeAddressesPost serializeAddressesSpec serialize_addresses_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec compute_mac_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  signalMessageNewAtom signalMessageNewSym
  protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed signalMessageNewCallSpec
  mallocPhysCost_le_stepPhys bytesMergeStepPhys_mono mallocSlotsCost_le_32
  spqrProto_encodeVarint_length encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open VDec.IR (CalleeEnv IRReaches IRCallSpec Val)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnvTail_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOkTail_data
  stackArgsOwn fnAbiBridgeStack_of_fixed
  liftFnAtom_sound_alloca_tail_stack
  checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
)
open GeneratedLean.VDec.ProtoSignalMsgNewDecomp (
  protoSignalMsgNewMachCFG protoSignalMsgNewHints protoSignalMsgNewIR protoSignalMsgNew_decompiled protoSignalMsgNew_all64
  protoSignalMsgNew_ir_0 protoSignalMsgNew_ir_1 protoSignalMsgNew_ir_2 protoSignalMsgNew_ir_3 protoSignalMsgNew_ir_4 protoSignalMsgNew_ir_5 protoSignalMsgNew_ir_6 protoSignalMsgNew_ir_7
  protoSignalMsgNew_ir_8 protoSignalMsgNew_ir_9 protoSignalMsgNew_ir_10 protoSignalMsgNew_ir_11 protoSignalMsgNew_ir_14 protoSignalMsgNew_ir_15 protoSignalMsgNew_ir_16 protoSignalMsgNew_ir_17
  protoSignalMsgNew_ir_18 protoSignalMsgNew_ir_19 protoSignalMsgNew_ir_20 protoSignalMsgNew_ir_21 protoSignalMsgNew_ir_22 protoSignalMsgNew_ir_23 protoSignalMsgNew_ir_24 protoSignalMsgNew_ir_25
  protoSignalMsgNew_ir_26 protoSignalMsgNew_ir_27 protoSignalMsgNew_ir_28 protoSignalMsgNew_ir_29 protoSignalMsgNew_ir_30 protoSignalMsgNew_ir_31 protoSignalMsgNew_ir_32 protoSignalMsgNew_ir_33
  protoSignalMsgNew_ir_34 protoSignalMsgNew_ir_35 protoSignalMsgNew_ir_36 protoSignalMsgNew_ir_37 protoSignalMsgNew_ir_38 protoSignalMsgNew_ir_39 protoSignalMsgNew_ir_40 protoSignalMsgNew_ir_41
  protoSignalMsgNew_ir_43 protoSignalMsgNew_ir_44 protoSignalMsgNew_ir_45 protoSignalMsgNew_ir_46 protoSignalMsgNew_ir_47 protoSignalMsgNew_ir_48 protoSignalMsgNew_ir_62 protoSignalMsgNew_ir_63
  protoSignalMsgNew_ir_64 protoSignalMsgNew_ir_66 protoSignalMsgNew_ir_67 protoSignalMsgNew_ir_68 protoSignalMsgNew_ir_69 protoSignalMsgNew_ir_70 protoSignalMsgNew_ir_71 protoSignalMsgNew_ir_72 protoSignalMsgNew_ir_73
)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin || h.isConstOf ``BitVec

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut ignoreSet : Lean.FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let s := decl.userName.toString
      if s == "F" || s == "m" || s == "pl" || s == "ctx" || s == "onExit" || s == "wire" ||
         s == "prost" || s == "ab" || s == "sretPtr" || s == "macKeyPtr" || s == "localAddrOptPtr" ||
         s == "remoteAddrPtr" || s == "srkPtr" || s == "ctPtr" || s == "localIkPtr" ||
         s == "remoteIkPtr" || s == "pqMsgPtr" || s == "ver" || s == "macKey" || s == "addrOwn" ||
         s == "serializedAddrs" || s == "srk" || s == "counter" || s == "prevCounter" ||
         s == "ct" || s == "pqMsg" || s == "localIk" || s == "remoteIk" ||
         s == "physAvail" || s == "slotsAvail" || s == "mcs" || s == "abiSpec" ||
         s == "stackVals" || s == "smVal" || s == "hintsMcs" || s == "irSpec" ||
         s == "postGoal" || s == "tailGoal" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail || decl.isLet then continue
      if some decl.fvarId == negFVar? then continue
      let ty := decl.type
      if !isArithProp ty then continue
      let ty ← if ty.hasMVar then Lean.instantiateMVars ty else pure ty
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, fvs, !isAnd)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
        if ignoreSet.contains fv then acc else acc.insert fv
      if !seedTight.isEmpty then
        let mut t1a : Array Lean.Expr := #[negExpr]
        let mut t1b : Array Lean.Expr := #[negExpr]
        for (e, fvs, nonAnd) in cands do
          if fvarsOverlap fvs seedTight then
            t1b := t1b.push e
            if nonAnd then t1a := t1a.push e
        if t1a.size > 1 && (← tryFacts t1a.toList) then return
        if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2a : Array Lean.Expr := #[negExpr]
      for (e, fvs, nonAnd) in cands do
        if nonAnd && fvarsOverlap fvs seed0 then
          t2a := t2a.push e
      if t2a.size > 1 && (← tryFacts t2a.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _) in cands do
        t3 := t3.push e
      if (← tryFacts t3.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _) in cands do
        t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

/-! ## 1. Pure Length, Budget, & Stack-Slot Helpers -/

private def ValidOtrAddrOwn (block : BitVec 64 → Nat → SepProp) (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
  (localAddrOptPtr ≠ 0#64 ∧
    ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev ∧
      addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn block remoteAddrPtr dqR rName rDev)) ∨
  addrOwn = OtrAddressesOwn block uuidParse localAddrOptPtr remoteAddrPtr serializedAddrs

private def smNewPaB (pa : Nat) (a : Bool) : Nat :=
  (if a then pa - mallocPhysCost 36 else pa) - mallocPhysCost 33
private def smNewSaB (sa : Nat) (a : Bool) : Nat :=
  (if a then sa - mallocSlotsCost 36 else sa) - mallocSlotsCost 33
private def smNewPaC (c pa : Nat) (a : Bool) : Nat :=
  if c = 0 then smNewPaB pa a else smNewPaB pa a - mallocPhysCost c
private def smNewSaC (c sa : Nat) (a : Bool) : Nat :=
  if c = 0 then smNewSaB sa a else smNewSaB sa a - mallocSlotsCost c
private def smNewPaD (c p pa : Nat) (a : Bool) : Nat :=
  if p = 0 then smNewPaC c pa a else smNewPaC c pa a - mallocPhysCost p
private def smNewSaD (c p sa : Nat) (a : Bool) : Nat :=
  if p = 0 then smNewSaC c sa a else smNewSaC c sa a - mallocSlotsCost p

private theorem sm_new_budgets_arith
    (K m36 m33 ref33 mc mp mcap bc bp bcap s36 s33 sc sp scap physAvail slotsAvail
     paA saA paC saC paD saD : Nat)
    (hp36 : m36 ≤ K) (hp33 : m33 ≤ K) (hs36 : s36 ≤ 32) (hs33 : s33 ≤ 32)
    (hpc : mc ≤ bc) (hpp : mp ≤ bp) (hpcap : mcap ≤ bcap)
    (hsc : sc ≤ 32) (hsp : sp ≤ 32) (hscap : scap ≤ 32)
    (hphys : 4 * K + 2 * bc + 2 * bp + bcap ≤ physAvail)
    (hslots : 288 ≤ slotsAvail)
    (hpaA : physAvail - m36 ≤ paA) (hsaA : slotsAvail - s36 ≤ saA)
    (hpaC : physAvail - m36 - m33 - mc ≤ paC) (hsaC : slotsAvail - s36 - s33 - sc ≤ saC)
    (hpaD : physAvail - m36 - m33 - mc - mp ≤ paD)
    (hsaD : slotsAvail - s36 - s33 - sc - sp ≤ saD) :
    m36 ≤ physAvail ∧ s36 ≤ slotsAvail ∧
    m33 ≤ paA ∧ s33 ≤ saA ∧
    mc ≤ paA - m33 ∧ sc ≤ saA - s33 ∧
    mp ≤ paC ∧ sp ≤ saC ∧
    mcap ≤ paD ∧ scap ≤ saD ∧
    2 * m33 + mc + mp ≤ paD - mcap ∧
    2 * s33 + sc + sp ≤ saD - scap ∧
    physAvail - (4 * K + 2 * bc + 2 * bp + bcap) ≤
      ((paD - mcap) - m33 + ref33 - m33 + ref33) - mc - mp ∧
    slotsAvail - 288 ≤
      ((saD - scap) - 2 * s33) - sc - sp := by
  have hpaA' : physAvail - m36 ≤ paA := hpaA
  have hpaC' : physAvail - (m36 + m33 + mc) ≤ paC := by
    rw [← Nat.sub_sub, ← Nat.sub_sub]; exact hpaC
  have hpaD' : physAvail - (m36 + m33 + mc + mp) ≤ paD := by
    rw [← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub]; exact hpaD
  have hsaA' : slotsAvail - s36 ≤ saA := hsaA
  have hsaC' : slotsAvail - (s36 + s33 + sc) ≤ saC := by
    rw [← Nat.sub_sub, ← Nat.sub_sub]; exact hsaC
  have hsaD' : slotsAvail - (s36 + s33 + sc + sp) ≤ saD := by
    rw [← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub]; exact hsaD
  have hsumP : m36 + m33 + mc + mp + mcap + (2 * m33 + mc + mp) ≤ 4 * K + 2 * bc + 2 * bp + bcap := by
    clear hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsaD' hs36 hs33 hsc hsp hscap; omega
  have hsumS : s36 + s33 + sc + sp + scap + (2 * s33 + sc + sp) ≤ 288 := by
    clear hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsaD' hp36 hp33 hpc hpp hpcap; omega
  have hPtot : m36 + m33 + mc + mp + mcap + (2 * m33 + mc + mp) ≤ physAvail := Nat.le_trans hsumP hphys
  have hStot : s36 + s33 + sc + sp + scap + (2 * s33 + sc + sp) ≤ slotsAvail := Nat.le_trans hsumS hslots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsaD' hsumP hsumS hStot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsaD' hsumP hsumS hPtot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaC' hpaD' hsaA' hsaC' hsaD' hsumP hsumS hStot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaC' hsaD' hsumP hsumS hPtot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaC' hpaD' hsaA' hsaC' hsaD' hsumP hsumS hStot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaC' hsaD' hsumP hsumS hPtot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaD' hsaA' hsaC' hsaD' hsumP hsumS hStot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaD' hsumP hsumS hPtot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hsaA' hsaC' hsaD' hsumP hsumS hStot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsumP hsumS hPtot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hsaA' hsaC' hsaD' hsumP hsumS hStot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsumP hsumS hPtot; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hslots hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hsaA' hsaC' hsaD' hsumS hStot
    have h1 : physAvail - (4 * K + 2 * bc + 2 * bp + bcap) ≤ physAvail - (m36 + m33 + mc + mp + mcap + (2 * m33 + mc + mp)) :=
      Nat.sub_le_sub_left hsumP physAvail
    refine Nat.le_trans h1 ?_
    clear hsumP hphys h1; omega
  · clear hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hpaA hsaA hpaC hsaC hpaD hsaD hpaA' hpaC' hpaD' hsaA' hsaC' hsumP hPtot
    have h1 : slotsAvail - 288 ≤ slotsAvail - (s36 + s33 + sc + sp + scap + (2 * s33 + sc + sp)) :=
      Nat.sub_le_sub_left hsumS slotsAvail
    refine Nat.le_trans h1 ?_
    clear hsumS hslots h1; omega

private theorem sm_new_budgets_ok (ctLen pqLen cap physAvail slotsAvail : Nat) (addrSome : Bool)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    let paA := if addrSome then physAvail - mallocPhysCost 36 else physAvail
    let saA := if addrSome then slotsAvail - mallocSlotsCost 36 else slotsAvail
    let paEnc := smNewPaD ctLen pqLen physAvail addrSome - mallocPhysCost cap
    let saEnc := smNewSaD ctLen pqLen slotsAvail addrSome - mallocSlotsCost cap
    mallocPhysCost 36 ≤ physAvail ∧ mallocSlotsCost 36 ≤ slotsAvail ∧
    mallocPhysCost 33 ≤ paA ∧ mallocSlotsCost 33 ≤ saA ∧
    mallocPhysCost ctLen ≤ smNewPaB physAvail addrSome ∧ mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSome ∧
    mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrSome ∧ mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSome ∧
    mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrSome ∧ mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSome ∧
    2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤ paEnc ∧
    2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤ saEnc ∧
    physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
      computeMacPhysAfter paEnc - mallocPhysCost ctLen - mallocPhysCost pqLen ∧
    slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter saEnc - mallocSlotsCost ctLen - mallocSlotsCost pqLen := by
  dsimp only [smNewPaD, smNewSaD, smNewPaC, smNewSaC, smNewPaB, smNewSaB]
  have hp36 : mallocPhysCost 36 ≤ 1081344 := by decide
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
  have hs36 : mallocSlotsCost 36 ≤ 32 := mallocSlotsCost_le_32 36
  have hs33 : mallocSlotsCost 33 ≤ 32 := mallocSlotsCost_le_32 33
  have hpc := mallocPhysCost_le_stepPhys ctLen; have hpp := mallocPhysCost_le_stepPhys pqLen
  have hpcap : mallocPhysCost cap ≤ bytesMergeStepPhys (ctLen + pqLen + 256) :=
    Nat.le_trans (mallocPhysCost_le_stepPhys cap) (bytesMergeStepPhys_mono hcap_le)
  have hsc := mallocSlotsCost_le_32 ctLen; have hsp := mallocSlotsCost_le_32 pqLen
  have hscap := mallocSlotsCost_le_32 cap
  unfold signalMessageNewPhysNeed at hphys ⊢; unfold smNewSlotsNeed at hslots ⊢
  unfold computeMacPhysAfter computeMacSlotsAfter
  generalize mallocPhysCost 36 = m36 at hp36 ⊢; generalize mallocPhysCost 33 = m33 at hp33 ⊢
  generalize mallocSlotsCost 36 = s36 at hs36 ⊢; generalize mallocSlotsCost 33 = s33 at hs33 ⊢
  generalize mallocPhysCost ctLen = mc at hpc ⊢; generalize mallocPhysCost pqLen = mp at hpp ⊢
  generalize mallocPhysCost cap = mcap at hpcap ⊢
  generalize bytesMergeStepPhys ctLen = bc at hphys hpc ⊢; generalize bytesMergeStepPhys pqLen = bp at hphys hpp ⊢
  generalize bytesMergeStepPhys (ctLen + pqLen + 256) = bcap at hphys hpcap ⊢
  generalize mallocSlotsCost ctLen = sc at hsc ⊢; generalize mallocSlotsCost pqLen = sp at hsp ⊢
  generalize mallocSlotsCost cap = scap at hscap ⊢
  cases addrSome <;> by_cases hc0 : ctLen = 0 <;> by_cases hp0 : pqLen = 0 <;>
    simp only [hc0, hp0, Bool.false_eq_true, ↓reduceIte] <;>
    refine sm_new_budgets_arith 1081344 m36 m33 _ mc mp mcap bc bp bcap s36 s33 sc sp scap physAvail slotsAvail _ _ _ _ _ _
      hp36 hp33 hs36 hs33 hpc hpp hpcap hsc hsp hscap hphys hslots ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact Nat.le_refl _
    | exact Nat.sub_le _ _
    | exact Nat.sub_le_sub_right (Nat.sub_le _ _) _
    | exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
    | exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.sub_le _ _) _)
    | exact Nat.sub_le_sub_right (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.sub_le _ _) _)) _
    | exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le _ _) _) _
    | exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le _ _) _) _)
    | exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le _ _) _) _) _
    | exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.sub_le _ _) _))

private theorem wireEncodedLen_le (hdr : ProtoWireSignalMessageHdr) (ctLen pqLen : Nat)
    (hrk : hdr.ratchetKey = some ⟨33, hdr.ratchetKey.getD ⟨0, 0, 0⟩ |>.bufPtr, 33⟩)
    (hct : hdr.ciphertext.map WireVecSlot.len = some ctLen)
    (hpq : hdr.pqRatchet.map WireVecSlot.len = (if pqLen = 0 then none else some pqLen))
    (haddr : ∀ s, hdr.addresses = some s → s.len = 36) :
    protoWireSignalMessageEncodedLen hdr ≤ ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen
  have h1 : optBytesFieldLen (hdr.ratchetKey.map WireVecSlot.len) ≤ 44 := by
    rw [hrk]; dsimp only [Option.map, optBytesFieldLen]; have := (varintLen_bounds 33#64).2; pm_omega
  have h2 : optU32FieldLen hdr.counter ≤ 11 := by
    cases hdr.counter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; pm_omega
  have h3 : optU32FieldLen hdr.previousCounter ≤ 11 := by
    cases hdr.previousCounter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; pm_omega
  have h4 : optBytesFieldLen (hdr.ciphertext.map WireVecSlot.len) ≤ 11 + ctLen := by
    rw [hct]; dsimp only [optBytesFieldLen]; have := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2; pm_omega
  have h5 : optBytesFieldLen (hdr.pqRatchet.map WireVecSlot.len) ≤ 11 + pqLen := by
    rw [hpq]; split
    · simp [optBytesFieldLen]
    · dsimp only [optBytesFieldLen]; have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; pm_omega
  have h6 : optBytesFieldLen (hdr.addresses.map WireVecSlot.len) ≤ 47 := by
    cases ha : hdr.addresses with
    | none => simp [optBytesFieldLen]
    | some s =>
      dsimp only [Option.map, optBytesFieldLen]; rw [haddr s ha]
      have := (varintLen_bounds 36#64).2; pm_omega
  pm_omega

private theorem serializeContent_len_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8))) (hdr : ProtoWireSignalMessageHdr)
    (rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
    (hhdr : hdr =
      { ratchetKey := some ⟨33, rkPtr, 33⟩
        ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
        pqRatchet := if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
        addresses := serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩
        counter := some counter
        previousCounter := some prevCounter })
    (haddr36 : ∀ bs, serializedAddrs = some bs → bs.length = 36) :
    (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs).length =
      1 + protoWireSignalMessageEncodedLen hdr := by
  have hp := protoWireSignalMessageEncodedLen_eq hdr
    { ratchetKey := some srk.serialize, counter := some counter, previousCounter := some prevCounter,
      ciphertext := some ct, pqRatchet := if pqMsg.isEmpty then none else some pqMsg,
      addresses := serializedAddrs }
    (by subst hhdr; simp [PublicKey.serialize]) (by subst hhdr; rfl) (by subst hhdr; rfl)
    (by subst hhdr; rfl) (by subst hhdr; dsimp only; cases pqMsg <;> rfl)
    (by subst hhdr; dsimp only; cases h : serializedAddrs with
        | none => rfl | some bs => simp [haddr36 bs h])
  unfold serializeContent; simp [hp]; pm_omega

private theorem computeMac_len8 (F : ShaCompress) (localIk remoteIk : IdentityKey)
    (macKey : BitVec 256) (content : List (BitVec 8)) :
    (computeMac F localIk remoteIk macKey content).length = 8 := by
  simp only [computeMac, CryptoGames.HMAC.hmacSha256Trunc8, List.length_take,
    CryptoHmacInit.hmacWith_length]; decide

private theorem stackArgs6_eq (sp v0 v1 v2 v3 v4 v5 : BitVec 64) :
    ptsTo sp .full (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++
        leBytes64 v3 ++ leBytes64 v4 ++ leBytes64 v5) =
      stackArgsOwn sp .full [v0, v1, v2, v3, v4, v5] := by
  dsimp only [stackArgsOwn, VDec.Lift.stackArgsOwnAux]
  unfold ptsToU64
  simp only [List.append_assoc, sepConj_emp, BitVec.add_zero]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private def optAddrBufOwn (block : BitVec 64 → Nat → SepProp) (addrBufPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) : SepProp :=
  match serializedAddrs with
  | none => emp
  | some ab_ => ptsTo addrBufPtr .full ab_ ∗ block addrBufPtr 36

private theorem bv_off_bnd {p : BitVec 64} {M len : Nat} {off : BitVec 64}
    (hb : p.toNat + M ≤ 2 ^ 64) (ho : off.toNat + len ≤ M) :
    (p + off).toNat + len ≤ 2 ^ 64 := by
  by_cases hl : len = 0
  · subst hl; have := (p + off).isLt; pm_omega
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by pm_omega : p.toNat + off.toNat < 2 ^ 64)]; pm_omega

private theorem u32_trunc_zext64 (x : BitVec 32) : BitVec.truncate 32 (x.zeroExtend 64) = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ver_trunc8_zext32 (ver : BitVec 8) :
    BitVec.truncate 8 (ver.zeroExtend 32) = ver := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ver_trunc32_zext64 (ver : BitVec 8) :
    BitVec.truncate 32 (ver.zeroExtend 64) = ver.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem ver_byte_orr4 (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| BitVec.zeroExtend 32 ver <<< (4 % 32)) = versionByte ver := by
  unfold versionByte CryptoGames.LibsignalSession.currentVersion
  apply BitVec.eq_of_getLsbD_eq; intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  | n + 8 => simp [Nat.not_lt.mpr (Nat.le_add_left 8 n)]

private theorem ofNat64_bit63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n)[63] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
  exact Nat.testBit_lt_two_pow h

private theorem u64_pack_u32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  · intro i hi1 _
    have hi8 : i < 8 := by simpa [AtomSep.Pure.leBytes64_length] using hi1
    interval_cases i <;> simp [leBytes64, leBytes32] <;>
      (ext j hj; interval_cases j <;> simp)

private theorem u128_pack_u64 (lo hi : BitVec 64) :
    leBytes128 (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]
  · intro i hi1 _
    have hi16 : i < 16 := by simpa [AtomSep.Pure.leBytes128_length] using hi1
    interval_cases i <;> simp [leBytes128, leBytes64] <;>
      (ext j hj; interval_cases j <;> simp)

private theorem u32_pair_of_pack (p : BitVec 64) (lo hi : BitVec 32) :
    ptsToU64 p .full (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) := by
  unfold ptsToU64 ptsToU32
  rw [u64_pack_u32, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
      AtomSep.Pure.leBytes32_length]

private theorem version_byte_trunc (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| (BitVec.truncate 32 (ver.zeroExtend 64) <<< 4)) = versionByte ver := by
  rw [ver_trunc32_zext64]; exact ver_byte_orr4 ver

private theorem opt_u32_word_of_pack (p : BitVec 64) (v : BitVec 32) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full (1#64 ||| (v.zeroExtend 64 <<< 32)) ⊢ OptU32WordAt p .full (some v) := by
  unfold OptU32WordAt
  rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).zeroExtend 64 from rfl, u32_pair_of_pack]
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by pm_omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem ptsToU64_of_len8 (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]

private theorem sm_cap_le_63 (ctLen pqLen cap : Nat)
    (hct : ctLen ≤ MAX_MALLOC_REQ) (hpq : pqLen ≤ MAX_MALLOC_REQ)
    (hcap : cap ≤ ctLen + pqLen + 144) :
    cap < 2 ^ 63 ∧ cap ≤ MAX_MALLOC_REQ + MAX_MALLOC_REQ + 144 := by
  have hmax : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  pm_omega

private theorem bv64_sub_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by pm_omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by pm_omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by pm_omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2, h3,
      show (2 ^ 64 - b + a) % 2 ^ 64 = (2 ^ 64 + (a - b)) % 2 ^ 64 by congr 1; pm_omega,
      Nat.add_mod_left, h3]

private theorem sm_append_bytes_check (cap len n : Nat) (hcap : cap < 2 ^ 63) (hle : len + n ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)).c &&
      !(BitVec.ofNat 64 n == BitVec.ofNat 64 cap - BitVec.ofNat 64 len)) = false := by
  rw [bv64_sub_ofNat cap len hcap (by pm_omega), VDec.IR.subPState_c_eq_decide,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)]
  by_cases heq : n = cap - len
  · simp [heq]
  · simp [show ¬(cap - len ≤ n) by pm_omega]

private theorem sm_sub_ne_zero (cap len : Nat) (hcap : cap < 2 ^ 63) (hlt : len < cap) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega),
      Nat.mod_eq_of_lt (by pm_omega)] at ht
  pm_omega

private theorem sm_sub_ge8_check (cap len : Nat) (hcap : cap < 2 ^ 63) (hle : len + 8 ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 cap - BitVec.ofNat 64 len) 7#64).c &&
      !(BitVec.ofNat 64 cap - BitVec.ofNat 64 len == 7#64)) = true := by
  rw [bv64_sub_ofNat cap len hcap (by pm_omega), VDec.IR.subPState_c_eq_decide,
      show (7#64 : BitVec 64).toNat = 7 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
  have hne : (BitVec.ofNat 64 (cap - len) == 7#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega), show (7#64 : BitVec 64).toNat = 7 from rfl] at ht; pm_omega
  simp [hne, show 7 ≤ cap - len by pm_omega]

private theorem sm_ls_equal_check (n : Nat) :
    ((AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)).c &&
      !(BitVec.ofNat 64 n == BitVec.ofNat 64 n)) = false := by simp

private theorem sm_add_one_ne_zero (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at ht
  exact absurd ht (by pm_omega)

/-! ## 2. VDec Callee Environment for `P032` `SignalMessage::new` -/

private def smNewCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoSignalMsgNewMachCFG.symSigs [
    -- 0: __rust_alloc
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    -- 1: __rust_dealloc (normal + tail call)
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    -- 2: __rust_realloc (dead)
    fun _ => False,
    -- 3: __rust_no_alloc_shim_is_unstable_v2
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    -- 4: PublicKey::serialize
    fun s => ∃ pkPtr dq pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    -- 5: memcpy
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- 6: prost::encoding::encode_varint
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    -- 7: RawVec::grow_one (dead)
    fun _ => False,
    -- 8: SignalMessage::compute_mac
    fun s => ∃ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
      s = abiCallSpec 7 1 (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr
        dqS dqR dqK dqM sIk rIk mk msg pa sa),
    -- 9: SignalMessage::serialize_addresses
    fun s => ∃ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
      s = abiCallSpec 3 0 (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa),
    -- 10: proto::wire::SignalMessage::encoded_len
    fun s => ∃ ptr dq hdr,
      s = abiCallSpec 1 1 (wireSignalMessageEncodedLenSpec ptr dq hdr)
  ]

private theorem sm_new_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    VDec.Lift.CalleeAbiEnvTail onExit signalMessageNewAtom pl ctx
      (smNewStackNeed m - 416) (416 + (smNewStackNeed m - 416))
      protoSignalMsgNewMachCFG.symSigs (smNewCallees F m)
      protoSignalMsgNewMachCFG.sretSyms := by
  have hnoVen : ∀ r, r ∈ signalMessageNewAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt signalMessageNewAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers signalMessageNewAtom.id r.offset
  have hleTail : smNewStackNeed m - 416 ≤ 416 + (smNewStackNeed m - 416) := Nat.le_add_left _ _
  have hstk_le : ∀ n, n ≤ smNewStackNeed m - 416 → n ≤ smNewStackNeed m - 416 := fun _ h => h
  have halloc_stk : m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hfree_stk : m.freeStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hser_stk : 128 + Nat.max 1104 m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hmac_stk : 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hpk_stk : 64 + m.mallocStackNeed ≤ smNewStackNeed m - 416 := by
    unfold smNewStackNeed; simp only [Nat.max_def]; repeat (split <;> try omega)
  have h64_stk : 64 ≤ smNewStackNeed m - 416 := by unfold smNewStackNeed; omega
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  refine calleeAbiEnvTail_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, halloc_stk,
          rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩).toTail hleTail
  | 1 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptr, size, pa, sa, hs⟩ =>
        ⟨freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, hfree_stk,
          dealloc_no_refund_in_runtime_ctx m ptr size pa sa hpl hrt hm⟩).toTail hleTail
  | 2 => cases h; exact calleeEntryOkTail_data
  | 3 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; pm_omega, hshim⟩).toTail hleTail
  | 4 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨pkPtr, dq, pk, pa, sa, hs⟩ =>
        ⟨publicKeySerializeSpec m pkPtr dq pk pa sa, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [publicKeySerializeSpec]; pm_omega,
          public_key_serialize_sym_ok m pkPtr dq pk pa sa hpl rt hcore hrt hm⟩).toTail hleTail
  | 5 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨dq, srcBs, hs⟩ =>
        ⟨memcpyUninitSpec dq srcBs, hs, {}, by dsimp [memcpyUninitSpec]; pm_omega, hmemcpy dq srcBs⟩).toTail hleTail
  | 6 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
        ⟨prostEncodeVarintCapSpec val vecPtr bufPtr cap bs, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [prostEncodeVarintCapSpec]; pm_omega, prost.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩).toTail hleTail
  | 7 => cases h; exact calleeEntryOkTail_data
  | 8 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨sretPtr, sIkPtr, rIkPtr, mkPtr, msgPtr, dqS, dqR, dqK, dqM, sIk, rIk, mk, msg, pa, sa, hs⟩ =>
        ⟨computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
          hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, hmac_stk,
          compute_mac_atom_ok F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa
            hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset⟩).toTail hleTail
  | 9 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨sretPtr, sPtr, rPtr, dqS, dqR, sName, rName, sDev, rDev, pa, sa, hs⟩ =>
        ⟨serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
          hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, hser_stk,
          serialize_addresses_atom_ok m sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa
            hpl rt wire hcore hcodecs hrt hm⟩).toTail hleTail
  | 10 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptr, dq, hdr, hs⟩ =>
        ⟨wireSignalMessageEncodedLenSpec ptr dq hdr, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [wireSignalMessageEncodedLenSpec]; pm_omega,
          wire_signal_message_encoded_len_ctx_ok ptr dq hdr
            (Entails.trans hcodecs LibsignalBinary.Proofs.Protocol.CodecsCoreCtx.protocolCodecsCtx_to_coreNoTryFrom)⟩).toTail hleTail
  | _ + 11 => cases h

private theorem bv64_add_bound (p : BitVec 64) (a b cap : Nat)
    (h1 : p.toNat + cap ≤ 2 ^ 64) (h2 : a + b ≤ cap) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  by_cases hb : b = 0
  · subst hb; have := (p + BitVec.ofNat 64 a).isLt; pm_omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by pm_omega : p.toNat + a < 2 ^ 64)]; pm_omega

private theorem abiCallPre_freeBlockNoRefund
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr len align : BitVec 64) (req pa sa sn : Nat) :
    VDec.Lift.abiCallPre (freeBlockNoRefundSpec heap block ptr req pa sa sn) 3
      [.i64 ptr, .i64 len, .i64 align] =
      (⌜ptr = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa) := rfl

private theorem abiCallPost_freeBlockNoRefund
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa sn : Nat) (args : List Val) :
    VDec.Lift.abiCallPost (freeBlockNoRefundSpec heap block ptr req pa sa sn) args 0 [] =
      heap pa sa := rfl

/-! ## 3. Core `P032` `SignalMessage::new` Proof via VDec (`0-sorry`) -/

attribute [local irreducible]
  SignalMessage.new serializeContent protoSignalCodec signalMessageNewPhysNeed

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
private theorem signal_message_new_core_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : ValidOtrAddrOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  have hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  let mcs := smNewStackNeed m - 416
  let abiSpec := signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
    ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
    smNewSlotsNeed (smNewStackNeed m)
  let stackVals : List (BitVec 64) :=
    [ctPtr, BitVec.ofNat 64 ct.length, localIkPtr, remoteIkPtr, pqMsgPtr, BitVec.ofNat 64 pqMsg.length]
  let smVal := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
    counter prevCounter ct localIk remoteIk pqMsg
  let hintsMcs := { protoSignalMsgNewHints with layout := { protoSignalMsgNewHints.layout with maxCalleeStack := mcs } }
  let irSpec : IRCallSpec :=
    { pre := fun args =>
        ∃ₛ w6 w7 : BitVec 64,
          ⌜args = [.i64 sretPtr, .i64 (ver.zeroExtend 64), .i64 macKeyPtr, .i64 32#64,
                   .i64 localAddrOptPtr, .i64 remoteAddrPtr, .i64 srkPtr,
                   .i64 w6, .i64 w7,
                   .i64 ctPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 localIkPtr,
                   .i64 remoteIkPtr, .i64 pqMsgPtr, .i64 (BitVec.ofNat 64 pqMsg.length)] ∧
            w6.truncate 32 = counter ∧ w7.truncate 32 = prevCounter ∧
            macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧ ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
            pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
            ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
            signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail ∧
            smNewSlotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          addrOwn ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          m.Heap physAvail slotsAvail
      post := fun _ rv =>
        ⌜rv = []⌝ ∗
        ∃ₛ pa' sa' : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
            slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          addrOwn ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          m.Heap pa' sa' }
  have hentryBin : hintsMcs.blockIns[protoSignalMsgNewMachCFG.entry]? =
      some (protoSignalMsgNewHints.blockIns[0]'(by decide)) := rfl
  have hbridge : VDec.Lift.FnAbiBridgeStack hintsMcs
      (protoSignalMsgNewHints.blockIns[0]'(by decide)) irSpec abiSpec := by
    refine fnAbiBridgeStack_of_fixed (retCount := 0) .full stackVals rfl
      (by simp only [stackVals, List.length_cons, List.length_nil]; decide) rfl
      (by dsimp only [abiSpec, signalMessageNewCallSpec, mcs, hintsMcs,
            protoSignalMsgNewHints]; unfold smNewStackNeed; pm_omega)
      (fun rb0 => ?_) (fun rb0 rb' _ => ?_)
    · dsimp only [abiSpec, signalMessageNewCallSpec, irSpec, stackVals,
        VDec.Lift.readEntryLocValsStack, protoSignalMsgNewHints]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8,
          _hsp48, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax, hphys, hslots⟩ => ?_
      refine Entails.trans (by rw [stackArgs6_eq]; sep_perm) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x6)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x7)
      refine pure_sepConj_intro_left ⟨?_, hx6, hx7, hmacNw, hctNw, hpqNw, hsretAl, hsret120,
          hlenMax, hphys, hslots⟩ (by sep_perm)
      change ([Val.i64 rb0.x8, Val.i64 rb0.x0, Val.i64 rb0.x1, Val.i64 rb0.x2, Val.i64 rb0.x3, Val.i64 rb0.x4,
        Val.i64 rb0.x5, Val.i64 rb0.x6, Val.i64 rb0.x7, Val.i64 ctPtr, Val.i64 (BitVec.ofNat 64 ct.length),
        Val.i64 localIkPtr, Val.i64 remoteIkPtr, Val.i64 pqMsgPtr, Val.i64 (BitVec.ofNat 64 pqMsg.length)] : List Val) = _
      simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx8]
    · dsimp only [abiSpec, signalMessageNewCallSpec, irSpec, stackVals,
        VDec.Lift.readCallRetVals]
      rw [← stackArgs6_eq]
      refine Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
      rw [AtomSep.sepExists_sepConj_right]
      refine AtomSep.sepExists_mono fun pa' => ?_
      rw [AtomSep.sepExists_sepConj_right]
      refine AtomSep.sepExists_mono fun sa' => ?_
      sep_cancel
  refine liftFnAtom_sound_alloca_tail_stack signalMessageNewAtom protoSignalMsgNewMachCFG
    hintsMcs protoSignalMsgNewIR (smNewCallees F m)
    irSpec abiSpec (protoSignalMsgNewHints.blockIns[0]'(by decide)) hcode
    (checkFnDecompiled_withMaxCalleeStack mcs protoSignalMsgNew_decompiled)
    (allBlockIn64_withMaxCalleeStack mcs protoSignalMsgNew_all64)
    hentryBin
    (sm_new_callees_ok F m wire prost hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset)
    hbridge ?_
    (halign := by dsimp only [hintsMcs, VDec.Lift.FrameLayout.allAllocasAligned8]; decide)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  intro ab args hab
  dsimp only [irSpec]
  rw [show VDec.IR.allocasUninit ab protoSignalMsgNewIR.allocas 0 = ptsToUninit (ab 0) 288 ∗ emp from rfl]
  ir_exists w6; ir_exists w7
  ir_pure_left ⟨hargs, hw6, hw7, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax, hphys, hslots⟩
  subst hargs
  have hctMax : ct.length ≤ MAX_MALLOC_REQ := by pm_omega
  have hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ := by pm_omega
  have hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64 := by
    have h := (hab 0 288 (by simp [protoSignalMsgNewIR])).2.2
    dsimp [Arm64.USER_VA_LIMIT] at h; pm_omega
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  let postGoal : List Val → SepProp := fun rv =>
    (⌜rv = []⌝ ∗ ∃ₛ pa' sa' : Nat,
      ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
        slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
      SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa' sa') ∗
    VDec.IR.allocasUninit ab protoSignalMsgNewIR.allocas 0
  let tailGoal : List Val → SepProp := fun rv =>
    ⌜rv = []⌝ ∗ ∃ₛ pa' sa' : Nat,
      ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
        slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
      SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa' sa'
  have hret_b73 : ∀ (pa' sa' : Nat),
      physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' →
      slotsAvail - smNewSlotsNeed ≤ sa' →
      IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 73 []
        (ptsToUninit (ab 0) 288 ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa' sa')
        (tailPost := tailGoal) := by
    intro pa' sa' hpa' hsa'
    ir_blk protoSignalMsgNew_ir_73
    dsimp only [postGoal, VDec.IR.allocasUninit, protoSignalMsgNewIR]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa'))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa'))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
    sep_cancel
  -- Stage 4: B66..B73 — write 120B SignalMessage to sretPtr, free temporary srk/ct/pq buffers
  have hb66_sret : ∀ (rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrOutPtr : BitVec 64)
      (addrOutLen : BitVec 64) (pqCapWord : BitVec 64) (pa sa : Nat)
      (content : List (BitVec 8)),
      content = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs →
      content.length + 8 < 2 ^ 63 →
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      (ct.length = 0 → ctTmpPtr = 1#64 ∧ ctOutPtr = 1#64) →
      (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64 ∧
        ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
      (pqMsg.length = 0 → pqCapWord = vecNoneNicheWord ∧ pqOutPtr = 1#64) →
      (pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 pqMsg.length ∧
        pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
        pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
      serPtr ≠ 0#64 → serPtr.toNat + (content.length + 8) ≤ 2 ^ 64 →
      (serializedAddrs = none → addrOutPtr = 0#64) →
      (∀ ab_, serializedAddrs = some ab_ → addrOutPtr ≠ 0#64 ∧ addrOutPtr.toNat + 36 ≤ 2 ^ 64 ∧
        ab_.length = 36 ∧ addrOutLen = 36#64) →
      physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa →
      slotsAvail - smNewSlotsNeed ≤ sa →
      IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 66
        [.i64 sretPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqOutPtr, .i64 ctOutPtr,
         .i64 (BitVec.ofNat 64 ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
         .i64 addrOutPtr, .i64 addrOutLen, .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
        (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
          ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
          ptsToUninit (ab 0 + 16#64) 24 ∗
          ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗
          ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToUninit (ab 0 + 56#64) 8 ∗
          ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗
          ptsToUninit (ab 0 + 72#64) 216 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
          (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
          (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
          (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
          ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
          m.Block serPtr (content.length + 8) ∗
          optAddrBufOwn m.Block addrOutPtr serializedAddrs ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
    intro rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrOutPtr addrOutLen pqCapWord pa sa
      content hcontent hserLen63 hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd ha0 haSome hpa hsa
    ir_alloca_split sretPtr, [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
    ir_materialize_uninit (sretPtr + 113#64), pad7, hpad7
    have hsrk32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
    ir_sep_rw [show PublicKeyAt srkPtr dqSrk srk = (⌜srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo srkPtr dqSrk srk.bytes.toList) from rfl]
    ir_pure_left hsrkBd
    ir_sep_rw [ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
    ir_blk protoSignalMsgNew_ir_66
    have hsrk_out : (ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16)) =
        ptsTo (sretPtr + 56#64) .full srk.bytes.toList := by
      rw [ptsTo_split32_2Q (sretPtr + 56#64) .full srk.bytes.toList hsrk32, BitVec.add_assoc]; rfl
    rw [ver_trunc8_zext32]
    have hsm_own :
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
          ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
          ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
          (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
          ptsToU64 (sretPtr + 40#64) .full serPtr ∗
          ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
          ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
          m.Block serPtr (content.length + 8) ∗
          ptsTo (sretPtr + 56#64) .full srk.bytes.toList ∗
          ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
          ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
          optAddrBufOwn m.Block addrOutPtr serializedAddrs ∗
          ptsToU64 (sretPtr + 104#64) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
          ptsToU8 (sretPtr + 112#64) .full ver ∗
          ptsTo (sretPtr + 113#64) .full pad7) ⊢
        SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) := by
      have hnew_eq : smVal =
          { messageVersion := ver, senderRatchetKey := srk, counter := counter,
            previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
            addresses := serializedAddrs,
            serialized := content ++ computeMac F localIk remoteIk macKey content } := by
        dsimp only [smVal]; unfold SignalMessage.new; rw [← hcontent]
      rw [hnew_eq]
      dsimp only [SignalMessageResultOwn, SignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7)
      refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
      have hpq_own : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length)) ⊢
          RustVecU8Own m.Block sretPtr .full pqMsg := by
        unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
        refine Entails.trans ?_ (sepExists_intro _ pqOutPtr)
        by_cases hp0 : pqMsg.length = 0
        · have hpq1 := (hpq0 hp0).2
          refine pure_sepConj_intro_left ⟨by pm_omega, by pm_omega, by pm_omega, by rw [hpq1]; decide, by rw [hpq1, hp0]; decide⟩ ?_
          simp only [hp0, ↓reduceIte]; sep_perm
        · obtain ⟨_, _, _, hne, hbd⟩ := hpqNz hp0
          refine pure_sepConj_intro_left ⟨by pm_omega, by pm_omega, by pm_omega, hne, hbd⟩ ?_
          simp only [hp0, Nat.sub_self, AtomSep.ptsToUninit_zero, ↓reduceIte]; sep_perm
      have hct_own : (ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
          ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
          (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length)) ⊢
          RustBoxSliceOwn m.Block (sretPtr + 0x18#64) .full ct := by
        unfold RustBoxSliceOwn
        refine Entails.trans ?_ (sepExists_intro _ ctOutPtr)
        rw [show (sretPtr + 0x18#64) + 8#64 = sretPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
            show (0x18#64 : BitVec 64) = 24#64 from rfl]
        by_cases hc0 : ct.length = 0
        · have hct1 := (hct0 hc0).2
          refine pure_sepConj_intro_left ⟨bv_off_bnd hsret120 (by decide), by pm_omega, by rw [hct1]; decide, by rw [hct1, hc0]; decide⟩ ?_
          simp only [hc0, ↓reduceIte]; sep_perm
        · obtain ⟨_, _, hne, hbd⟩ := hctNz hc0
          refine pure_sepConj_intro_left ⟨bv_off_bnd hsret120 (by decide), by pm_omega, hne, hbd⟩ ?_
          simp only [hc0, ↓reduceIte]; sep_perm
      have hser_len : (content ++ computeMac F localIk remoteIk macKey content).length = content.length + 8 := by
        rw [List.length_append, computeMac_len8]
      have hser_own : (ptsToU64 (sretPtr + 40#64) .full serPtr ∗
          ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
          ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
          m.Block serPtr (content.length + 8)) ⊢
          RustBoxSliceOwn m.Block (sretPtr + 0x28#64) .full (content ++ computeMac F localIk remoteIk macKey content) := by
        unfold RustBoxSliceOwn
        refine Entails.trans ?_ (sepExists_intro _ serPtr)
        rw [hser_len, show (sretPtr + 0x28#64) + 8#64 = sretPtr + 48#64 by rw [BitVec.add_assoc]; rfl,
            show (0x28#64 : BitVec 64) = 40#64 from rfl]
        refine pure_sepConj_intro_left ⟨bv_off_bnd hsret120 (by decide), hserLen63, hserNe, hserBd⟩ ?_
        simp only [show content.length + 8 ≠ 0 by pm_omega, ↓reduceIte]; sep_perm
      have haddr_own : (ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
          ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
          optAddrBufOwn m.Block addrOutPtr serializedAddrs) ⊢
          OptBoxSliceOwn m.Block (sretPtr + 0x58#64) .full serializedAddrs := by
        rw [show (0x58#64 : BitVec 64) = 88#64 from rfl]
        cases ha : serializedAddrs with
        | none =>
          dsimp only [OptBoxSliceOwn, optAddrBufOwn]
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addrOutLen))
          rw [ha0 ha, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
          refine pure_sepConj_intro_left ⟨bv_off_bnd hsret120 (by decide), AtomSep.Pure.leBytes64_length _⟩ ?_
          unfold ptsToU64; sep_perm
        | some ab_ =>
          dsimp only [OptBoxSliceOwn, RustBoxSliceOwn, optAddrBufOwn]
          obtain ⟨hne, hbd, h36, hlen36⟩ := haSome ab_ ha
          refine Entails.trans ?_ (sepExists_intro _ addrOutPtr)
          rw [h36, hlen36, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
          refine pure_sepConj_intro_left ⟨bv_off_bnd hsret120 (by decide), by decide, hne, hbd⟩ ?_
          simp only [show (36 : Nat) ≠ 0 by decide, ↓reduceIte]; sep_perm
      have hcnt_own : ptsToU64 (sretPtr + 104#64) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) =
          (ptsToU32 (sretPtr + 0x68#64) .full counter ∗ ptsToU32 (sretPtr + 0x6c#64) .full prevCounter) := by
        rw [u32_pair_of_pack, show (sretPtr + 104#64) + 4#64 = sretPtr + 0x6c#64 by rw [BitVec.add_assoc]; rfl,
            show (0x68#64 : BitVec 64) = 104#64 from rfl]
      have hpk_own : ptsTo (sretPtr + 56#64) .full srk.bytes.toList ⊢ PublicKeyAt (sretPtr + 0x38#64) .full srk := by
        unfold PublicKeyAt; rw [show (0x38#64 : BitVec 64) = 56#64 from rfl]
        exact pure_sepConj_intro_left (bv_off_bnd hsret120 (by decide)) Entails.rfl
      sep_rw [hpq_own, hct_own, hser_own, hpk_own, haddr_own, Entails.of_eq hcnt_own]
      rw [show (0x70#64 : BitVec 64) = 112#64 from rfl, show (0x71#64 : BitVec 64) = 113#64 from rfl]
      sep_perm
    -- B67: free srk.serialize (33 bytes)
    ir_branch hrk33
    · exfalso; revert hrk33; decide
    · ir_sep_rw [← ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
      ir_sep_rw [hsrk_out]
      ir_sep_apply hsm_own
      ir_sep_apply (show ptsTo srkPtr dqSrk srk.bytes.toList ⊢ PublicKeyAt srkPtr dqSrk srk from
        pure_sepConj_intro_left hsrkBd Entails.rfl)
      ir_blk protoSignalMsgNew_ir_67
      ir_sep_apply (show ptsTo rkPtr .full srk.serialize ⊢ |==> ptsToUninit rkPtr 33 by
        rw [show (33 : Nat) = srk.serialize.length by simp [PublicKey.serialize]]; exact ptsTo_uninit_of_full _ _)
      ir_call (freeBlockNoRefundSpec m.Heap m.Block rkPtr 33 pa sa m.freeStackNeed)
      ir_steps
      -- B68: free ctTmpPtr if ct.length ≠ 0
      ir_blk protoSignalMsgNew_ir_68
      have hb70_pq : IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 70 [.i64 pqTmpPtr]
          (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
            ptsToU64 (ab 0 + 8#64) .full srkPtr ∗ ptsToUninit (ab 0 + 16#64) 24 ∗
            ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (ab 0 + 48#64) 4 ∗
            ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
            ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (ab 0 + 72#64) 216 ∗
            (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
            SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) ∗
            ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
            ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
            IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa sa)
          (tailPost := tailGoal) := by
        ir_blk protoSignalMsgNew_ir_70
        by_cases hp0 : pqMsg.length = 0
        · rw [(hpq0 hp0).1]; simp only [hp0, ↓reduceIte]
          ir_branch hbpq
          · ir_alloca_reclaim (ab 0), 288
            exact IRReaches.conseq (by sep_cancel) (hret_b73 pa sa hpa hsa)
          · exfalso; revert hbpq; decide
        · obtain ⟨hcap_eq, hne, hbd, _, _⟩ := hpqNz hp0
          rw [hcap_eq]; simp only [hp0, ↓reduceIte]
          have hne_add : (BitVec.ofNat 64 pqMsg.length + 1#64 == 0#64) = false := sm_add_one_ne_zero pqMsg.length (by pm_omega)
          ir_branch hbpq
          · exfalso; simp [hne_add] at hbpq
          · ir_alloca_reclaim (ab 0), 288
            ir_blk protoSignalMsgNew_ir_71
            ir_sep_apply (ptsTo_uninit_of_full pqTmpPtr pqMsg)
            ir_blk protoSignalMsgNew_ir_72
            -- Tail call __rust_dealloc(pqTmpPtr, pqMsg.length, 1)
            dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet, List.getD, protoSignalMsgNewIR, VDec.IR.allocasUninit]
            refine ⟨abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block pqTmpPtr pqMsg.length pa sa m.freeStackNeed),
              SignalMessageResultOwn m.Block sretPtr .full (.ok (smVal, serializedAddrs)) ∗
              ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
              ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
              IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg,
              ⟨pqTmpPtr, pqMsg.length, pa, sa, rfl⟩, ?_, ?_⟩
            · dsimp only [VDec.Lift.abiCallSpec]
              rw [abiCallPre_freeBlockNoRefund, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
              refine pure_sepConj_intro_left ⟨rfl, hne⟩ ?_
              sep_cancel
            · intro rv
              cases rv with
              | nil =>
                dsimp only [tailGoal, VDec.Lift.abiCallSpec]
                rw [abiCallPost_freeBlockNoRefund]
                refine pure_sepConj_intro_left rfl ?_
                refine Entails.trans ?_ (sepExists_intro _ pa)
                refine Entails.trans ?_ (sepExists_intro _ sa)
                refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
                sep_cancel
              | cons _ _ =>
                dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost]
                exact pure_sepConj_elim_left False.elim
      by_cases hc0 : ct.length = 0
      · simp only [hc0, ↓reduceIte]
        ir_branch hbct
        · exact IRReaches.conseq (by sep_cancel) hb70_pq
        · exfalso; simp at hbct
      · obtain ⟨hne, hbd, _, _⟩ := hctNz hc0
        have hnz : (BitVec.ofNat 64 ct.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
        simp only [hc0, ↓reduceIte]
        ir_branch hbct
        · exfalso; simp [hnz] at hbct
        · ir_blk protoSignalMsgNew_ir_69
          ir_sep_apply (ptsTo_uninit_of_full ctTmpPtr ct)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block ctTmpPtr ct.length pa sa m.freeStackNeed)
          ir_steps
          exact IRReaches.conseq (by sep_cancel) hb70_pq
  -- Stage 3: B39..B64 — compute_mac, append 8-byte MAC, clone final pqRatchet & ciphertext, jump to B66
  have hb39_mac : ∀ (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr : BitVec 64)
      (addrCapWord addrLenWord pqCapWord : BitVec 64) (pa sa : Nat)
      (content : List (BitVec 8)),
      content = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs →
      content.length + 8 < 2 ^ 63 → content.length < 2 ^ 58 →
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      (ct.length = 0 → ctTmpPtr = 1#64) →
      (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64) →
      (pqMsg.length = 0 → pqCapWord = vecNoneNicheWord) →
      (pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 pqMsg.length ∧
        pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
      serPtr ≠ 0#64 → serPtr.toNat + (content.length + 8) ≤ 2 ^ 64 →
      (serializedAddrs = none → addrCapWord = vecNoneNicheWord) →
      (∀ ab_, serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
        addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64) →
      2 * mallocPhysCost 33 + mallocPhysCost ct.length + mallocPhysCost pqMsg.length ≤ pa →
      2 * mallocSlotsCost 33 + mallocSlotsCost ct.length + mallocSlotsCost pqMsg.length ≤ sa →
      physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤
        computeMacPhysAfter pa - mallocPhysCost ct.length - mallocPhysCost pqMsg.length →
      slotsAvail - smNewSlotsNeed ≤
        computeMacSlotsAfter sa - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length →
      IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 39
        [.i64 32#64, .i64 (BitVec.ofNat 64 content.length), .i64 sretPtr, .i64 rkPtr,
         .i64 pqTmpPtr, .i64 33#64, .i64 (BitVec.ofNat 64 ct.length), .i64 (BitVec.ofNat 64 pqMsg.length),
         .i64 addrCapWord, .i64 ctPtr]
        (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
          ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
          ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗
          ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗
          ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗
          ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗
          ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗
          ptsToUninit (ab 0 + 72#64) 104 ∗
          ptsToU64 (ab 0 + 176#64) .full addrBufPtr ∗
          ptsToU64 (ab 0 + 184#64) .full addrLenWord ∗
          ptsToUninit (ab 0 + 192#64) 16 ∗
          VecU8CapOwn (ab 0 + 208#64) serPtr (content.length + 8) content ∗
          ptsToUninit (ab 0 + 232#64) 56 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
          (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
          m.Block serPtr (content.length + 8) ∗
          optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
    intro rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord addrLenWord pqCapWord pa sa
      content hcontent hserLen63 hcontent58 hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd
      ha0 haSome hpaMac hsaMac hpaMin hsaMin
    ir_sep_rw [show VecU8CapOwn (ab 0 + 208#64) serPtr (content.length + 8) content =
      (⌜(ab 0 + 208#64).toNat + 24 ≤ 2 ^ 64 ∧ content.length ≤ content.length + 8 ∧
        0 < content.length + 8 ∧ content.length + 8 < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧
        serPtr.toNat + (content.length + 8) ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
      ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
      ptsTo serPtr .full content ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (content.length + 8 - content.length)) from rfl]
    ir_pure_left _
    ir_alloca_split (ab 0 + 232#64), [48, 8]
    ir_blk protoSignalMsgNew_ir_39
    ir_call (computeMacSpec F m (ab 0 + 232#64) localIkPtr remoteIkPtr macKeyPtr serPtr
      dqLik dqRik dqMac .full localIk remoteIk macKey content pa sa) with _macRet
    swap; · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, bv_off_bnd hab0_bd (by decide), hmacNw, by pm_omega, hcontent58,
      by pm_omega, by pm_omega⟩
    ir_sep_rw [ptsToU64_of_len8 (ab 0 + 232#64 + 8#64) (computeMac F localIk remoteIk macKey content)
      (computeMac_len8 F localIk remoteIk macKey content)]
    ir_steps
    ir_branch hmac_err
    · exfalso; revert hmac_err; decide
    · -- B40: check cap - len > 7 (it equals 8)
      ir_blk protoSignalMsgNew_ir_40
      ir_branch hge8_br
      · exfalso
        rw [bv64_sub_ofNat (content.length + 8) content.length hserLen63 (by pm_omega),
          show content.length + 8 - content.length = 8 by pm_omega] at hge8_br
        revert hge8_br; decide
      · -- B41: write 8-byte MAC at serPtr + content.length, cap == len + 8 -> B43
        rw [show content.length + 8 - content.length = 8 by pm_omega]
        ir_blk protoSignalMsgNew_ir_41
        have hser_app : (ptsTo serPtr .full content ∗
            ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full
              (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0)) =
            ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) := by
          have hml := computeMac_len8 F localIk remoteIk macKey content
          rw [← ptsToU64_of_len8 _ _ hml, ptsTo_append (by pm_omega)]
        have hlen8_eq : BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 (content.length + 8) := by
          simp [BitVec.ofNat_add]
        rw [hlen8_eq]
        ir_branch hrealloc
        · -- B43: clone ct (if ct.length ≠ 0) and pqMsg (if pqMsg.length ≠ 0), then handle addr (B48/B64 -> B66)
          ir_sep_rw [hser_app]
          ir_blk protoSignalMsgNew_ir_43
          let pa1 := computeMacPhysAfter pa
          let sa1 := computeMacSlotsAfter sa
          have hpa_ct : mallocPhysCost ct.length ≤ pa1 := by
            dsimp only [pa1, computeMacPhysAfter]; pm_omega
          have hsa_ct : mallocSlotsCost ct.length ≤ sa1 := by
            dsimp only [sa1, computeMacSlotsAfter]; pm_omega
          -- Factor B48 (some addr) and B64 (none addr) cleanly
          have hb64_none : ∀ (ctOutPtr pqOutPtr junkWord : BitVec 64) (pa3 sa3 : Nat),
              serializedAddrs = none →
              (ct.length = 0 → ctOutPtr = 1#64) →
              (ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
              (pqMsg.length = 0 → pqOutPtr = 1#64) →
              (pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
              physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa3 →
              slotsAvail - smNewSlotsNeed ≤ sa3 →
              IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 64
                [.i64 sretPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqOutPtr, .i64 ctOutPtr,
                 .i64 (BitVec.ofNat 64 ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
                 .i64 junkWord, .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
                (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
                  ptsToU64 (ab 0 + 8#64) .full srkPtr ∗ ptsToUninit (ab 0 + 16#64) 24 ∗
                  ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (ab 0 + 48#64) 4 ∗
                  ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                  ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (ab 0 + 72#64) 216 ∗
                  ptsToUninit sretPtr 120 ∗
                  ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
                  (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
                  (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
                  (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
                  (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
                  ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
                  m.Block serPtr (content.length + 8) ∗
                  optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
                  ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa3 sa3)
                (tailPost := tailGoal) := by
            intro ctOutPtr pqOutPtr junkWord pa3 sa3 hnone hco0 hcoNz hpo0 hpoNz hpa3 hsa3
            ir_blk protoSignalMsgNew_ir_64
            exact IRReaches.conseq (by simp only [optAddrBufOwn, hnone]; sep_cancel)
              (hb66_sret rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr 0#64 junkWord pqCapWord pa3 sa3
                content hcontent hserLen63 hrkNe hrkBd
                (fun h => ⟨hct0 h, hco0 h⟩) (fun h => ⟨(hctNz h).1, (hctNz h).2, (hcoNz h).1, (hcoNz h).2⟩)
                (fun h => ⟨hpq0 h, hpo0 h⟩) (fun h => ⟨(hpqNz h).1, (hpqNz h).2.1, (hpqNz h).2.2, (hpoNz h).1, (hpoNz h).2⟩)
                hserNe hserBd (fun _ => rfl) (fun _ hs => by rw [hnone] at hs; cases hs) hpa3 hsa3)
          have hb48_some : ∀ (ctOutPtr pqOutPtr : BitVec 64) (pa3 sa3 : Nat) (ab_ : List (BitVec 8)),
              serializedAddrs = some ab_ →
              (ct.length = 0 → ctOutPtr = 1#64) →
              (ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
              (pqMsg.length = 0 → pqOutPtr = 1#64) →
              (pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
              physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa3 →
              slotsAvail - smNewSlotsNeed ≤ sa3 →
              IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 48
                [.i64 addrCapWord, .i64 sretPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 pqOutPtr,
                 .i64 ctOutPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 serPtr,
                 .i64 (BitVec.ofNat 64 (content.length + 8)), .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
                (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
                  ptsToU64 (ab 0 + 8#64) .full srkPtr ∗ ptsToUninit (ab 0 + 16#64) 24 ∗
                  ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (ab 0 + 48#64) 4 ∗
                  ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                  ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (ab 0 + 72#64) 104 ∗
                  ptsToU64 (ab 0 + 176#64) .full addrBufPtr ∗ ptsToU64 (ab 0 + 184#64) .full addrLenWord ∗
                  ptsToUninit (ab 0 + 192#64) 96 ∗ ptsToUninit sretPtr 120 ∗
                  ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
                  (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
                  (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
                  (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length) ∗
                  (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
                  ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
                  m.Block serPtr (content.length + 8) ∗
                  optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
                  ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa3 sa3)
                (tailPost := tailGoal) := by
            intro ctOutPtr pqOutPtr pa3 sa3 ab_ hsome hco0 hcoNz hpo0 hpoNz hpa3 hsa3
            obtain ⟨hacap, _, _, _, halen⟩ := haSome ab_ hsome
            rw [hacap, halen]
            ir_blk protoSignalMsgNew_ir_48
            ir_branch haddr_re
            · ir_alloca_reclaim (ab 0 + 72#64), 216
              exact IRReaches.conseq (by sep_cancel)
                (hb66_sret rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrBufPtr 36#64 pqCapWord pa3 sa3
                  content hcontent hserLen63 hrkNe hrkBd
                  (fun h => ⟨hct0 h, hco0 h⟩) (fun h => ⟨(hctNz h).1, (hctNz h).2, (hcoNz h).1, (hcoNz h).2⟩)
                  (fun h => ⟨hpq0 h, hpo0 h⟩) (fun h => ⟨(hpqNz h).1, (hpqNz h).2.1, (hpqNz h).2.2, (hpoNz h).1, (hpoNz h).2⟩)
                  hserNe hserBd (fun hn => by rw [hsome] at hn; cases hn)
                  (fun ab2 hs2 => by rw [hsome] at hs2; cases hs2; exact ⟨(haSome ab_ hsome).2.1, (haSome ab_ hsome).2.2.1, (haSome ab_ hsome).2.2.2.1, rfl⟩)
                  hpa3 hsa3)
            · exfalso; revert haddr_re; decide
          have hb_pq_alloc : ∀ (ctOutPtr : BitVec 64) (pa2 sa2 : Nat),
              (ct.length = 0 → ctOutPtr = 1#64) →
              (ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64) →
              mallocPhysCost pqMsg.length ≤ pa2 → mallocSlotsCost pqMsg.length ≤ sa2 →
              physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa2 - mallocPhysCost pqMsg.length →
              slotsAvail - smNewSlotsNeed ≤ sa2 - mallocSlotsCost pqMsg.length →
              (pqMsg.length ≠ 0 → IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 46
                [.i64 (BitVec.ofNat 64 pqMsg.length), .i64 addrCapWord, .i64 sretPtr, .i64 ctOutPtr,
                 .i64 (BitVec.ofNat 64 ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
                 .i64 (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0),
                 .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
                (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
                  ptsToU64 (ab 0 + 8#64) .full srkPtr ∗ ptsToUninit (ab 0 + 16#64) 24 ∗
                  ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (ab 0 + 48#64) 4 ∗
                  ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
                  ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗
                  ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (ab 0 + 72#64) 104 ∗
                  ptsToU64 (ab 0 + 176#64) .full addrBufPtr ∗ ptsToU64 (ab 0 + 184#64) .full addrLenWord ∗
                  ptsToUninit (ab 0 + 192#64) 96 ∗ ptsToUninit sretPtr 120 ∗
                  ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
                  (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
                  (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
                  (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
                  ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
                  m.Block serPtr (content.length + 8) ∗
                  optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
                  ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa2 sa2)
                (tailPost := tailGoal)) ∧
              (pqMsg.length = 0 → IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 63
                [.i64 addrCapWord, .i64 sretPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 ctOutPtr,
                 .i64 (BitVec.ofNat 64 ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
                 .i64 (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0),
                 .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
                (ptsToU64 (ab 0) .full (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
                  ptsToU64 (ab 0 + 8#64) .full srkPtr ∗ ptsToUninit (ab 0 + 16#64) 24 ∗
                  ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (ab 0 + 48#64) 4 ∗
                  ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
                  ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗
                  ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (ab 0 + 72#64) 104 ∗
                  ptsToU64 (ab 0 + 176#64) .full addrBufPtr ∗ ptsToU64 (ab 0 + 184#64) .full addrLenWord ∗
                  ptsToUninit (ab 0 + 192#64) 96 ∗ ptsToUninit sretPtr 120 ∗
                  ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
                  (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
                  (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
                  (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length) ∗
                  ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
                  m.Block serPtr (content.length + 8) ∗
                  optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
                  ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa2 sa2)
                (tailPost := tailGoal)) := by
            intro ctOutPtr pa2 sa2 hco0 hcoNz hpa_pq hsa_pq hpa3 hsa3
            constructor
            · intro hpq_ne
              ir_blk protoSignalMsgNew_ir_46
              ir_call rustNoAllocShimSpec
              ir_steps
              have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
              ir_call (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed) with pqOut
              swap; · exact ⟨by rw [hpq_toNat]; pm_omega, by rw [hpq_toNat]; exact hpqMax,
                by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; pm_omega,
                by rw [hpq_toNat]; exact hpa_pq, by rw [hpq_toNat]; exact hsa_pq⟩
              simp only [hpq_toNat]
              ir_pure_left ⟨hpqOutNe, _, _, hpqOutBd⟩
              ir_steps; ir_branch hoom
              · exfalso; simp [hpqOutNe] at hoom
              · ir_blk protoSignalMsgNew_ir_47
                ir_sep_rw [show ptsToUninit pqOut pqMsg.length =
                    ptsToUninit pqOut (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
                ir_call (memcpyUninitSpec dqPq pqMsg) with _mc
                ir_pure_left _
                ir_steps
                rcases Option.eq_none_or_eq_some serializedAddrs with ha | ⟨ab_, ha⟩
                · rw [ha0 ha]
                  ir_branch ha_br
                  · ir_alloca_reclaim (ab 0 + 56#64), 8
                    ir_alloca_reclaim (ab 0 + 72#64), 216
                    exact IRReaches.conseq (by simp only [hpq_ne, ↓reduceIte]; sep_cancel)
                      (hb64_none ctOutPtr pqOut _ (pa2 - mallocPhysCost pqMsg.length) (sa2 - mallocSlotsCost pqMsg.length)
                        ha hco0 hcoNz (fun h => absurd h hpq_ne) (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hpa3 hsa3)
                  · exfalso; revert ha_br; decide
                · rw [(haSome ab_ ha).1]
                  ir_branch ha_br
                  · exfalso; revert ha_br; decide
                  · rw [← (haSome ab_ ha).1]
                    ir_alloca_reclaim (ab 0 + 56#64), 8
                    exact IRReaches.conseq (by simp only [hpq_ne, ↓reduceIte]; sep_cancel)
                      (hb48_some ctOutPtr pqOut (pa2 - mallocPhysCost pqMsg.length) (sa2 - mallocSlotsCost pqMsg.length)
                        ab_ ha hco0 hcoNz (fun h => absurd h hpq_ne) (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hpa3 hsa3)
            · intro hpq_0
              ir_blk protoSignalMsgNew_ir_63
              rcases Option.eq_none_or_eq_some serializedAddrs with ha | ⟨ab_, ha⟩
              · rw [ha0 ha]
                ir_branch ha_br
                · exfalso; revert ha_br; decide
                · ir_alloca_reclaim (ab 0 + 56#64), 8
                  ir_alloca_reclaim (ab 0 + 72#64), 216
                  exact IRReaches.conseq (by simp only [hpq_0, ↓reduceIte]; sep_cancel)
                    (hb64_none ctOutPtr 1#64 _ pa2 sa2 ha hco0 hcoNz (fun _ => rfl) (fun h => absurd hpq_0 h)
                      (by pm_omega) (by pm_omega))
              · rw [(haSome ab_ ha).1]
                ir_branch ha_br
                · rw [← (haSome ab_ ha).1]
                  ir_alloca_reclaim (ab 0 + 56#64), 8
                  exact IRReaches.conseq (by simp only [hpq_0, ↓reduceIte]; sep_cancel)
                    (hb48_some ctOutPtr 1#64 pa2 sa2 ab_ ha hco0 hcoNz (fun _ => rfl) (fun h => absurd hpq_0 h)
                      (by pm_omega) (by pm_omega))
                · exfalso; revert ha_br; decide
          by_cases hc0 : ct.length = 0
          · ir_branch hct_br
            · ir_alloca_reclaim (ab 0 + 16#64), 24
              ir_alloca_reclaim (ab 0 + 192#64), 96
              ir_blk protoSignalMsgNew_ir_62
              by_cases hp0 : pqMsg.length = 0
              · ir_branch hpq_br
                · exfalso; simp [hp0] at hpq_br
                · exact IRReaches.conseq (by simp only [hc0, ↓reduceIte]; sep_cancel)
                    ((hb_pq_alloc 1#64 pa1 sa1 (fun _ => rfl) (fun h => absurd hc0 h)
                      (by dsimp only [pa1, computeMacPhysAfter]; pm_omega)
                      (by dsimp only [sa1, computeMacSlotsAfter]; pm_omega)
                      (by pm_omega) (by pm_omega)).2 hp0)
              · have hp_nz : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
                  rw [beq_eq_false_iff_ne]; intro h
                  have ht := congrArg BitVec.toNat h
                  rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
                ir_branch hpq_br
                · exact IRReaches.conseq (by simp only [hc0, ↓reduceIte]; sep_cancel)
                    ((hb_pq_alloc 1#64 pa1 sa1 (fun _ => rfl) (fun h => absurd hc0 h)
                      (by dsimp only [pa1, computeMacPhysAfter]; pm_omega)
                      (by dsimp only [sa1, computeMacSlotsAfter]; pm_omega)
                      (by pm_omega) (by pm_omega)).1 hp0)
                · exfalso; simp only [bne, Bool.not_eq_false', hp_nz] at hpq_br; exact Bool.noConfusion hpq_br
            · exfalso; simp [hc0] at hct_br
          · have hc_nz : (BitVec.ofNat 64 ct.length == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have ht := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
            ir_branch hct_br
            · exfalso; simp [hc_nz] at hct_br
            · ir_alloca_reclaim (ab 0 + 16#64), 24
              ir_alloca_reclaim (ab 0 + 192#64), 96
              ir_blk protoSignalMsgNew_ir_44
              ir_call rustNoAllocShimSpec
              ir_steps
              have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
              ir_call (rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed) with ctOut
              swap; · exact ⟨by rw [hct_toNat]; pm_omega, by rw [hct_toNat]; exact hctMax,
                by decide, by rw [hct_toNat]; change 1 ≤ ct.length; pm_omega,
                by rw [hct_toNat]; exact hpa_ct, by rw [hct_toNat]; exact hsa_ct⟩
              simp only [hct_toNat]
              ir_pure_left ⟨hctOutNe, _, _, hctOutBd⟩
              ir_steps; ir_branch hoom_ct
              · exfalso; simp [hctOutNe] at hoom_ct
              · ir_blk protoSignalMsgNew_ir_45
                ir_sep_rw [show ptsToUninit ctOut ct.length =
                    ptsToUninit ctOut (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
                ir_call (memcpyUninitSpec dqCt ct) with _mc
                ir_pure_left _
                ir_steps
                by_cases hp0 : pqMsg.length = 0
                · ir_branch hpq_br
                  · exact IRReaches.conseq (by simp only [hc0, ↓reduceIte]; sep_cancel)
                      ((hb_pq_alloc ctOut (pa1 - mallocPhysCost ct.length) (sa1 - mallocSlotsCost ct.length)
                        (fun h => absurd h hc0) (fun _ => ⟨hctOutNe, hctOutBd⟩)
                        (by dsimp only [pa1, computeMacPhysAfter]; pm_omega)
                        (by dsimp only [sa1, computeMacSlotsAfter]; pm_omega)
                        (by pm_omega) (by pm_omega)).2 hp0)
                  · exfalso; simp [hp0] at hpq_br
                · have hp_nz : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
                    rw [beq_eq_false_iff_ne]; intro h
                    have ht := congrArg BitVec.toNat h
                    rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
                  ir_branch hpq_br
                  · exfalso; simp [hp_nz] at hpq_br
                  · exact IRReaches.conseq (by simp only [hc0, ↓reduceIte]; sep_cancel)
                      ((hb_pq_alloc ctOut (pa1 - mallocPhysCost ct.length) (sa1 - mallocSlotsCost ct.length)
                        (fun h => absurd h hc0) (fun _ => ⟨hctOutNe, hctOutBd⟩)
                        (by dsimp only [pa1, computeMacPhysAfter]; pm_omega)
                        (by dsimp only [sa1, computeMacSlotsAfter]; pm_omega)
                        (by pm_omega) (by pm_omega)).1 hp0)
        · exfalso; simp at hrealloc
  -- Stage 1+2: B9..B38 — build ProtoWireSignalMessage, encoded_len, alloc serPtr, encode fields 1..6, jump to B39
  have hb9_wire : ∀ (rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
      (pqCapWord : BitVec 64) (addrCapWord addrLenWord : BitVec 64) (addrSome : Bool)
      (pa sa : Nat),
      (serializedAddrs = none → addrSome = false ∧ addrCapWord = vecNoneNicheWord) →
      (∀ ab_, serializedAddrs = some ab_ → addrSome = true ∧ addrCapWord = 36#64 ∧
        addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64) →
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      (ct.length = 0 → ctTmpPtr = 1#64) →
      (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64) →
      (pqMsg.length = 0 → pqCapWord = vecNoneNicheWord) →
      (pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 pqMsg.length ∧
        pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64) →
      pa = smNewPaD ct.length pqMsg.length physAvail addrSome →
      sa = smNewSaD ct.length pqMsg.length slotsAvail addrSome →
      IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 9
        [.i64 (counter.zeroExtend 64), .i64 (prevCounter.zeroExtend 64), .i64 srkPtr,
         .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr,
         .i64 pqCapWord, .i64 pqTmpPtr, .i64 (BitVec.ofNat 64 pqMsg.length),
         .i64 sretPtr, .i64 ctPtr]
        (ptsToUninit (ab 0) 16 ∗
          ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗
          ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗
          ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗
          ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗
          ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToU64 (ab 0 + 72#64) .full addrCapWord ∗
          ptsToU64 (ab 0 + 80#64) .full addrBufPtr ∗
          ptsToU64 (ab 0 + 88#64) .full addrLenWord ∗
          ptsToUninit (ab 0 + 96#64) 192 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
          (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
          optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
    intro rkPtr ctTmpPtr pqTmpPtr addrBufPtr pqCapWord addrCapWord addrLenWord addrSome pa sa
      ha0 haSome hrkNe hrkBd hct0 hctNz hpq0 hpqNz hpaEq hsaEq
    have hq72 : (ptsToU64 (ab 0 + 72#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 80#64) .full addrBufPtr) =
        ptsToU128 (ab 0 + 72#64) .full (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) := by
      unfold ptsToU128 ptsToU64
      rw [u128_pack_u64, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
    let hdr : ProtoWireSignalMessageHdr :=
      { ratchetKey := some ⟨33, rkPtr, 33⟩
        ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
        pqRatchet := if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
        addresses := serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩
        counter := some counter
        previousCounter := some prevCounter }
    have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
      wireEncodedLen_le hdr ct.length pqMsg.length rfl rfl
        (by dsimp only [hdr]; cases pqMsg <;> rfl)
        (fun s hs => by
          dsimp only [hdr] at hs; cases ha : serializedAddrs with
          | none => simp [ha] at hs | some _ => simp [ha] at hs; rw [← hs])
    set wireLen := protoWireSignalMessageEncodedLen hdr
    set cap := wireLen + 9
    have hcap63 := sm_cap_le_63 ct.length pqMsg.length cap hctMax hpqMax (by pm_omega)
    have hbudgets := sm_new_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail addrSome
      (by pm_omega) hphys hslots
    have hcontent_len : (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs).length =
        1 + wireLen :=
      serializeContent_len_eq ver srk counter prevCounter ct pqMsg serializedAddrs hdr
        rkPtr ctTmpPtr pqTmpPtr addrBufPtr rfl (fun ab_ hs => (haSome ab_ hs).2.2.2.2.1)
    ir_alloca_split (ab 0), [8, 8]
    ir_alloca_split (ab 0 + 96#64), [16, 16, 16, 16, 8, 16, 8, 8, 8, 80]
    ir_sep_rw [hq72]
    ir_blk protoSignalMsgNew_ir_9
    have hq168 : ptsToU128 (ab 0 + 168#64) .full (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) =
        (ptsToU64 (ab 0 + 168#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 176#64) .full addrBufPtr) := by
      unfold ptsToU128 ptsToU64
      rw [u128_pack_u64, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
    ir_sep_rw [hq168]
    have htr_c : BitVec.truncate 32 (counter.zeroExtend 64) = counter := u32_trunc_zext64 counter
    have htr_pc : BitVec.truncate 32 (prevCounter.zeroExtend 64) = prevCounter := u32_trunc_zext64 prevCounter
    rw [htr_c, htr_pc]
    -- Build ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr for encoded_len call
    have hhdr_at :
        (ptsToU64 (ab 0 + 96#64) .full 33#64 ∗ ptsToU64 (ab 0 + 104#64) .full rkPtr ∗ ptsToU64 (ab 0 + 112#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 ct.length) ∗ ptsToU64 (ab 0 + 128#64) .full ctTmpPtr ∗
         ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 ct.length) ∗
         ptsToU64 (ab 0 + 144#64) .full pqCapWord ∗ ptsToU64 (ab 0 + 152#64) .full pqTmpPtr ∗
         ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
         ptsToU64 (ab 0 + 168#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 176#64) .full addrBufPtr ∗
         ptsToU64 (ab 0 + 184#64) .full addrLenWord ∗
         ptsToU64 (ab 0 + 192#64) .full (1#64 ||| (counter.zeroExtend 64 <<< 32)) ∗
         ptsToU64 (ab 0 + 200#64) .full (1#64 ||| (prevCounter.zeroExtend 64 <<< 32))) ⊢
        ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr := by
      unfold ProtoWireSignalMessageAt
      refine pure_sepConj_intro_left (bv_off_bnd hab0_bd (by decide)) ?_
      have h1 : (ptsToU64 (ab 0 + 96#64) .full 33#64 ∗ ptsToU64 (ab 0 + 104#64) .full rkPtr ∗ ptsToU64 (ab 0 + 112#64) .full 33#64) ⊢
          OptWireVecSlotAt (ab 0 + 96#64) .full hdr.ratchetKey := by
        dsimp only [hdr, OptWireVecSlotAt]
        rw [show (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl]
        exact pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by decide, by decide⟩ Entails.rfl
      have h2 : (ptsToU64 (ab 0 + 120#64) .full (BitVec.ofNat 64 ct.length) ∗ ptsToU64 (ab 0 + 128#64) .full ctTmpPtr ∗
          ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 ct.length)) ⊢
          OptWireVecSlotAt (ab 0 + 96#64 + 0x18#64) .full hdr.ciphertext := by
        dsimp only [hdr, OptWireVecSlotAt]
        rw [show ab 0 + 96#64 + 0x18#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
            show (ab 0 + 120#64) + 8#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 120#64) + 16#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl]
        exact pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by pm_omega, by pm_omega⟩ Entails.rfl
      have h3 : (ptsToU64 (ab 0 + 144#64) .full pqCapWord ∗ ptsToU64 (ab 0 + 152#64) .full pqTmpPtr ∗
          ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 pqMsg.length)) ⊢
          OptWireVecSlotAt (ab 0 + 96#64 + 0x30#64) .full hdr.pqRatchet := by
        dsimp only [hdr]; rw [show ab 0 + 96#64 + 0x30#64 = ab 0 + 144#64 by rw [BitVec.add_assoc]; rfl]
        cases hp : pqMsg with
        | nil =>
          dsimp only [List.isEmpty, OptWireVecSlotAt]
          rw [hpq0 (by simp [hp])]
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 pqTmpPtr ++ leBytes64 (BitVec.ofNat 64 ([] : List (BitVec 8)).length)))
          refine pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
          unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
            show (ab 0 + 144#64) + 8#64 = ab 0 + 152#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 152#64) + 8#64 = ab 0 + 160#64 by rw [BitVec.add_assoc]; rfl]
          sep_perm
        | cons _ _ =>
          dsimp only [List.isEmpty, OptWireVecSlotAt]
          rw [(hpqNz (by simp [hp])).1, hp, show (ab 0 + 144#64) + 8#64 = ab 0 + 152#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 by rw [BitVec.add_assoc]; rfl]
          exact pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by simp [hp] at hpqMax ⊢; pm_omega, by simp [hp] at hpqMax ⊢; pm_omega⟩ Entails.rfl
      have h4 : (ptsToU64 (ab 0 + 168#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 176#64) .full addrBufPtr ∗
          ptsToU64 (ab 0 + 184#64) .full addrLenWord) ⊢
          OptWireVecSlotAt (ab 0 + 96#64 + 0x48#64) .full hdr.addresses := by
        dsimp only [hdr]; rw [show ab 0 + 96#64 + 0x48#64 = ab 0 + 168#64 by rw [BitVec.add_assoc]; rfl]
        cases ha : serializedAddrs with
        | none =>
          dsimp only [Option.map, OptWireVecSlotAt]; rw [(ha0 ha).2]
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addrBufPtr ++ leBytes64 addrLenWord))
          refine pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
          unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
            show (ab 0 + 168#64) + 8#64 = ab 0 + 176#64 by rw [BitVec.add_assoc]; rfl, show (ab 0 + 176#64) + 8#64 = ab 0 + 184#64 by rw [BitVec.add_assoc]; rfl]
          sep_perm
        | some ab_ =>
          dsimp only [Option.map, OptWireVecSlotAt]
          obtain ⟨_, hac, _, _, _, hal⟩ := haSome ab_ ha
          rw [hac, hal, show (ab 0 + 168#64) + 8#64 = ab 0 + 176#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 168#64) + 16#64 = ab 0 + 184#64 by rw [BitVec.add_assoc]; rfl]
          exact pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by decide, by decide⟩ Entails.rfl
      have h5 : ptsToU64 (ab 0 + 192#64) .full (1#64 ||| (counter.zeroExtend 64 <<< 32)) ⊢
          OptU32WordAt (ab 0 + 96#64 + 0x60#64) .full hdr.counter := by
        rw [show ab 0 + 96#64 + 0x60#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl]
        exact opt_u32_word_of_pack (ab 0 + 192#64) counter (bv_off_bnd hab0_bd (by decide))
      have h6 : ptsToU64 (ab 0 + 200#64) .full (1#64 ||| (prevCounter.zeroExtend 64 <<< 32)) ⊢
          OptU32WordAt (ab 0 + 96#64 + 0x68#64) .full hdr.previousCounter := by
        rw [show ab 0 + 96#64 + 0x68#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl]
        exact opt_u32_word_of_pack (ab 0 + 200#64) prevCounter (bv_off_bnd hab0_bd (by decide))
      sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
    ir_sep_apply hhdr_at
    ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 96#64) .full hdr) with wlenRet
    swap; · exact ⟨rfl, by pm_omega⟩
    ir_pure_left hwlen; subst wlenRet
    have hwl63 : wireLen < 2 ^ 63 := by dsimp only [cap] at hcap63; pm_omega
    ir_steps
    ir_branch hov1
    · exfalso
      rw [AtomSep.addPState_c, BitVec.toNat_ofNat (x := wireLen),
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by pm_omega : wireLen < 2 ^ 64)] at hov1
      simp at hov1; pm_omega
    · ir_blk protoSignalMsgNew_ir_10
      have hadd9_eq : BitVec.ofNat 64 wireLen + 9#64 = BitVec.ofNat 64 cap := by simp [cap, BitVec.ofNat_add]
      have hadd1_eq : BitVec.ofNat 64 wireLen + 1#64 = BitVec.ofNat 64 (wireLen + 1) := by simp [BitVec.ofNat_add]
      rw [hadd9_eq, hadd1_eq]
      ir_branch hov2
      · exfalso
        rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by pm_omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by pm_omega : wireLen + 1 < 2 ^ 64)] at hov2
        dsimp only [cap] at hov2; simp at hov2
      · ir_blk protoSignalMsgNew_ir_11
        have hbit63 : (BitVec.ofNat 64 cap)[63] = false := ofNat64_bit63_false (by pm_omega)
        ir_branch hbit
        · -- B14: store (counter, prevCounter) at ab 0, alloc serPtr of size cap
          ir_blk protoSignalMsgNew_ir_14
          rw [htr_c, htr_pc]
          ir_call rustNoAllocShimSpec
          ir_steps
          have hcap_max : cap ≤ MAX_MALLOC_REQ := by pm_omega
          have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
          ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed) with serPtr
          swap; · exact ⟨by rw [hcap_toNat]; pm_omega, by rw [hcap_toNat]; exact hcap_max,
            by decide, by rw [hcap_toNat]; change 1 ≤ cap; pm_omega,
            by rw [hcap_toNat, hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.1,
            by rw [hcap_toNat, hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.1⟩
          simp only [hcap_toNat]
          ir_pure_left ⟨hserNe, _, _, hserBd⟩
          ir_steps; ir_branch hoom_ser
          · exfalso; simp [hserNe] at hoom_ser
          · -- B15: write Vec header at ab 0 + 208..232, write version byte, call encoded_len again
            ir_alloca_split (ab 0 + 208#64), [16, 8, 56]
            have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by pm_omega)
            rw [show 1 + (cap - 1) = cap by pm_omega] at hser_sp1
            ir_sep_rw [hser_sp1]
            ir_blk protoSignalMsgNew_ir_15
            rw [show ab 0 + BitVec.ofInt 64 288 + 18446744073709551536#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl,
                show ab 0 + BitVec.ofInt 64 288 + 18446744073709551552#64 = ab 0 + 224#64 by rw [BitVec.add_assoc]; rfl]
            ir_call (wireSignalMessageEncodedLenSpec (ab 0 + 96#64) .full hdr) with wlen2
            swap; · exact ⟨rfl, by pm_omega⟩
            ir_pure_left hwlen2; subst wlen2
            ir_steps
            ir_branch hhi
            · exfalso
              rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat (x := wireLen),
                Nat.mod_eq_of_lt (by pm_omega : wireLen < 2 ^ 64)] at hhi
              simp [show ¬(9223372036854775806 ≤ wireLen) by pm_omega] at hhi
            · -- Assemble initial VecU8CapOwn (ab 0 + 208#64) serPtr cap [versionByte ver]
              -- and unpack ProtoWireSignalMessageAt back to ab 0 + 168..192 (since we only need addrBufPtr/addrLenWord later!)
              rw [ver_byte_orr4]
              have hvec0 : (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
                  ptsToU64 (ab 0 + 216#64) .full serPtr ∗
                  ptsToU64 (ab 0 + 224#64) .full 1#64 ∗
                  ptsToU8 serPtr .full (versionByte ver) ∗
                  ptsToUninit (serPtr + 1#64) (cap - 1)) ⊢
                  VecU8CapOwn (ab 0 + 208#64) serPtr cap [versionByte ver] := by
                unfold VecU8CapOwn ptsToU8
                rw [show (ab 0 + 208#64) + 8#64 = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl,
                    show (ab 0 + 208#64) + 16#64 = ab 0 + 224#64 by rw [BitVec.add_assoc]; rfl]
                exact pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by simp; pm_omega, by pm_omega, hcap63.1, hserNe, hserBd⟩ Entails.rfl
              ir_sep_apply hvec0
              -- Helper: reclaim ProtoWireSignalMessageAt except addr fields (+176, +184)
              -- First keep ab 0 + 168..192 alive by opening ProtoWireSignalMessageAt right now!
              have hopt24 : ∀ (p : BitVec 64) (s : Option WireVecSlot),
                  OptWireVecSlotAt p .full s ⊢ |==> ptsToUninit p 24 := by
                intro p s; cases s with
                | none =>
                  dsimp only [OptWireVecSlotAt]; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
                  have h1 := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
                  have h2 := ptsTo_uninit_of_full (p + 8#64) t
                  rw [AtomSep.Pure.leBytes64_length] at h1; rw [ht] at h2
                  have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
                    Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
                  exact Entails.trans (AtomSep.sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))
                | some v =>
                  dsimp only [OptWireVecSlotAt]; refine pure_sepConj_elim_left fun _ => ?_
                  have h1 := ptsTo_uninit_of_full p (leBytes64 (BitVec.ofNat 64 v.cap))
                  have h2 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v.bufPtr)
                  have h3 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 (BitVec.ofNat 64 v.len))
                  rw [AtomSep.Pure.leBytes64_length] at h1 h2 h3
                  have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit (p + 8#64) 16 := by
                    have := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)).symm
                    rw [BitVec.add_assoc] at this; exact Entails.of_eq this
                  have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
                    Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
                  have h23 : (ptsToU64 (p + 8#64) .full v.bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.len)) ⊢
                      |==> ptsToUninit (p + 8#64) 16 :=
                    Entails.trans (AtomSep.sepConj_mono h2 h3) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm1))
                  exact Entails.trans (AtomSep.sepConj_mono h1 h23) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm2))
              have hopt8 : ∀ (p : BitVec 64) (v : BitVec 32),
                  OptU32WordAt p .full (some v) ⊢ |==> ptsToUninit p 8 := by
                intro p v; dsimp only [OptU32WordAt]; refine pure_sepConj_elim_left fun _ => ?_
                have h1 := ptsTo_uninit_of_full p (leBytes32 1#32)
                have h2 := ptsTo_uninit_of_full (p + 4#64) (leBytes32 v)
                rw [AtomSep.Pure.leBytes32_length] at h1 h2
                have hm : (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) ⊢ ptsToUninit p 8 :=
                  Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm
                exact Entails.trans (AtomSep.sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))
              have haddr_out : OptWireVecSlotAt (ab 0 + 96#64 + 0x48#64) .full hdr.addresses ⊢
                  (∃ₛ aBuf aLen : BitVec 64,
                    ⌜(∀ ab_, serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord)⌝ ∗
                    ptsToU64 (ab 0 + 168#64) .full addrCapWord ∗
                    ptsToU64 (ab 0 + 176#64) .full aBuf ∗
                    ptsToU64 (ab 0 + 184#64) .full aLen) := by
                dsimp only [hdr]; rw [show ab 0 + 96#64 + 0x48#64 = ab 0 + 168#64 by rw [BitVec.add_assoc]; rfl]
                cases ha : serializedAddrs with
                | none =>
                  dsimp only [Option.map, OptWireVecSlotAt]
                  refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
                  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE t 0))
                  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE t 8))
                  refine pure_sepConj_intro_left (fun _ hs => by cases hs) ?_
                  rw [(ha0 ha).2, show (ab 0 + 168#64) + 8#64 = ab 0 + 176#64 by rw [BitVec.add_assoc]; rfl]
                  have ht_sp : ptsTo (ab 0 + 176#64) .full t =
                      (ptsToU64 (ab 0 + 176#64) .full (word64OfBytesLE t 0) ∗
                       ptsToU64 (ab 0 + 184#64) .full (word64OfBytesLE t 8)) := by
                    unfold ptsToU64
                    conv_lhs => rw [← List.take_append_drop 8 t]
                    rw [ptsTo_append (by simp [ht]), List.length_take_of_le (by pm_omega),
                      AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
                      AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
                      List.drop_zero, show (t.drop 8).take 8 = t.drop 8 from List.take_of_length_le (by simp [ht]),
                      show (ab 0 + 176#64) + 8#64 = ab 0 + 184#64 by rw [BitVec.add_assoc]; rfl]
                  rw [ht_sp]; sep_perm
                | some ab_ =>
                  dsimp only [Option.map, OptWireVecSlotAt]
                  obtain ⟨_, hac, _, _, _, hal⟩ := haSome ab_ ha
                  refine pure_sepConj_elim_left fun _ => ?_
                  refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
                  refine Entails.trans ?_ (sepExists_intro _ addrLenWord)
                  refine pure_sepConj_intro_left (fun _ _ => ⟨rfl, rfl⟩) ?_
                  rw [hac, hal, show (ab 0 + 168#64) + 8#64 = ab 0 + 176#64 by rw [BitVec.add_assoc]; rfl,
                      show (ab 0 + 168#64) + 16#64 = ab 0 + 184#64 by rw [BitVec.add_assoc]; rfl]; sep_perm
              ir_sep_rw [show ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr =
                (⌜(ab 0 + 96#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗
                  OptWireVecSlotAt (ab 0 + 96#64) .full hdr.ratchetKey ∗
                  OptWireVecSlotAt (ab 0 + 96#64 + 0x18#64) .full hdr.ciphertext ∗
                  OptWireVecSlotAt (ab 0 + 96#64 + 0x30#64) .full hdr.pqRatchet ∗
                  OptWireVecSlotAt (ab 0 + 96#64 + 0x48#64) .full hdr.addresses ∗
                  OptU32WordAt (ab 0 + 96#64 + 0x60#64) .full hdr.counter ∗
                  OptU32WordAt (ab 0 + 96#64 + 0x68#64) .full hdr.previousCounter) from rfl]
              ir_pure_left _
              ir_sep_apply (hopt24 (ab 0 + 96#64) hdr.ratchetKey)
              ir_sep_apply (hopt24 (ab 0 + 96#64 + 0x18#64) hdr.ciphertext)
              ir_sep_apply (hopt24 (ab 0 + 96#64 + 0x30#64) hdr.pqRatchet)
              ir_sep_apply (hopt8 (ab 0 + 96#64 + 0x60#64) counter)
              ir_sep_apply (hopt8 (ab 0 + 96#64 + 0x68#64) prevCounter)
              ir_sep_apply haddr_out
              ir_exists aBuf; ir_exists aLen; ir_pure_left haBufEq
              ir_alloca_reclaim (ab 0 + 72#64), 96
              ir_alloca_reclaim (ab 0 + 192#64), 16
              -- Also split ab 0 (8B) into two u32s so B16 can load counter/prevCounter at ab 0 + 4 and B22 at ab 0 + 0!
              ir_sep_rw [u32_pair_of_pack (ab 0) counter prevCounter]
              -- B16..B38: prost encoding of fields 1..6 into VecU8CapOwn
              set bs0 : List (BitVec 8) := [versionByte ver]
              set bs1 : List (BitVec 8) := bs0 ++ encodeBytesField 1 (some srk.serialize)
              set bs2 : List (BitVec 8) := bs1 ++ encodeUint32Field 2 (some counter)
              set bs3 : List (BitVec 8) := bs2 ++ encodeUint32Field 3 (some prevCounter)
              set bs4 : List (BitVec 8) := bs3 ++ encodeBytesField 4 (some ct)
              set bs5 : List (BitVec 8) := bs4 ++ encodeBytesField 5 (if pqMsg.isEmpty then none else some pqMsg)
              set bs6 : List (BitVec 8) := bs5 ++ encodeBytesField 6 serializedAddrs
              have hbs6_eq : bs6 = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg serializedAddrs := by
                dsimp only [bs6, bs5, bs4, bs3, bs2, bs1, bs0]
                unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
                simp only [List.append_assoc, List.cons_append, List.nil_append]
              have hbs6_len : bs6.length = 1 + wireLen := by rw [hbs6_eq]; exact hcontent_len
              have hbs0_le : bs0.length + 1 ≤ cap := by simp [bs0, cap]
              -- B16 + B17 + B18 + B19 + B20: Field 1 (ratchetKey, tag 0x0a, 33 bytes)
              ir_blk protoSignalMsgNew_ir_16
              have hne_0 := sm_sub_ne_zero cap 1 hcap63.1 (by pm_omega)
              ir_branch hb16_br
              · exfalso; simp [hne_0] at hb16_br
              · ir_blk protoSignalMsgNew_ir_17
                ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 208#64) serPtr cap bs0 hbs0_le)
                ir_pure_left _
                rw [show bs0.length = 1 from rfl]
                ir_blk protoSignalMsgNew_ir_18
                rw [show BitVec.zeroExtend 64 1#32 + 1#64 = BitVec.ofNat 64 (bs0.length + 1) from rfl,
                    show BitVec.truncate 8 (10#32 : BitVec 32) = 0x0a#8 from rfl,
                    show (1 + 1 : Nat) = bs0.length + 1 from rfl]
                ir_sep_rw [show ptsToU8 (serPtr + 1#64) .full 0x0a#8 =
                    ptsTo (serPtr + BitVec.ofNat 64 bs0.length) .full [0x0a#8] from rfl]
                ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 208#64) serPtr cap bs0 0x0a#8 (bv_off_bnd hab0_bd (by decide)) hbs0_le hcap63.1 hserNe hserBd)
                have hsrk_len : srk.serialize.length = 33 := by simp [PublicKey.serialize]
                have hf1_eq : encodeBytesField 1 (some srk.serialize) =
                    [0x0a#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64 ++ srk.serialize := by
                  rw [encodeBytesField_eq_spqr rfl, hsrk_len]; rfl
                have hf1_len : (bs0 ++ [0x0a#8]).length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64).length + 33 ≤ cap := by
                  have : bs1.length ≤ bs6.length := by
                    dsimp only [bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; pm_omega
                  dsimp only [bs1] at this; rw [hf1_eq] at this; simp only [List.length_append, hsrk_len] at this ⊢; pm_omega
                ir_call (prostEncodeVarintCapSpec 33#64 (ab 0 + 208#64) serPtr cap (bs0 ++ [0x0a#8])) with _ev1
                swap; · exact ⟨rfl, rfl, by pm_omega⟩
                set bs0a := (bs0 ++ [0x0a#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64
                ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 208#64) serPtr cap 33 bs0a (by dsimp only [bs0a]; simp only [List.length_append] at hf1_len ⊢; pm_omega))
                ir_pure_left _
                ir_steps
                have hchk1 := sm_append_bytes_check cap bs0a.length 33 hcap63.1 (by dsimp only [bs0a]; simp only [List.length_append] at hf1_len ⊢; pm_omega)
                ir_branch hb18_br
                · exfalso; rw [hchk1] at hb18_br; exact Bool.noConfusion hb18_br
                · ir_blk protoSignalMsgNew_ir_19
                  ir_branch hb19_br
                  · exfalso; revert hb19_br; decide
                  · ir_blk protoSignalMsgNew_ir_20
                    ir_call (memcpyUninitSpec .full srk.serialize) with _mc1
                    swap; · exact ⟨by rw [hsrk_len]; rfl, bv64_add_bound serPtr bs0a.length 33 cap hserBd (by dsimp only [bs0a]; simp only [List.length_append] at hf1_len ⊢; pm_omega), by exact hrkBd⟩
                    ir_pure_left _
                    ir_steps
                    rw [show BitVec.ofNat 64 bs0a.length + 33#64 = BitVec.ofNat 64 (bs0a.length + srk.serialize.length) by
                          rw [hsrk_len]; simp [BitVec.ofNat_add]]
                    ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 (bs0a.length + 33)) (cap - (bs0a.length + 33)) =
                        ptsToUninit (serPtr + BitVec.ofNat 64 (bs0a.length + srk.serialize.length)) (cap - (bs0a.length + srk.serialize.length)) by rw [hsrk_len]]
                    ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 208#64) serPtr cap bs0a srk.serialize
                      (bv_off_bnd hab0_bd (by decide)) (by dsimp only [bs0a]; rw [hsrk_len]; simp only [List.length_append] at hf1_len ⊢; pm_omega)
                      (by pm_omega) hcap63.1 hserNe hserBd)
                    have hbs1_eq : bs0a ++ srk.serialize = bs1 := by
                      dsimp only [bs0a, bs1]; rw [hf1_eq]; simp [List.append_assoc]
                    rw [hbs1_eq, show bs0a.length + srk.serialize.length = bs1.length by rw [← List.length_append, hbs1_eq]]
                    -- B21 + B22: Field 2 (counter, tag 0x10)
                    ir_blk protoSignalMsgNew_ir_21
                    have hbs1_lt : bs1.length < cap := by
                      have : bs1.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; pm_omega
                      pm_omega
                    ir_branch hb21_br
                    · exfalso; simp [sm_sub_ne_zero cap bs1.length hcap63.1 hbs1_lt] at hb21_br
                    · ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 208#64) serPtr cap bs1 (by pm_omega))
                      ir_pure_left _
                      ir_blk protoSignalMsgNew_ir_22
                      rw [show BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1.length + 1) by simp [BitVec.ofNat_add]]
                      ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 208#64) serPtr cap bs1 0x10#8 (bv_off_bnd hab0_bd (by decide)) (by pm_omega) hcap63.1 hserNe hserBd)
                      have hf2_eq : encodeUint32Field 2 (some counter) =
                          [0x10#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64) := by
                        rw [encodeUint32Field_eq_spqr rfl]; rfl
                      have hbs2_le : (bs1 ++ [0x10#8]).length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)).length ≤ cap := by
                        have : bs2.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3]; simp only [List.length_append]; pm_omega
                        dsimp only [bs2] at this; rw [hf2_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                      ir_call (prostEncodeVarintCapSpec (counter.zeroExtend 64) (ab 0 + 208#64) serPtr cap (bs1 ++ [0x10#8])) with _ev2
                      swap; · exact ⟨rfl, rfl, hbs2_le⟩
                      have hbs2_eq : (bs1 ++ [0x10#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64) = bs2 := by
                        dsimp only [bs2]; rw [hf2_eq]; simp [List.append_assoc]
                      rw [hbs2_eq]
                      have hbs2_lt : bs2.length < cap := by
                        have : bs2.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3]; simp only [List.length_append]; pm_omega
                        pm_omega
                      ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 208#64) serPtr cap bs2 (by pm_omega))
                      ir_pure_left _
                      ir_steps
                      ir_branch hb22_br
                      · exfalso; simp [sm_sub_ne_zero cap bs2.length hcap63.1 hbs2_lt] at hb22_br
                      · -- B23: Field 3 (prevCounter, tag 0x18)
                        ir_blk protoSignalMsgNew_ir_23
                        rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by simp [BitVec.ofNat_add]]
                        ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 208#64) serPtr cap bs2 0x18#8 (bv_off_bnd hab0_bd (by decide)) (by pm_omega) hcap63.1 hserNe hserBd)
                        have hf3_eq : encodeUint32Field 3 (some prevCounter) =
                            [0x18#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64) := by
                          rw [encodeUint32Field_eq_spqr rfl]; rfl
                        have hbs3_le : (bs2 ++ [0x18#8]).length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64)).length ≤ cap := by
                          have : bs3.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4]; simp only [List.length_append]; pm_omega
                          dsimp only [bs3] at this; rw [hf3_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                        ir_call (prostEncodeVarintCapSpec (prevCounter.zeroExtend 64) (ab 0 + 208#64) serPtr cap (bs2 ++ [0x18#8])) with _ev3
                        swap; · exact ⟨by rw [u32_trunc_zext64], rfl, hbs3_le⟩
                        have hbs3_eq : (bs2 ++ [0x18#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64) = bs3 := by
                          dsimp only [bs3]; rw [hf3_eq]; simp [List.append_assoc]
                        rw [hbs3_eq]
                        have hbs3_lt : bs3.length < cap := by
                          have : bs3.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4]; simp only [List.length_append]; pm_omega
                          pm_omega
                        ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 208#64) serPtr cap bs3 (by pm_omega))
                        ir_pure_left _
                        ir_steps
                        ir_branch hb23_br
                        · exfalso; simp [sm_sub_ne_zero cap bs3.length hcap63.1 hbs3_lt] at hb23_br
                        · -- B24 + B25 (+ B26): Field 4 (ciphertext, tag 0x22)
                          ir_blk protoSignalMsgNew_ir_24
                          rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by simp [BitVec.ofNat_add]]
                          ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 208#64) serPtr cap bs3 0x22#8 (bv_off_bnd hab0_bd (by decide)) (by pm_omega) hcap63.1 hserNe hserBd)
                          have hf4_eq : encodeBytesField 4 (some ct) =
                              [0x22#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length) ++ ct := by
                            rw [encodeBytesField_eq_spqr rfl]; rfl
                          have hf4_len : (bs3 ++ [0x22#8]).length +
                              (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)).length + ct.length ≤ cap := by
                            have : bs4.length ≤ bs6.length := by dsimp only [bs6, bs5]; simp only [List.length_append]; pm_omega
                            dsimp only [bs4] at this; rw [hf4_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                          ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ct.length) (ab 0 + 208#64) serPtr cap (bs3 ++ [0x22#8])) with _ev4
                          swap; · exact ⟨rfl, rfl, by pm_omega⟩
                          set bs3a := (bs3 ++ [0x22#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)
                          ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 208#64) serPtr cap ct.length bs3a
                            (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega))
                          ir_pure_left _
                          ir_steps
                          have hchk4 := sm_append_bytes_check cap bs3a.length ct.length hcap63.1
                            (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega)
                          ir_branch hb24_br
                          · exfalso; rw [hchk4] at hb24_br; exact Bool.noConfusion hb24_br
                          · -- Factor B27 (fields 5 & 6) after ciphertext copy (empty or nonempty)
                            have hb27_rest : IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 27
                                [.i64 pqCapWord, .i64 rkPtr, .i64 ctTmpPtr, .i64 (BitVec.ofNat 64 bs4.length),
                                 .i64 (BitVec.ofNat 64 pqMsg.length), .i64 sretPtr, .i64 pqTmpPtr,
                                 .i64 33#64, .i64 (BitVec.ofNat 64 ct.length), .i64 ctPtr]
                                (ptsToU32 (ab 0) .full counter ∗ ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
                                  ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
                                  ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗
                                  ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
                                  ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗
                                  ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
                                  ptsToUninit (ab 0 + 48#64) 4 ∗
                                  ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
                                  ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗
                                  ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗
                                  ptsToUninit (ab 0 + 72#64) 96 ∗
                                  ptsToU64 (ab 0 + 168#64) .full addrCapWord ∗
                                  ptsToU64 (ab 0 + 176#64) .full aBuf ∗
                                  ptsToU64 (ab 0 + 184#64) .full aLen ∗
                                  ptsToUninit (ab 0 + 192#64) 16 ∗
                                  VecU8CapOwn (ab 0 + 208#64) serPtr cap bs4 ∗
                                  ptsToUninit (ab 0 + 232#64) 56 ∗
                                  ptsToUninit sretPtr 120 ∗
                                  ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
                                  (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
                                  (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
                                  m.Block serPtr cap ∗
                                  optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
                                  ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
                                  ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
                                  IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
                                  m.Heap (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap))
                                (tailPost := tailGoal) := by
                              -- Stage 2: B35..B38 (Field 6 addresses, when serializedAddrs = some ab_)
                              have hb35_addr : ∀ (ab_ : List (BitVec 8)), serializedAddrs = some ab_ →
                                  IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 35
                                    [.i64 (BitVec.ofNat 64 bs5.length), .i64 32#64, .i64 sretPtr, .i64 rkPtr,
                                     .i64 pqTmpPtr, .i64 33#64, .i64 (BitVec.ofNat 64 ct.length),
                                     .i64 (BitVec.ofNat 64 pqMsg.length), .i64 addrCapWord, .i64 ctPtr]
                                    (ptsToU32 (ab 0) .full counter ∗ ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
                                      ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
                                      ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗
                                      ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
                                      ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗
                                      ptsToU64 (ab 0 + 40#64) .full ctTmpPtr ∗
                                      ptsToUninit (ab 0 + 48#64) 4 ∗
                                      ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
                                      ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗
                                      ptsToU64 (ab 0 + 64#64) .full pqCapWord ∗
                                      ptsToUninit (ab 0 + 72#64) 104 ∗
                                      ptsToU64 (ab 0 + 176#64) .full aBuf ∗
                                      ptsToU64 (ab 0 + 184#64) .full aLen ∗
                                      ptsToUninit (ab 0 + 192#64) 16 ∗
                                      VecU8CapOwn (ab 0 + 208#64) serPtr cap bs5 ∗
                                      ptsToUninit (ab 0 + 232#64) 56 ∗
                                      ptsToUninit sretPtr 120 ∗
                                      ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
                                      (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
                                      (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) ∗
                                      m.Block serPtr cap ∗
                                      optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
                                      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
                                      ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
                                      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
                                      m.Heap (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap))
                                    (tailPost := tailGoal) := by
                                intro ab_ hsome
                                obtain ⟨_, hac, habNe, habBd, hab36, halen⟩ := haSome ab_ hsome
                                obtain ⟨haBuf_eq, haLen_eq⟩ := haBufEq ab_ hsome
                                rw [haBuf_eq, haLen_eq]
                                have hbs5_lt : bs5.length < cap := by
                                  have : bs5.length ≤ bs6.length := by dsimp only [bs6]; simp only [List.length_append]; pm_omega
                                  pm_omega
                                ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 208#64) serPtr cap bs5 (by pm_omega))
                                ir_pure_left _
                                ir_blk protoSignalMsgNew_ir_35
                                ir_branch hb35_br
                                · exfalso; simp [sm_sub_ne_zero cap bs5.length hcap63.1 hbs5_lt] at hb35_br
                                · ir_blk protoSignalMsgNew_ir_36
                                  rw [show BitVec.ofNat 64 bs5.length + 1#64 = BitVec.ofNat 64 (bs5.length + 1) by simp [BitVec.ofNat_add]]
                                  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 208#64) serPtr cap bs5 0x32#8 (bv_off_bnd hab0_bd (by decide)) (by pm_omega) hcap63.1 hserNe hserBd)
                                  have hf6_eq : encodeBytesField 6 (some ab_) =
                                      [0x32#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 36#64 ++ ab_ := by
                                    rw [encodeBytesField_eq_spqr rfl, hab36]; rfl
                                  have hf6_len : (bs5 ++ [0x32#8]).length +
                                      (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 36#64).length + 36 ≤ cap := by
                                    have h6 : bs6.length = bs5.length + (encodeBytesField 6 (some ab_)).length := by
                                      dsimp only [bs6]; rw [hsome, List.length_append]
                                    rw [hf6_eq] at h6; simp only [List.length_append, hab36] at h6 ⊢; pm_omega
                                  rw [halen]
                                  ir_call (prostEncodeVarintCapSpec 36#64 (ab 0 + 208#64) serPtr cap (bs5 ++ [0x32#8])) with _ev6
                                  swap; · exact ⟨rfl, rfl, by pm_omega⟩
                                  set bs5a := (bs5 ++ [0x32#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 36#64
                                  ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 208#64) serPtr cap 36 bs5a
                                    (by dsimp only [bs5a]; simp only [List.length_append] at hf6_len ⊢; pm_omega))
                                  ir_pure_left _
                                  ir_steps
                                  have hchk6 := sm_append_bytes_check cap bs5a.length 36 hcap63.1
                                    (by dsimp only [bs5a]; simp only [List.length_append] at hf6_len ⊢; pm_omega)
                                  ir_branch hb36_br
                                  · exfalso; rw [hchk6] at hb36_br; exact Bool.noConfusion hb36_br
                                  · ir_blk protoSignalMsgNew_ir_37
                                    ir_branch hb37_br
                                    · exfalso; revert hb37_br; decide
                                    · ir_blk protoSignalMsgNew_ir_38
                                      ir_sep_rw [show optAddrBufOwn m.Block addrBufPtr serializedAddrs =
                                          (ptsTo addrBufPtr .full ab_ ∗ m.Block addrBufPtr 36) by simp [optAddrBufOwn, hsome]]
                                      ir_call (memcpyUninitSpec .full ab_) with _mc6
                                      swap; · exact ⟨by rw [hab36]; rfl, bv64_add_bound serPtr bs5a.length 36 cap hserBd (by dsimp only [bs5a]; simp only [List.length_append] at hf6_len ⊢; pm_omega), by exact habBd⟩
                                      ir_pure_left _
                                      ir_steps
                                      rw [show BitVec.ofNat 64 bs5a.length + 36#64 = BitVec.ofNat 64 (bs5a.length + ab_.length) by
                                            rw [hab36]; simp [BitVec.ofNat_add]]
                                      ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 (bs5a.length + 36)) (cap - (bs5a.length + 36)) =
                                          ptsToUninit (serPtr + BitVec.ofNat 64 (bs5a.length + ab_.length)) (cap - (bs5a.length + ab_.length)) by rw [hab36]]
                                      ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 208#64) serPtr cap bs5a ab_
                                        (bv_off_bnd hab0_bd (by decide)) (by dsimp only [bs5a]; rw [hab36]; simp only [List.length_append] at hf6_len ⊢; pm_omega)
                                        (by pm_omega) hcap63.1 hserNe hserBd)
                                      have hbs6_app : bs5a ++ ab_ = bs6 := by
                                        dsimp only [bs5a, bs6]; rw [hsome, hf6_eq]; simp [List.append_assoc]
                                      rw [hbs6_app, show bs5a.length + ab_.length = bs6.length by rw [← List.length_append, hbs6_app], show cap = bs6.length + 8 by pm_omega]
                                      ir_sep_rw [← u32_pair_of_pack (ab 0) counter prevCounter]
                                      exact IRReaches.conseq (by rw [halen, show cap = bs6.length + 8 by pm_omega]; simp only [optAddrBufOwn, hsome]; sep_cancel)
                                        (hb39_mac rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord addrLenWord pqCapWord
                                          (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap) bs6 hbs6_eq
                                          (by pm_omega) (by pm_omega) hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe (by pm_omega)
                                          (fun hn => (ha0 hn).2) (fun ab2 hs2 => (haSome ab2 hs2).2)
                                          (by rw [hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.1)
                                          (by rw [hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.1)
                                          (by rw [hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                          (by rw [hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.2.2))
                              -- B27: Field 5 (pqRatchet)
                              ir_blk protoSignalMsgNew_ir_27
                              by_cases hp0 : pqMsg.length = 0
                              · have hpq_emp : pqMsg = [] := List.eq_nil_of_length_eq_zero hp0
                                have hbs5_eq4 : bs5 = bs4 := by dsimp only [bs5]; simp [hpq_emp, encodeBytesField]
                                rw [hpq0 hp0]
                                ir_branch hb27_br
                                · ir_blk protoSignalMsgNew_ir_34
                                  rcases Option.eq_none_or_eq_some serializedAddrs with ha | ⟨ab_, ha⟩
                                  · have hbs6_eq4 : bs6 = bs4 := by dsimp only [bs6]; rw [ha, hbs5_eq4]; simp [encodeBytesField]
                                    rw [(ha0 ha).2]
                                    ir_branch hb34_br
                                    · ir_alloca_reclaim (ab 0 + 72#64), 104
                                      rw [← hbs6_eq4, show cap = bs6.length + 8 by pm_omega]
                                      ir_sep_rw [← u32_pair_of_pack (ab 0) counter prevCounter]
                                      exact IRReaches.conseq (by rw [show cap = bs6.length + 8 by pm_omega]; simp only [optAddrBufOwn, ha]; sep_cancel)
                                        (hb39_mac rkPtr ctTmpPtr pqTmpPtr serPtr aBuf vecNoneNicheWord aLen vecNoneNicheWord
                                          (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap) bs6 hbs6_eq
                                          (by pm_omega) (by pm_omega) hrkNe hrkBd hct0 hctNz (fun _ => rfl) (fun h => absurd hp0 h) hserNe (by pm_omega)
                                          (fun _ => rfl) (fun ab2 hs2 => by rw [ha] at hs2; cases hs2)
                                          (by rw [hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.1)
                                          (by rw [hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.1)
                                          (by rw [hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                          (by rw [hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.2.2))
                                    · exfalso; revert hb34_br; decide
                                  · rw [(haSome ab_ ha).2.1]
                                    ir_branch hb34_br
                                    · exfalso; revert hb34_br; decide
                                    · ir_alloca_reclaim (ab 0 + 72#64), 104
                                      rw [← (haSome ab_ ha).2.1, ← hpq0 hp0, ← hbs5_eq4]
                                      exact IRReaches.conseq (by sep_cancel) (hb35_addr ab_ ha)
                                · exfalso; revert hb27_br; decide
                              · obtain ⟨hpqCapEq, hpqNe, hpqBd⟩ := hpqNz hp0
                                have hpq_ne_emp : pqMsg.isEmpty = false := by cases pqMsg <;> simp at hp0 ⊢
                                rw [hpqCapEq]
                                ir_branch hb27_br
                                · exfalso; simp [sm_add_one_ne_zero pqMsg.length (by pm_omega)] at hb27_br
                                · have hbs4_lt : bs4.length < cap := by
                                    have : bs4.length ≤ bs6.length := by dsimp only [bs6, bs5]; simp only [List.length_append]; pm_omega
                                    pm_omega
                                  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 208#64) serPtr cap bs4 (by pm_omega))
                                  ir_pure_left _
                                  ir_blk protoSignalMsgNew_ir_28
                                  ir_branch hb28_br
                                  · exfalso; simp [sm_sub_ne_zero cap bs4.length hcap63.1 hbs4_lt] at hb28_br
                                  · ir_blk protoSignalMsgNew_ir_29
                                    rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by simp [BitVec.ofNat_add]]
                                    ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 208#64) serPtr cap bs4 0x2a#8 (bv_off_bnd hab0_bd (by decide)) (by pm_omega) hcap63.1 hserNe hserBd)
                                    have hf5_eq : encodeBytesField 5 (some pqMsg) =
                                        [0x2a#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg := by
                                      rw [encodeBytesField_eq_spqr rfl]; rfl
                                    have hf5_len : (bs4 ++ [0x2a#8]).length +
                                        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length)).length + pqMsg.length ≤ cap := by
                                      have h5 : bs5.length ≤ bs6.length := by dsimp only [bs6]; simp only [List.length_append]; pm_omega
                                      dsimp only [bs5] at h5; rw [hpq_ne_emp] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
                                      rw [hf5_eq] at h5; simp only [List.length_append] at h5 ⊢; pm_omega
                                    ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 pqMsg.length) (ab 0 + 208#64) serPtr cap (bs4 ++ [0x2a#8])) with _ev5
                                    swap; · exact ⟨rfl, rfl, by pm_omega⟩
                                    set bs4a := (bs4 ++ [0x2a#8]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length)
                                    ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 208#64) serPtr cap pqMsg.length bs4a
                                      (by dsimp only [bs4a]; simp only [List.length_append] at hf5_len ⊢; pm_omega))
                                    ir_pure_left _
                                    ir_steps
                                    have hchk5 := sm_append_bytes_check cap bs4a.length pqMsg.length hcap63.1
                                      (by dsimp only [bs4a]; simp only [List.length_append] at hf5_len ⊢; pm_omega)
                                    ir_branch hb29_br
                                    · exfalso; rw [hchk5] at hb29_br; exact Bool.noConfusion hb29_br
                                    · ir_blk protoSignalMsgNew_ir_30
                                      have hp_nz : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
                                        rw [beq_eq_false_iff_ne]; intro h
                                        have ht := congrArg BitVec.toNat h
                                        rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
                                      ir_branch hb30_br
                                      · exfalso; simp [hp_nz] at hb30_br
                                      · ir_blk protoSignalMsgNew_ir_31
                                        ir_sep_rw [show (if pqMsg.length = 0 then emp else ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) =
                                            (ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length) by simp [hp0]]
                                        have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
                                        ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) pqMsg.length =
                                            ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
                                        ir_call (memcpyUninitSpec .full pqMsg) with _mc5
                                        swap; · exact ⟨by rw [hpq_toNat], by rw [hpq_toNat]; exact bv64_add_bound serPtr bs4a.length pqMsg.length cap hserBd (by dsimp only [bs4a]; simp only [List.length_append] at hf5_len ⊢; pm_omega), by rw [hpq_toNat]; exact hpqBd⟩
                                        ir_pure_left _
                                        ir_steps
                                        rw [show BitVec.ofNat 64 bs4a.length + BitVec.ofNat 64 pqMsg.length =
                                              BitVec.ofNat 64 (bs4a.length + pqMsg.length) by simp [BitVec.ofNat_add]]
                                        ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 208#64) serPtr cap bs4a pqMsg
                                          (bv_off_bnd hab0_bd (by decide)) (by dsimp only [bs4a]; simp only [List.length_append] at hf5_len ⊢; pm_omega)
                                          (by pm_omega) hcap63.1 hserNe hserBd)
                                        have hbs5_app : bs4a ++ pqMsg = bs5 := by
                                          dsimp only [bs4a, bs5]; rw [hpq_ne_emp]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hf5_eq]; simp [List.append_assoc]
                                        rw [hbs5_app, show bs4a.length + pqMsg.length = bs5.length by rw [← List.length_append, hbs5_app]]
                                        ir_blk protoSignalMsgNew_ir_32
                                        rcases Option.eq_none_or_eq_some serializedAddrs with ha | ⟨ab_, ha⟩
                                        · have hbs6_eq5 : bs6 = bs5 := by dsimp only [bs6]; rw [ha]; simp [encodeBytesField]
                                          rw [(ha0 ha).2]
                                          ir_branch hb32_br
                                          · exfalso; revert hb32_br; decide
                                          · ir_alloca_reclaim (ab 0 + 72#64), 104
                                            ir_blk protoSignalMsgNew_ir_33
                                            rw [← hbs6_eq5, show cap = bs6.length + 8 by pm_omega]
                                            ir_sep_rw [← u32_pair_of_pack (ab 0) counter prevCounter]
                                            exact IRReaches.conseq (by rw [show cap = bs6.length + 8 by pm_omega]; simp only [hp0, ↓reduceIte, optAddrBufOwn, ha]; sep_cancel)
                                              (hb39_mac rkPtr ctTmpPtr pqTmpPtr serPtr aBuf vecNoneNicheWord aLen (BitVec.ofNat 64 pqMsg.length)
                                                (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap) bs6 hbs6_eq
                                                (by pm_omega) (by pm_omega) hrkNe hrkBd hct0 hctNz
                                                (fun h => absurd h hp0) (fun _ => ⟨rfl, hpqNe, hpqBd⟩) hserNe (by pm_omega)
                                                (fun _ => rfl) (fun ab2 hs2 => by rw [ha] at hs2; cases hs2)
                                                (by rw [hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.1)
                                                (by rw [hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.1)
                                                (by rw [hpaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                                (by rw [hsaEq]; exact hbudgets.2.2.2.2.2.2.2.2.2.2.2.2.2))
                                        · rw [(haSome ab_ ha).2.1]
                                          ir_branch hb32_br
                                          · ir_alloca_reclaim (ab 0 + 72#64), 104
                                            rw [← (haSome ab_ ha).2.1]
                                            ir_sep_rw [show ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 pqMsg.length) =
                                                ptsToU64 (ab 0 + 64#64) .full pqCapWord by rw [hpqCapEq]]
                                            exact IRReaches.conseq (by simp only [hp0, ↓reduceIte]; sep_cancel) (hb35_addr ab_ ha)
                                          · exfalso; revert hb32_br; decide
                            -- Finish B25 (+ B26 if ct.length ≠ 0) -> hb27_rest
                            ir_blk protoSignalMsgNew_ir_25
                            by_cases hc0 : ct.length = 0
                            · have hct_nil : ct = [] := List.eq_nil_of_length_eq_zero hc0
                              ir_branch hb25_br
                              · have hbs4_app0 : bs3a = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq, hct_nil]; simp [List.append_assoc]
                                rw [hc0, Nat.add_zero, AtomSep.ptsToUninit_zero, hbs4_app0]
                                ir_sep_apply (show (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
                                    ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
                                    ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 bs4.length) ∗
                                    ptsTo serPtr .full bs4 ∗
                                    ptsToUninit (serPtr + BitVec.ofNat 64 bs4.length) (cap - bs4.length)) ⊢
                                    VecU8CapOwn (ab 0 + 208#64) serPtr cap bs4 by
                                  unfold VecU8CapOwn
                                  exact pure_sepConj_intro_left ⟨bv_off_bnd hab0_bd (by decide), by rw [← hbs4_app0]; dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega, by pm_omega, hcap63.1, hserNe, hserBd⟩ Entails.rfl)
                                rw [← hc0]
                                exact IRReaches.conseq (by simp only [hc0, ↓reduceIte]; sep_cancel) hb27_rest
                              · exfalso; simp [hc0] at hb25_br
                            · have hc_nz : (BitVec.ofNat 64 ct.length == 0#64) = false := by
                                rw [beq_eq_false_iff_ne]; intro h
                                have ht := congrArg BitVec.toNat h
                                rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
                              ir_branch hb25_br
                              · exfalso; simp [hc_nz] at hb25_br
                              · ir_blk protoSignalMsgNew_ir_26
                                ir_sep_rw [show (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) =
                                    (ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) by simp [hc0]]
                                have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
                                ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) ct.length =
                                    ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
                                ir_call (memcpyUninitSpec .full ct) with _mc4
                                swap; · exact ⟨by rw [hct_toNat], by rw [hct_toNat]; exact bv64_add_bound serPtr bs3a.length ct.length cap hserBd (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega), by rw [hct_toNat]; exact (hctNz hc0).2⟩
                                ir_pure_left _
                                ir_steps
                                rw [show BitVec.ofNat 64 bs3a.length + BitVec.ofNat 64 ct.length =
                                      BitVec.ofNat 64 (bs3a.length + ct.length) by simp [BitVec.ofNat_add]]
                                ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 208#64) serPtr cap bs3a ct
                                  (bv_off_bnd hab0_bd (by decide)) (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega)
                                  (by pm_omega) hcap63.1 hserNe hserBd)
                                have hbs4_app : bs3a ++ ct = bs4 := by
                                  dsimp only [bs3a, bs4]; rw [hf4_eq]; simp [List.append_assoc]
                                rw [hbs4_app, show bs3a.length + ct.length = bs4.length by rw [← List.length_append, hbs4_app]]
                                exact IRReaches.conseq (by simp only [hc0, ↓reduceIte]; sep_cancel) hb27_rest
        · exfalso; simp [hbit63] at hbit
  -- Stage 0: B0 -> (B1 | B6) -> (B2 -> B3 | B7) -> (B4 -> B5 | B8) -> hb9_wire
  -- Helper: B2 / B7 -> B4 / B5 / B8 -> hb9_wire (shared between B1 and B6 after PublicKey::serialize!)
  have hb_tmp_clones : ∀ (rkPtr addrBufPtr addrCapWord addrLenWord : BitVec 64) (addrSome : Bool),
      (serializedAddrs = none → addrSome = false ∧ addrCapWord = vecNoneNicheWord) →
      (∀ ab_, serializedAddrs = some ab_ → addrSome = true ∧ addrCapWord = 36#64 ∧
        addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64) →
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      (ct.length ≠ 0 → IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 2
        [.i64 (BitVec.ofNat 64 ct.length), .i64 ctPtr, .i64 (BitVec.ofNat 64 pqMsg.length),
         .i64 (counter.zeroExtend 64), .i64 (prevCounter.zeroExtend 64), .i64 srkPtr,
         .i64 33#64, .i64 rkPtr, .i64 sretPtr]
        (ptsToUninit (ab 0) 16 ∗
          ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToU64 (ab 0 + 72#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 80#64) .full addrBufPtr ∗
          ptsToU64 (ab 0 + 88#64) .full addrLenWord ∗ ptsToUninit (ab 0 + 96#64) 192 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
          m.Heap (smNewPaB physAvail addrSome) (smNewSaB slotsAvail addrSome))
        (tailPost := tailGoal)) ∧
      (ct.length = 0 → IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 7
        [.i64 ctPtr, .i64 (BitVec.ofNat 64 pqMsg.length),
         .i64 (counter.zeroExtend 64), .i64 (prevCounter.zeroExtend 64), .i64 srkPtr,
         .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 sretPtr]
        (ptsToUninit (ab 0) 16 ∗
          ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToU64 (ab 0 + 72#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 80#64) .full addrBufPtr ∗
          ptsToU64 (ab 0 + 88#64) .full addrLenWord ∗ ptsToUninit (ab 0 + 96#64) 192 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
          m.Heap (smNewPaB physAvail addrSome) (smNewSaB slotsAvail addrSome))
        (tailPost := tailGoal)) := by
    intro rkPtr addrBufPtr addrCapWord addrLenWord addrSome ha0 haSome hrkNe hrkBd
    have hb_b := sm_new_budgets_ok ct.length pqMsg.length 0 physAvail slotsAvail addrSome (by pm_omega) hphys hslots
    have hb_pq_tmp : ∀ (ctTmpPtr : BitVec 64),
        (ct.length = 0 → ctTmpPtr = 1#64) →
        (ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + ct.length ≤ 2 ^ 64) →
        (pqMsg.length ≠ 0 → IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 4
          [.i64 (BitVec.ofNat 64 pqMsg.length), .i64 (counter.zeroExtend 64), .i64 (prevCounter.zeroExtend 64),
           .i64 srkPtr, .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr,
           .i64 sretPtr, .i64 ctPtr]
          (ptsToUninit (ab 0) 16 ∗
            ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
            ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
            ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 80#64) .full addrBufPtr ∗
            ptsToU64 (ab 0 + 88#64) .full addrLenWord ∗ ptsToUninit (ab 0 + 96#64) 192 ∗
            ptsToUninit sretPtr 120 ∗
            ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
            (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
            optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
            ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
            ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
            IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
            m.Heap (smNewPaC ct.length physAvail addrSome) (smNewSaC ct.length slotsAvail addrSome))
          (tailPost := tailGoal)) ∧
        (pqMsg.length = 0 → IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 8
          [.i64 (counter.zeroExtend 64), .i64 (prevCounter.zeroExtend 64), .i64 srkPtr,
           .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 ctTmpPtr,
           .i64 ctPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 sretPtr, .i64 ctPtr]
          (ptsToUninit (ab 0) 16 ∗
            ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
            ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
            ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
            ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full addrCapWord ∗ ptsToU64 (ab 0 + 80#64) .full addrBufPtr ∗
            ptsToU64 (ab 0 + 88#64) .full addrLenWord ∗ ptsToUninit (ab 0 + 96#64) 192 ∗
            ptsToUninit sretPtr 120 ∗
            ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
            (if ct.length = 0 then emp else ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length) ∗
            optAddrBufOwn m.Block addrBufPtr serializedAddrs ∗
            ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
            ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
            IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
            m.Heap (smNewPaC ct.length physAvail addrSome) (smNewSaC ct.length slotsAvail addrSome))
          (tailPost := tailGoal)) := by
      intro ctTmpPtr hct0 hctNz
      constructor
      · intro hpq_ne
        ir_blk protoSignalMsgNew_ir_4
        ir_call rustNoAllocShimSpec
        ir_steps
        have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
        ir_call (rdlAllocSpec m.Heap m.Block
          (smNewPaC ct.length physAvail addrSome) (smNewSaC ct.length slotsAvail addrSome) m.mallocStackNeed) with pqTmp
        swap; · exact ⟨by rw [hpq_toNat]; pm_omega, by rw [hpq_toNat]; exact hpqMax,
          by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; pm_omega,
          by rw [hpq_toNat]; exact hb_b.2.2.2.2.2.2.1,
          by rw [hpq_toNat]; exact hb_b.2.2.2.2.2.2.2.1⟩
        simp only [hpq_toNat]
        ir_pure_left ⟨hpqTmpNe, _, _, hpqTmpBd⟩
        ir_steps; ir_branch hoom_pq
        · exfalso; simp [hpqTmpNe] at hoom_pq
        · ir_blk protoSignalMsgNew_ir_5
          ir_sep_rw [show ptsToUninit pqTmp pqMsg.length =
              ptsToUninit pqTmp (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
          ir_call (memcpyUninitSpec dqPq pqMsg) with _mc
          ir_steps
          exact IRReaches.conseq (by simp only [hpq_ne, ↓reduceIte]; sep_cancel)
            (hb9_wire rkPtr ctTmpPtr pqTmp addrBufPtr (BitVec.ofNat 64 pqMsg.length)
              addrCapWord addrLenWord addrSome
              (smNewPaC ct.length physAvail addrSome - mallocPhysCost pqMsg.length)
              (smNewSaC ct.length slotsAvail addrSome - mallocSlotsCost pqMsg.length)
              ha0 haSome hrkNe hrkBd hct0 hctNz
              (fun h => absurd h hpq_ne) (fun _ => ⟨rfl, hpqTmpNe, hpqTmpBd⟩)
              (by dsimp only [smNewPaD]; simp [hpq_ne]) (by dsimp only [smNewSaD]; simp [hpq_ne]))
      · intro hpq_0
        ir_blk protoSignalMsgNew_ir_8
        exact IRReaches.conseq (by simp only [hpq_0, ↓reduceIte]; sep_cancel)
          (hb9_wire rkPtr ctTmpPtr ctPtr addrBufPtr vecNoneNicheWord addrCapWord addrLenWord addrSome
            (smNewPaC ct.length physAvail addrSome) (smNewSaC ct.length slotsAvail addrSome)
            ha0 haSome hrkNe hrkBd hct0 hctNz
            (fun _ => rfl) (fun h => absurd hpq_0 h)
            (by dsimp only [smNewPaD]; simp [hpq_0]) (by dsimp only [smNewSaD]; simp [hpq_0]))
    constructor
    · intro hct_ne
      ir_blk protoSignalMsgNew_ir_2
      ir_call rustNoAllocShimSpec
      ir_steps
      have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
      ir_call (rdlAllocSpec m.Heap m.Block
        (smNewPaB physAvail addrSome) (smNewSaB slotsAvail addrSome) m.mallocStackNeed) with ctTmp
      swap; · exact ⟨by rw [hct_toNat]; pm_omega, by rw [hct_toNat]; exact hctMax,
        by decide, by rw [hct_toNat]; change 1 ≤ ct.length; pm_omega,
        by rw [hct_toNat]; exact hb_b.2.2.2.2.1,
        by rw [hct_toNat]; exact hb_b.2.2.2.2.2.1⟩
      simp only [hct_toNat]
      ir_pure_left ⟨hctTmpNe, _, _, hctTmpBd⟩
      ir_steps; ir_branch hoom_ct
      · exfalso; simp [hctTmpNe] at hoom_ct
      · ir_blk protoSignalMsgNew_ir_3
        ir_sep_rw [show ptsToUninit ctTmp ct.length =
            ptsToUninit ctTmp (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
        ir_call (memcpyUninitSpec dqCt ct) with _mc
        ir_steps
        by_cases hp0 : pqMsg.length = 0
        · ir_branch hp_br
          · exact IRReaches.conseq
              (by simp only [hct_ne, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
              ((hb_pq_tmp ctTmp (fun h => absurd h hct_ne) (fun _ => ⟨hctTmpNe, hctTmpBd⟩)).2 hp0)
          · exfalso; simp [hp0] at hp_br
        · have hp_nz : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h
            have ht := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
          ir_branch hp_br
          · exfalso; simp [hp_nz] at hp_br
          · exact IRReaches.conseq
              (by simp only [hct_ne, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
              ((hb_pq_tmp ctTmp (fun h => absurd h hct_ne) (fun _ => ⟨hctTmpNe, hctTmpBd⟩)).1 hp0)
    · intro hct_0
      ir_blk protoSignalMsgNew_ir_7
      by_cases hp0 : pqMsg.length = 0
      · ir_branch hp_br
        · exfalso; simp [hp0] at hp_br
        · exact IRReaches.conseq (by simp only [hct_0, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
            ((hb_pq_tmp 1#64 (fun _ => rfl) (fun h => absurd hct_0 h)).2 hp0)
      · have hp_nz : (BitVec.ofNat 64 pqMsg.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
        ir_branch hp_br
        · exact IRReaches.conseq (by simp only [hct_0, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
            ((hb_pq_tmp 1#64 (fun _ => rfl) (fun h => absurd hct_0 h)).1 hp0)
        · exfalso; simp at hp_br; simp [hp_br] at hp_nz
  -- Entry B0
  ir_alloca_split (ab 0), [16, 8, 8, 16, 4, 4, 8, 8, 24, 192]
  ir_blk protoSignalMsgNew_ir_0
  rw [hw6, hw7, ver_trunc32_zext64]
  -- Helper: B6 (localAddrOptPtr = 0 -> serializedAddrs = none)
  have hb6_run : serializedAddrs = none →
      IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 6
        [.i64 srkPtr, .i64 (BitVec.ofNat 64 ct.length), .i64 ctPtr, .i64 (BitVec.ofNat 64 pqMsg.length),
         .i64 (counter.zeroExtend 64), .i64 (prevCounter.zeroExtend 64), .i64 sretPtr]
        (ptsToUninit (ab 0) 16 ∗
          ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToUninit (ab 0 + 72#64) 24 ∗ ptsToUninit (ab 0 + 96#64) 192 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗ addrOwn ∗ PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap physAvail slotsAvail)
        (tailPost := tailGoal) := by
    intro hnone
    have hb_f := sm_new_budgets_ok ct.length pqMsg.length 0 physAvail slotsAvail false (by pm_omega) hphys hslots
    ir_alloca_split (ab 0 + 72#64), [8, 8, 8]
    ir_materialize_uninit (ab 0 + 80#64), padA, hpadA
    ir_materialize_uninit (ab 0 + 88#64), padB, hpadB
    ir_sep_rw [ptsToU64_of_len8 (ab 0 + 80#64) padA hpadA]
    ir_sep_rw [ptsToU64_of_len8 (ab 0 + 88#64) padB hpadB]
    ir_blk protoSignalMsgNew_ir_6
    ir_call (publicKeySerializeSpec m srkPtr dqSrk srk physAvail slotsAvail) with rkPtr rkLen
    swap; · exact ⟨rfl, hb_f.2.2.1, hb_f.2.2.2.1⟩
    ir_sep_rw [show BoxSliceRegsOwn m.Block rkPtr rkLen srk.serialize =
      (⌜srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧ rkPtr.toNat + srk.serialize.length ≤ 2 ^ 64 ∧
        rkLen = BitVec.ofNat 64 srk.serialize.length⌝ ∗
      (if srk.serialize.length = 0 then emp else ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr srk.serialize.length)) from rfl]
    ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
    have h33 : srk.serialize.length = 33 := by simp [PublicKey.serialize]
    rw [h33] at hrkBd hrkLen ⊢; subst hrkLen; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
    ir_steps
    have haddr_emp : optAddrBufOwn m.Block (word64OfBytesLE padA 0) serializedAddrs = emp := by
      simp [optAddrBufOwn, hnone]
    by_cases hc0 : ct.length = 0
    · ir_branch hb6_ct
      · exfalso; simp [hc0] at hb6_ct
      · exact IRReaches.conseq (by rw [haddr_emp]; dsimp only [smNewPaB, smNewSaB]; sep_cancel)
          ((hb_tmp_clones rkPtr (word64OfBytesLE padA 0) vecNoneNicheWord (word64OfBytesLE padB 0) false
            (fun _ => ⟨rfl, rfl⟩) (fun _ hs => by rw [hnone] at hs; cases hs) hrkNe hrkBd).2 hc0)
    · have hc_nz : (BitVec.ofNat 64 ct.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
      ir_branch hb6_ct
      · exact IRReaches.conseq (by rw [haddr_emp]; dsimp only [smNewPaB, smNewSaB]; sep_cancel)
          ((hb_tmp_clones rkPtr (word64OfBytesLE padA 0) vecNoneNicheWord (word64OfBytesLE padB 0) false
            (fun _ => ⟨rfl, rfl⟩) (fun _ hs => by rw [hnone] at hs; cases hs) hrkNe hrkBd).1 hc0)
      · exfalso; simp at hb6_ct; simp [hb6_ct] at hc_nz
  -- Helper: B1 (localAddrOptPtr ≠ 0 -> call serialize_addresses)
  have hb1_run : ∀ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev →
      (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev ⊢ addrOwn) →
      IRReaches protoSignalMsgNewIR (smNewCallees F m) ab postGoal 1
        [.i64 localAddrOptPtr, .i64 remoteAddrPtr, .i64 srkPtr, .i64 (BitVec.ofNat 64 ct.length),
         .i64 ctPtr, .i64 (BitVec.ofNat 64 pqMsg.length), .i64 (counter.zeroExtend 64),
         .i64 (prevCounter.zeroExtend 64), .i64 sretPtr]
        (ptsToUninit (ab 0) 16 ∗
          ptsToU64 (ab 0 + 16#64) .full localIkPtr ∗ ptsToU64 (ab 0 + 24#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 32#64) .full macKeyPtr ∗ ptsToU64 (ab 0 + 40#64) .full 32#64 ∗
          ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToU32 (ab 0 + 52#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 56#64) .full pqMsgPtr ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToUninit (ab 0 + 72#64) 24 ∗ ptsToUninit (ab 0 + 96#64) 192 ∗
          ptsToUninit sretPtr 120 ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsTo ctPtr dqCt ct ∗ IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗ ptsTo pqMsgPtr dqPq pqMsg ∗ m.Heap physAvail slotsAvail)
        (tailPost := tailGoal) := by
    intro dqL dqR lName rName lDev rDev hser hpackAddr
    have hb_t := sm_new_budgets_ok ct.length pqMsg.length 0 physAvail slotsAvail true (by pm_omega) hphys hslots
    have hb_f := sm_new_budgets_ok ct.length pqMsg.length 0 physAvail slotsAvail false (by pm_omega) hphys hslots
    ir_blk protoSignalMsgNew_ir_1
    ir_call (serializeAddressesSpec m (ab 0 + 72#64) localAddrOptPtr remoteAddrPtr
      dqL dqR lName rName lDev rDev physAvail slotsAvail)
    swap; · exact ⟨rfl, rfl, rfl, bv_off_bnd hab0_bd (by decide), hb_t.1, hb_t.2.1⟩
    ir_sep_apply hpackAddr
    rw [← hser]
    cases ha : serializedAddrs with
    | none =>
      dsimp only [SerializeAddressesPost]
      ir_exists tail16; ir_pure_left ⟨_, htail16⟩
      have ht_sp : ptsTo (ab 0 + 72#64 + 8#64) .full tail16 =
          (ptsToU64 (ab 0 + 80#64) .full (word64OfBytesLE tail16 0) ∗
           ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE tail16 8)) := by
        unfold ptsToU64
        conv_lhs => rw [← List.take_append_drop 8 tail16]
        rw [ptsTo_append (by simp [htail16]), List.length_take_of_le (by pm_omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
          List.drop_zero, show (tail16.drop 8).take 8 = tail16.drop 8 from List.take_of_length_le (by simp [htail16]),
          show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by rw [BitVec.add_assoc]; rfl]
      ir_sep_rw [ht_sp]
      ir_steps
      ir_call (publicKeySerializeSpec m srkPtr dqSrk srk physAvail slotsAvail) with rkPtr rkLen
      swap; · exact ⟨rfl, hb_f.2.2.1, hb_f.2.2.2.1⟩
      ir_sep_rw [show BoxSliceRegsOwn m.Block rkPtr rkLen srk.serialize =
        (⌜srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧ rkPtr.toNat + srk.serialize.length ≤ 2 ^ 64 ∧
          rkLen = BitVec.ofNat 64 srk.serialize.length⌝ ∗
        (if srk.serialize.length = 0 then emp else ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr srk.serialize.length)) from rfl]
      ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
      have h33 : srk.serialize.length = 33 := by simp [PublicKey.serialize]
      rw [h33] at hrkBd hrkLen ⊢; subst hrkLen; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
      ir_steps
      have haddr_emp : optAddrBufOwn m.Block (word64OfBytesLE tail16 0) serializedAddrs = emp := by
        simp [optAddrBufOwn, ha]
      by_cases hc0 : ct.length = 0
      · ir_branch hb1_ct
        · exact IRReaches.conseq (by rw [haddr_emp]; dsimp only [smNewPaB, smNewSaB]; sep_cancel)
            ((hb_tmp_clones rkPtr (word64OfBytesLE tail16 0) vecNoneNicheWord (word64OfBytesLE tail16 8) false
              (fun _ => ⟨rfl, rfl⟩) (fun _ hs => by rw [ha] at hs; cases hs) hrkNe hrkBd).2 hc0)
        · exfalso; simp [hc0] at hb1_ct
      · have hc_nz : (BitVec.ofNat 64 ct.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
        ir_branch hb1_ct
        · exfalso; simp [hc_nz] at hb1_ct
        · exact IRReaches.conseq (by rw [haddr_emp]; dsimp only [smNewPaB, smNewSaB]; sep_cancel)
            ((hb_tmp_clones rkPtr (word64OfBytesLE tail16 0) vecNoneNicheWord (word64OfBytesLE tail16 8) false
              (fun _ => ⟨rfl, rfl⟩) (fun _ hs => by rw [ha] at hs; cases hs) hrkNe hrkBd).1 hc0)
    | some ab_ =>
      dsimp only [SerializeAddressesPost]
      ir_exists addrBufPtr; ir_pure_left ⟨_, hab36, habNe, habBd⟩
      ir_steps
      ir_call (publicKeySerializeSpec m srkPtr dqSrk srk (physAvail - mallocPhysCost 36) (slotsAvail - mallocSlotsCost 36)) with rkPtr rkLen
      swap; · exact ⟨rfl, hb_t.2.2.1, hb_t.2.2.2.1⟩
      ir_sep_rw [show BoxSliceRegsOwn m.Block rkPtr rkLen srk.serialize =
        (⌜srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧ rkPtr.toNat + srk.serialize.length ≤ 2 ^ 64 ∧
          rkLen = BitVec.ofNat 64 srk.serialize.length⌝ ∗
        (if srk.serialize.length = 0 then emp else ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr srk.serialize.length)) from rfl]
      ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
      have h33 : srk.serialize.length = 33 := by simp [PublicKey.serialize]
      rw [h33] at hrkBd hrkLen ⊢; subst hrkLen; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
      ir_sep_rw [show ptsToU64 (ab 0 + 72#64 + 8#64) .full addrBufPtr = ptsToU64 (ab 0 + 80#64) .full addrBufPtr by
        rw [show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl]]
      ir_sep_rw [show ptsToU64 (ab 0 + 72#64 + 16#64) .full 36#64 = ptsToU64 (ab 0 + 88#64) .full 36#64 by
        rw [show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 by rw [BitVec.add_assoc]; rfl]]
      ir_steps
      have haddr_some : optAddrBufOwn m.Block addrBufPtr serializedAddrs =
          (ptsTo addrBufPtr .full ab_ ∗ m.Block addrBufPtr 36) := by simp [optAddrBufOwn, ha]
      by_cases hc0 : ct.length = 0
      · ir_branch hb1_ct
        · exact IRReaches.conseq (by rw [haddr_some]; dsimp only [smNewPaB, smNewSaB]; sep_cancel)
            ((hb_tmp_clones rkPtr addrBufPtr 36#64 36#64 true
              (fun hn => by rw [ha] at hn; cases hn)
              (fun ab2 hs2 => by rw [ha] at hs2; cases hs2; exact ⟨rfl, rfl, habNe, habBd, hab36, rfl⟩)
              hrkNe hrkBd).2 hc0)
        · exfalso; simp [hc0] at hb1_ct
      · have hc_nz : (BitVec.ofNat 64 ct.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
        ir_branch hb1_ct
        · exfalso; simp [hc_nz] at hb1_ct
        · exact IRReaches.conseq (by rw [haddr_some]; dsimp only [smNewPaB, smNewSaB]; sep_cancel)
            ((hb_tmp_clones rkPtr addrBufPtr 36#64 36#64 true
              (fun hn => by rw [ha] at hn; cases hn)
              (fun ab2 hs2 => by rw [ha] at hs2; cases hs2; exact ⟨rfl, rfl, habNe, habBd, hab36, rfl⟩)
              hrkNe hrkBd).1 hc0)
  -- Dispatch B0 branch on ValidOtrAddrOwn
  rcases haddr with ⟨h0, hnone, _⟩ | ⟨hne, dqL, dqR, lName, rName, lDev, rDev, hser, haeq⟩ | haeq
  · ir_branch hb0
    · exact IRReaches.conseq (by sep_cancel) (hb6_run hnone)
    · exfalso; simp [h0] at hb0
  · ir_branch hb0
    · exfalso; simp [hne] at hb0
    · ir_sep_rw [haeq]
      exact IRReaches.conseq (by sep_cancel)
        (hb1_run dqL dqR lName rName lDev rDev hser (Entails.of_eq haeq.symm))
  · by_cases h0 : localAddrOptPtr = 0#64
    · ir_branch hb0
      · have hnone_of : OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs ⊢
            (⌜serializedAddrs = none⌝ ∗ OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs) := by
          unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]
          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
          exact pure_sepConj_elim_left fun hn => pure_sepConj_intro_left hn (AtomSep.pure_intro hn)
        ir_sep_rw [haeq]; ir_sep_apply hnone_of; ir_pure_left hnone; ir_sep_rw [← haeq]
        exact IRReaches.conseq (by sep_cancel) (hb6_run hnone)
      · exfalso; simp [h0] at hb0
    · ir_branch hb0
      · exfalso; simp [h0] at hb0
      · ir_sep_rw [haeq]
        ir_sep_rw [show OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs =
          (∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
            ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev⌝ ∗
            ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
            ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) by
          unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]]
        ir_exists dqL; ir_exists dqR; ir_exists lName; ir_exists rName; ir_exists lDev; ir_exists rDev
        ir_pure_left hser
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
        exact IRReaches.conseq (by sep_cancel) (hb1_run dqL dqR lName rName lDev rDev hser hpack)

/-- `P032`: `SignalMessage::new` satisfies `signalMessageNewCallSpec` (`0-sorry`). -/
theorem signal_message_new_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) :=
  signal_message_new_core_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey _ serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail (Or.inr (Or.inr rfl))
    hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset

/-- Symbol-addressed `P032` `SignalMessage::new` contract at `pl.symAddr signalMessageNewSym` (`0-sorry`). -/
theorem signal_message_new_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
        (OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs)
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) := by
  rw [show pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id from hpl.sym_42]
  exact signal_message_new_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail hpl rt hcore hcrypto hcodecs
    hrt hm hsha256 hmemcpy hmemset

/-- Symbol-addressed `P032` `SignalMessage::new` contract preserving concrete `addrOwn` without
existential forgetting. -/
theorem signal_message_new_valid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
      (localAddrOptPtr ≠ 0#64 ∧ ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
        serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗ ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)) := by
  rw [show pl.symAddr signalMessageNewSym = pl.atomAddr signalMessageNewAtom.id from hpl.sym_42]
  exact signal_message_new_core_atom_ok F m wire prost macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
    srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail (Or.imp id Or.inl haddr)
    hpl rt hcore hcrypto hcodecs hrt hm hsha256 hmemcpy hmemset

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
