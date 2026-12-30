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
public import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.SessionDecode
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
import BugInjection.Proofs.Computational.Tier1a.V5Patch
import GeneratedLean.VDec.BugV5WrongSenderNewDecomp
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `Historical/WrongSenderUks` `SignalMessage::new` Proof (`WrongSenderNew`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`SignalMessage::new` (`wrongSenderNewAtom`) under `Historical/WrongSenderUks`
when `localAddrOptPtr ≠ 0 ∧ serializedAddrs = some bs36 ∧ ct.length ≠ 0 ∧
pqMsg.length ≠ 0`.
-/

public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.WrongSenderNew

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsToUninit_add ptsTo_append ptsTo_uninit_of_full pure_sepConj_intro_left
  sepExists_intro
)
open AtomSep.ABI.V2 (CallSig)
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
  IdentityKey PublicKey ShaCompress SignalMessage computeMac serializeContent
  versionByte
)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (computeMac_length)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (
  addrBytes kindByte serviceIdParse uuidTryParse
)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt ProtocolAddressOwn PublicKeyAt RustVecU8Own
  SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (
  ServiceIdOptOwn serviceIdParseSpec serviceIdParseSym
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  ProtoWireSignalMessageAt ProtoWireSignalMessageHdr WireVecSlot
  optBytesFieldLen optU32FieldLen protoWireSignalMessageEncodedLen varintLen
  wireSignalMessageEncodedLenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (serializeProtocolAddresses)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr mallocSlotsCost_le_32
  signalMessageNewPhysNeed spqrProto_encodeVarint_length vecU8CapOwn_close_copy
  vecU8CapOwn_close_push1 vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (
  wrongSenderNewAtom wrongSenderNewAtomId
)
open GeneratedLean.VDec.BugV5WrongSenderNewDecomp
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-- Mutated `SignalMessage::new` model under `Historical/WrongSenderUks`:
keeps only the 18-byte recipient address (`serializedAddrs.map (·.drop 18)`). -/
@[expose] def wrongSenderSmNew (F : ShaCompress)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  let recipOnly := serializedAddrs.map (·.drop 18)
  (SignalMessage.new F protoSignalCodec ver macKey recipOnly srk counter
    prevCounter ct localIk remoteIk pqMsg, recipOnly)

/-! ## 1. Patched V5 L1/L2 & Callee Environment -/

private def wsCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf (wrongSenderNew_ccEntries ++ [(11, ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false)])

private def wsHints : Arm64AtomHints :=
  let markDead (bs : List Arm64AtomBlockHint) (idx : Nat) : List Arm64AtomBlockHint :=
    match bs[idx]? with
    | some bh => bs.set idx { bh with dead := true }
    | none => bs
  let blks := markDead (markDead wrongSenderNew_hints.blocks 86) 89
  { wrongSenderNew_hints with
    blocks := blks
    syms := []
    callees := wrongSenderNew_hints.callees.map fun (c : Arm64AtomCalleeDesc) =>
      match c.sym with
      | 7 => { c with ccId := 11 }
      | _ => c }

private def wsPatchEncVarBlock (b : V4Block) (pos v0 v1 : Nat) : V4Block :=
  { b with ops := b.ops.set pos (.call 7 11 [v0, v1]) }

private def wsL1 : V4Fn :=
  let bs := wrongSenderNew_l1.blocks
  let patch (bs : List V4Block) (idx pos v0 v1 : Nat) : List V4Block :=
    match bs[idx]? with
    | some b => bs.set idx (wsPatchEncVarBlock b pos v0 v1)
    | none => bs
  let kill (bs : List V4Block) (idx : Nat) : List V4Block :=
    match bs[idx]? with
    | some b => bs.set idx { b with ops := [], term := .unreachable }
    | none => bs
  let bs := patch bs 21 14 2 4
  let bs := patch bs 25 22 0 11
  let bs := patch bs 26 22 4 2
  let bs := patch bs 27 17 6 2
  let bs := patch bs 32 17 6 8
  let bs := patch bs 37 17 6 8
  let bs := kill bs 86
  let bs := kill bs 89
  { wrongSenderNew_l1 with blocks := bs }

private theorem wsL1_atom_ok :
    checkArm64Atom wrongSenderNewAtom wsCcTable wsHints wsL1 = true := by
  decide +kernel

private def wsL2 : V4Fn := raiseFn .erased wsL1 {}

private theorem wsL1_noOpTail :
    ∀ b ∈ wsL1.blocks, ∀ op ∈ b.ops, ∀ c args, op ≠ .call smNewTailDeallocSym c args := by
  have h : wsL1.blocks.all (fun b => b.ops.all fun op =>
      match op with | .call s _ _ => s != smNewTailDeallocSym | _ => true) = true := by decide
  intro b hb op hop c args heq
  subst heq
  have h1 := List.all_eq_true.mp h b hb
  have h2 := List.all_eq_true.mp h1 (.call smNewTailDeallocSym c args) hop
  simp at h2

private theorem wsL1_noTailL1 :
    ∀ i, i ≠ 68 → ∀ b, wsL1.blocks[i]? = some b → ∀ c avs, b.term ≠ .tailCall 10 c avs := by
  have h : (List.range wsL1.blocks.length).all (fun i =>
      i == 68 || match wsL1.blocks[i]? with
        | some b => match b.term with | .tailCall 10 _ _ => false | _ => true
        | none => true) = true := by decide
  intro i hi b hb c avs heq
  have hlt : i < wsL1.blocks.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hb; cases hb
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  simp [hi, hb, heq] at h1

private theorem wsL1_retLenL1 :
    ∀ b ∈ wsL1.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3 := by
  have h : wsL1.blocks.all (fun b =>
      match b.term with | .ret rvs => rvs.length != 3 | _ => true) = true := by decide
  intro b hb rvs heq
  have h1 := List.all_eq_true.mp h b hb
  simp [heq] at h1
  exact h1

private theorem wsL1_tailLenL1 :
    ∀ b ∈ wsL1.blocks, ∀ s c avs,
      b.term = .tailCall s c avs → s = 10 ∧ c = 10 ∧ avs.length = 3 := by
  have h : wsL1.blocks.all (fun b =>
      match b.term with
      | .tailCall s c avs => s == 10 && c == 10 && avs.length == 3
      | _ => true) = true := by decide
  intro b hb s c avs heq
  have h1 := List.all_eq_true.mp h b hb
  simp [heq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem wsL1_noTls : fnUsesTlsBase wsL1 = false := by decide +kernel

private theorem wsL1_pres :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ wrongSenderNew_cc.preservedLocs := by
  intro l hl
  simp only [Arm64Loc.aapcs64Preserved, wrongSenderNew_cc, List.mem_cons,
    List.not_mem_nil, or_false] at hl ⊢
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

private theorem wsL1_tailBlk :
    ∃ b1, wsL1.blocks[68]? = some b1 ∧
      raiseBlock .erased {} (splitTailSymBlock 10 smNewTailDeallocSym b1) =
      splitTailSymBlock 10 smNewTailDeallocSym (raiseBlock .erased {} b1) :=
  ⟨_, rfl, rfl⟩

private def wsSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr serviceIdParseSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr publicKeySerializeSym
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.atomAddr rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  | 6 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 7 => pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  | 8 => pl.atomAddr rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  | 9 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
  | 10 => pl.symAddr rustDeallocSym
  | 11 => pl.atomAddr { unit := "libsignal_protocol", idx := 50 }
  | 13 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 17 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"
  | 18 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
  | _ => 0#64

private def wsStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 1104
  | 1 => 64
  | 2 => m.mallocStackNeed
  | 3 => 64 + m.mallocStackNeed
  | 4 => 64
  | 5 => 64
  | 7 => 64
  | 8 => 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)
  | 10 => m.freeStackNeed
  | _ => 0

private def wsExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  smNewAbiEnvCtx (onExit := onExit) ctx wsCcTable (wsSymAddr pl) (wsStackOf m)

private theorem wsExt_calls_sret2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {abi : AbiSpec} (hStack : abi.stackNeed ≤ 1104)
    (hOk : AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx abi .sysv)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 [rb.x0, rb.x1] ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ postFn rb.x8 [rb.x0, rb.x1]) :
    (wsExt ctx m).calls 0 1 (mkV4SretSpec 1 2 preFn postFn) := by
  refine ⟨ProofLib.Arm64.V4.aapcs64Sret 2, aapcs64SretCallSig 2 1104 .sysv, rfl,
    ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret 2 1104 .sysv (by decide), ?_⟩
  exact AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret (ccId := 1) (nArgs := 2) (stackNeed := 1104)
    hStack hPre hPost hOk (by decide)

private theorem wsL2_entry : wsL2.entry = 0 := (raiseFn_meta .erased wsL1 {}).2.1
private theorem wsL2_allocas : wsL2.allocas = [{ size := 304, align := 16 }] :=
  (raiseFn_meta .erased wsL1 {}).2.2

open ProofLib.Arm64.V4.Bridges

private structure WsCalls (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (F : ShaCompress) (m : MallocngIface onExit pl) : Prop where
  shim : (wsExt ctx m).calls 1 2
    (mkV4GprSpec 2 0 0
      (fun xs => rustNoAllocShimSpec.pre (smNewRegsOfGprs xs))
      (fun xs rs => rustNoAllocShimSpec.post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  alloc : ∀ pa sa, (wsExt ctx m).calls 2 3
    (mkV4GprSpec 3 2 1
      (fun xs => (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed).pre (smNewRegsOfGprs xs))
      (fun xs rs => (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  dealloc : ∀ ptr size pa sa, (wsExt ctx m).calls 10 10
    (mkV4GprSpec 10 3 0
      (fun xs => (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed).pre (smNewRegsOfGprs xs))
      (fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  pkSer : ∀ pkPtr dq pk pa sa, (wsExt ctx m).calls 3 4
    (mkV4GprSpec 4 1 2
      (fun xs => (publicKeySerializeSpec m pkPtr dq pk pa sa).pre (smNewRegsOfGprs xs))
      (fun xs rs => (publicKeySerializeSpec m pkPtr dq pk pa sa).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  sidParse : ∀ sretPtr strPtr dqStr str, (wsExt ctx m).calls 0 1
    (mkV4SretSpec 1 2
      (fun x8 xs => (serviceIdParseSpec sretPtr strPtr dqStr str).pre
        { x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x8 := x8 })
      (fun x8 xs => (serviceIdParseSpec sretPtr strPtr dqStr str).post
        { x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x8 := x8 } default))
  memcpy : ∀ dq srcBs, (wsExt ctx m).calls 4 5
    (mkV4GprSpec 5 3 1
      (fun xs => (memcpyUninitSpec dq srcBs).pre (smNewRegsOfGprs xs))
      (fun xs rs => (memcpyUninitSpec dq srcBs).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  encLen : ∀ ptr dq hdr, (wsExt ctx m).calls 5 6
    (mkV4GprSpec 6 1 1
      (fun xs => (wireSignalMessageEncodedLenSpec ptr dq hdr).pre (smNewRegsOfGprs xs))
      (fun xs rs => (wireSignalMessageEncodedLenSpec ptr dq hdr).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  encVar : ∀ val vecPtr bufPtr cap bs, (wsExt ctx m).calls 7 11
    (mkV4GprSpec 11 2 0
      (fun xs => (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).pre (smNewRegsOfGprs xs))
      (fun xs rs => (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  mac : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
    (wsExt ctx m).calls 8 8
      (mkV4GprSpec 8 7 1
        (fun xs => (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr
          dqS dqR dqK dqM sIk rIk mk msg pa sa).pre (smNewRegsOfGprs xs))
        (fun xs rs => (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr
          dqS dqR dqK dqM sIk rIk mk msg pa sa).post
          (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))

private theorem mkWsCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hpkSer : ∀ pkPtr dq pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dq pk pa sa))
    (hsidParse : ∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx
        (serviceIdParseSpec sretPtr strPtr dqStr str))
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
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    WsCalls onExit pl ctx F m where
  shim := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 1 2 0 0
    rfl (by simp only [rustNoAllocShimSpec, wsStackOf]; omega) hshim
    (fun _ => rfl) (fun _ _ => rfl)).2
  alloc pa sa := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 2 3 2 1
    rfl (by simp only [rdlAllocSpec, wsStackOf]; omega) (halloc pa sa)
    (fun _ => rfl) (fun _ _ => rfl)).2
  dealloc ptr size pa sa := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 10 10 3 0
    rfl (by simp only [freeBlockNoRefundSpec, wsStackOf]; omega) (hdealloc ptr size pa sa)
    (fun _ => rfl) (fun _ _ => rfl)).2
  pkSer pkPtr dq pk pa sa := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 3 4 1 2
    rfl (by simp only [publicKeySerializeSpec, wsStackOf]; omega) (hpkSer pkPtr dq pk pa sa)
    (fun _ => rfl) (fun _ _ => rfl)).2
  sidParse sretPtr strPtr dqStr str :=
    wsExt_calls_sret2 m (by dsimp [serviceIdParseSpec]; omega) (hsidParse sretPtr strPtr dqStr str)
      _ _ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  memcpy dq srcBs := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 4 5 3 1
    rfl (by simp only [memcpyUninitSpec, wsStackOf]; omega) (hmemcpy dq srcBs)
    (fun _ => rfl) (fun _ _ => rfl)).2
  encLen ptr dq hdr := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 5 6 1 1
    rfl (by simp only [wireSignalMessageEncodedLenSpec, wsStackOf]; omega) (hencLen ptr dq hdr)
    (fun _ => rfl) (fun _ _ => rfl)).2
  encVar val vecPtr bufPtr cap bs := (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 7 11 2 0
    rfl (by simp only [prostEncodeVarintCapSpec, wsStackOf]; omega) (hencVar val vecPtr bufPtr cap bs)
    (fun _ => rfl) (fun _ _ => rfl)).2
  mac sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa :=
    (smNewAbiEnvCtx_calls_gpr wsCcTable (wsSymAddr pl) (wsStackOf m) 8 8 7 1
      rfl (by simp only [computeMacSpec, wsStackOf]; omega)
      (hmacOk sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa)
      (fun _ => rfl) (fun _ _ => rfl)).2

local macro "ws_frame" : tactic => `(tactic| (
  sep_cancel
  first | exact Entails.rfl | sep_perm))

local macro "ws_norm_regs" : tactic => `(tactic|
  dsimp only [smNewRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some])

private theorem ws_b0_to_b5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq dqL dqR : Dfrac)
    (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32)
    (ver : BitVec 8) (macKey : BitVec 256)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (rSid : Bool × List.Vector (BitVec 8) 16)
    (cutPost : List Val → SepProp)
    (hlocalNz : localAddrOptPtr ≠ 0#64)
    (hrParse : serviceIdParse uuidTryParse rName = some rSid)
    (hab0_bd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (w6 w7 : BitVec 64) (hw6 : w6.truncate 32 = counter) (hw7 : w7.truncate 32 = prevCounter)
    (hcont : ∀ addrBufPtr : BitVec 64,
      addrBufPtr ≠ 0#64 → addrBufPtr.toNat + 18 ≤ 2 ^ 64 →
      (ptsTo addrBufPtr .full (addrBytes rSid (rDev.truncate 8)) ∗
        m.Block addrBufPtr 18 ∗
        m.Heap (physAvail - mallocPhysCost 18) (slotsAvail - mallocSlotsCost 18) ∗
        (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) ∗
        ptsToU64 (ab 0 + 400#64) .full ctPtr ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 ct.length) ∗
        ptsToU64 (ab 0 + 416#64) .full localIkPtr ∗
        ptsToU64 (ab 0 + 424#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 432#64) .full pqMsgPtr ∗
        ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
        ptsToU64 (ab 0 + 48#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 40#64) .full localIkPtr ∗
        ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
        ptsToU32 (ab 0 + 68#64) .full (ver.zeroExtend 32) ∗
        ptsToU64 (ab 0 + 56#64) .full macKeyPtr ∗
        ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗
        ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 4 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
        ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 216#64) 24 ∗
        (|==> (ptsToUninit (ab 0 + 104#64) 112 ∗ ptsToUninit (ab 0 + 240#64) 48 ∗
          ptsToUninit (ab 0 + 288#64) 16)) ∗
        ptsToUninit sretPtr 120 ∗ ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
        PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
        IdentityKeyAt localIkPtr dqLik localIk ∗ IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
        ptsTo pqMsgPtr dqPq pqMsg) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 5
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
         .int .w64 (counter.zeroExtend 64), .int .w64 srkPtr,
         .int .w64 (prevCounter.zeroExtend 64), .int .w64 addrBufPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 32#64,
         .int .w64 (ab 0 + 304#64), .int .w64 remoteAddrPtr, .int .w64 18#64]) :
    (ptsToU64 (ab 0 + 400#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 416#64) .full localIkPtr ∗
      ptsToU64 (ab 0 + 424#64) .full remoteIkPtr ∗
      ptsToU64 (ab 0 + 432#64) .full pqMsgPtr ∗
      ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToUninit sretPtr 120 ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (ab 0) 304) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
      (fun o _ => onExit o) 0
      [.int .w64 sretPtr, .int .w64 (ver.zeroExtend 64), .int .w64 macKeyPtr,
       .int .w64 32#64, .int .w64 localAddrOptPtr, .int .w64 remoteAddrPtr,
       .int .w64 srkPtr, .int .w64 w6, .int .w64 w7] := by
  ipm enter as [hSp0, hSp8, hSp16, hSp24, hSp32, hSp40, hSret, hMac, [hAddrL, hAddrR], hSrk, hCt, hLik, hRik, hPq, hHeap, hAb0]
  ipm have exists rPad, [pure hrAddr, hRVec, hRDev, hRPad] consuming hAddrR by
    (show ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev = _ from rfl)
  rcases hrAddr with ⟨hrAddrBd, hrPadLen⟩
  ipm have exists rCap, exists rBufPtr, [pure hrVec, hRCap, hRBufPtr, hRLen, hRData] consuming hRVec by
    (show RustVecU8Own m.Block remoteAddrPtr dqR rName = _ from rfl)
  rcases hrVec with ⟨hrVecBd, hrLenLe, hrCap63, hrBufNe, hrBufBd⟩
  have hrLen63 : rName.length < 2 ^ 63 := by omega
  have hrNameNz : rCap ≠ 0 := by
    intro h0; have hrEmpty : rName = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hrEmpty] at hrParse
    have : serviceIdParse uuidTryParse [] = none := by
      simp [serviceIdParse,
        CryptoVerification.LibsignalTripleRatchetRepr.tryParseHyphenated,
        CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word,
        CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength]
    rw [this] at hrParse; cases hrParse
  ipm exit
  simp only [hrNameNz, ↓reduceIte]
  prog_alloca_split (ab 0) into [4, 4, 8, 8, 8, 8, 16, 8, 4, 4, 8, 8, 8, 8, 17, 95, 24, 16, 48]
  -- B0 → B94 → B1
  sm_enter_cut wsL1
  prog_steps_block
  rw [hw6, hw7]
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by simp [hlocalNz]
  -- B1: parse remoteAddr.name via ServiceId::parse_from_service_id_string
  sm_enter_cut wsL1
  prog_steps_block
  apply wpProgOps_call_ext_sret (sretPtr := ab 0 + 104#64) (xs := [rBufPtr, BitVec.ofNat 64 rName.length])
    rfl (hc.sidParse (ab 0 + 104#64) rBufPtr dqR rName) rfl rfl
  · dsimp only [serviceIdParseSpec]
    apply sep_pull_pure_frame ⟨rfl, rfl, rfl, hrLen63, by bv_omega, by omega⟩
    ws_frame
  dsimp only [serviceIdParseSpec]
  rw [hrParse]
  rw [show ServiceIdOptOwn (ab 0 + 104#64) .full (some rSid) =
    (⌜(ab 0 + 104#64).toNat + 17 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0 + 104#64) .full (kindByte rSid.1 :: rSid.2.toList)) from rfl]
  rw [smNew_ptsTo_sid17 (ab 0 + 104#64) .full rSid]
  prog_steps_block
  prog_branch_true by cases rSid.1 <;> decide
  -- B3: alloc 18B addrBufPtr
  have hbud0 := smNew_budgets_ok ct.length pqMsg.length
    (ct.length + pqMsg.length + 144) physAvail slotsAvail
    (mallocPhysCost 18) (mallocSlotsCost 18) smNew_mallocPhys18_le
    (mallocSlotsCost_le_32 18) (by omega) hphys hslots
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr0_auto (xs := []) hc.shim rfl rfl
  · dsimp only [rustNoAllocShimSpec]; ws_frame
  dsimp only [rustNoAllocShimSpec]
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [18#64, 1#64]) (hc.alloc physAvail slotsAvail) rfl rfl
  · dsimp only [rdlAllocSpec, smNewRegsOfGprs, List.getD]
    apply sep_pull_pure_frame ⟨by decide, by decide, by decide, by decide, hbud0.paAddr, hbud0.saAddr⟩
    ws_frame
  intro addrBufPtr
  dsimp only [rdlAllocSpec]; ws_norm_regs
  ipm enter as [[pure hAddrAlloc, hAddrUninit, hAddrBlk, hHeap], hFrame]
  rcases hAddrAlloc with ⟨habNe, _, _, habBd⟩
  ipm exit
  prog_steps_block
  prog_branch_false by simp [habNe]
  -- B4: write 18-byte addrBytes rSid (rDev.truncate 8) into addrBufPtr
  rw [show ptsToUninit addrBufPtr (18#64 : BitVec 64).toNat = ptsToUninit addrBufPtr 18 from rfl]
  prog_alloca_split addrBufPtr into [1, 16, 1]
  rw [smNew_ptsToU32_lowByte (remoteAddrPtr + 24#64) dqR rDev]
  sm_enter_cut wsL1
  prog_steps_block
  rw [← smNew_ptsToU32_lowByte (remoteAddrPtr + 24#64) dqR rDev, smNew_ver_trunc32_zext64]
  rw [show Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE rSid.2.toList 0)) =
      leBytes128 (word128OfBytesLE rSid.2.toList 0) from rfl,
    show Val.encodeLE MemW.w8 (Val.int W.w8 (kindByte rSid.1)) = [kindByte rSid.1] from rfl,
    show Val.encodeLE MemW.w8 (Val.int W.w8 (rDev.truncate 8)) = [rDev.truncate 8] from rfl]
  have hrepackR :
      (ptsToU64 remoteAddrPtr dqR (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (remoteAddrPtr + 8#64) dqR rBufPtr ∗
        ptsToU64 (remoteAddrPtr + 16#64) dqR (BitVec.ofNat 64 rName.length) ∗
        ptsTo rBufPtr dqR rName ∗
        (if dqR = .full then
          ptsToUninit (rBufPtr + BitVec.ofNat 64 rName.length)
            (rCap - rName.length) ∗ m.Block rBufPtr rCap else emp) ∗
        ptsToU32 (remoteAddrPtr + 24#64) dqR rDev ∗
        ptsTo (remoteAddrPtr + 28#64) dqR rPad) ⊢
      ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev := by
    unfold ProtocolAddressOwn
    refine Entails.trans ?_ (sepExists_intro _ rPad)
    refine pure_sepConj_intro_left ⟨hrAddrBd, hrPadLen⟩ ?_
    have hvec : (ptsToU64 remoteAddrPtr dqR (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (remoteAddrPtr + 8#64) dqR rBufPtr ∗
        ptsToU64 (remoteAddrPtr + 16#64) dqR (BitVec.ofNat 64 rName.length) ∗
        ptsTo rBufPtr dqR rName ∗
        (if dqR = .full then
          ptsToUninit (rBufPtr + BitVec.ofNat 64 rName.length)
            (rCap - rName.length) ∗ m.Block rBufPtr rCap else emp)) ⊢
        RustVecU8Own m.Block remoteAddrPtr dqR rName := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ rCap)
      refine Entails.trans ?_ (sepExists_intro _ rBufPtr)
      refine pure_sepConj_intro_left ⟨hrVecBd, hrLenLe, hrCap63, hrBufNe, hrBufBd⟩ ?_
      simp only [hrNameNz, ↓reduceIte]; sep_perm
    sep_rw [hvec]; sep_perm
  have haddr18 : (ptsTo addrBufPtr .full [kindByte rSid.1] ∗
      ptsTo (addrBufPtr + 1#64) .full (leBytes128 (word128OfBytesLE rSid.2.toList 0)) ∗
      ptsTo (addrBufPtr + 17#64) .full [rDev.truncate 8]) =
      ptsTo addrBufPtr .full (addrBytes rSid (rDev.truncate 8)) :=
    smNew_ptsTo_addr18 addrBufPtr rSid (rDev.truncate 8)
  have hreclaim :
      (ptsToU8 (ab 0 + 104#64) .full (kindByte rSid.1) ∗
        ptsToU128 (ab 0 + 104#64 + 1#64) .full (word128OfBytesLE rSid.2.toList 0) ∗
        ptsToUninit (ab 0 + 121#64) 95 ∗
        ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE rSid.2.toList 0)) ∗
        ptsToUninit (ab 0 + 256#64) 48) ⊢
      |==> (ptsToUninit (ab 0 + 104#64) 112 ∗ ptsToUninit (ab 0 + 240#64) 48 ∗
        ptsToUninit (ab 0 + 288#64) 16) := by
    have hsid : (ptsToU8 (ab 0 + 104#64) .full (kindByte rSid.1) ∗
        ptsToU128 (ab 0 + 104#64 + 1#64) .full (word128OfBytesLE rSid.2.toList 0)) ⊢
        |==> ptsToUninit (ab 0 + 104#64) 17 := by
      rw [← smNew_ptsTo_sid17 (ab 0 + 104#64) .full rSid,
        show (17 : Nat) = (kindByte rSid.1 :: rSid.2.toList).length by simp [rSid.2.toList_length]]
      exact ptsTo_uninit_of_full _ _
    have h16 : ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE rSid.2.toList 0)) ⊢
        |==> ptsToUninit (ab 0 + 240#64) 16 :=
      ptsTo_uninit_of_full (ab 0 + 240#64) (leBytes128 (word128OfBytesLE rSid.2.toList 0))
    have hu112 : (ptsToUninit (ab 0 + 104#64) 17 ∗ ptsToUninit (ab 0 + 121#64) 95) =
        ptsToUninit (ab 0 + 104#64) 112 := by
      have h := ptsToUninit_add (addr := ab 0 + 104#64) (m := 17) (n := 95) (by decide)
      rw [show (ab 0 + 104#64) + 17#64 = ab 0 + 121#64 by bv_omega] at h; exact h.symm
    have hu64 : (ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 48) =
        (ptsToUninit (ab 0 + 240#64) 48 ∗ ptsToUninit (ab 0 + 288#64) 16) := by
      have ha := ptsToUninit_add (addr := ab 0 + 240#64) (m := 16) (n := 48) (by decide)
      have hb := ptsToUninit_add (addr := ab 0 + 240#64) (m := 48) (n := 16) (by decide)
      rw [show (ab 0 + 240#64) + 16#64 = ab 0 + 256#64 by bv_omega] at ha
      rw [show (ab 0 + 240#64) + 48#64 = ab 0 + 288#64 by bv_omega] at hb
      exact ha.symm.trans hb
    ipm enter as [hA, hB, h95, h240, h48]
    ipm update h17 consuming [hA, hB] by hsid
    ipm update h16u consuming h240 by h16
    ipm update intro
    ipm have h112 consuming [h17, h95] by hu112
    ipm have [h48', h16'] consuming [h16u, h48] by hu64
    ipm frame!
  have habBd' : addrBufPtr.toNat + 18 ≤ 2 ^ 64 := by simpa using habBd
  refine Entails.trans ?_ (hcont addrBufPtr habNe habBd')
  rw [show (ab 0 + 40#64 + 8#64) = ab 0 + 48#64 by bv_omega,
    show (18#64 : BitVec 64).toNat = 18 from rfl]
  sep_rw [haddr18, hrepackR]
  sep_cancel
  exact Entails.trans (by sep_perm) hreclaim

private theorem wpCall_gpr2_bupd_auto
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc nArgs : Nat}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)} {Pre F : SepProp}
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr2_bupd rfl hExt hArgs hLen hPre hCont

private theorem sep_bupd_pull_frame {Pre P Q F : SepProp}
    (h1 : Pre ⊢ (|==> P) ∗ F) (h2 : P ∗ F ⊢ Q) : Pre ⊢ |==> Q :=
  Entails.trans h1 (Entails.trans
    (Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_intro F)) (AtomSep.bupd_sepConj P F))
    (AtomSep.bupd_mono h2))

private theorem ws_b5_to_b12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (remoteAddrPtr srkPtr ctPtr pqMsgPtr sretPtr addrBufPtr : BitVec 64)
    (dqSrk dqCt dqPq : Dfrac)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (bupdP frameP : SepProp) (cutPost : List Val → SepProp)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hmax63 : MAX_MALLOC_REQ < 2 ^ 58)
    (hbud0 : SmNewBudgets ct.length pqMsg.length (ct.length + pqMsg.length + 144)
      physAvail slotsAvail (mallocPhysCost 18) (mallocSlotsCost 18))
    (hcont : ∀ rkPtr ctTmpPtr pqTmpPtr : BitVec 64,
      rkPtr ≠ 0#64 → rkPtr.toNat + 33 ≤ 2 ^ 64 →
      ctTmpPtr ≠ 0#64 → ctTmpPtr.toNat + ct.length ≤ 2 ^ 64 →
      pqTmpPtr ≠ 0#64 → pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64 →
      (ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
        ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length ∗
        ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length ∗
        m.Heap (physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
            mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
          (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
            mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
        PublicKeyAt srkPtr dqSrk srk ∗
        ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
        ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
        ptsToU64 (ab 0 + 32#64) .full 32#64 ∗
        ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
        ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
        ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
        bupdP ∗ frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 12
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
         .int .w64 (counter.zeroExtend 64), .int .w64 33#64,
         .int .w64 (prevCounter.zeroExtend 64), .int .w64 addrBufPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
         .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr, .int .w64 18#64,
         .int .w64 (BitVec.ofNat 64 pqMsg.length)]) :
    (m.Heap (physAvail - mallocPhysCost 18) (slotsAvail - mallocSlotsCost 18) ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsToUninit (ab 0 + 96#64) 8 ∗
      (|==> bupdP) ∗ frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
      (fun o _ => onExit o) 5
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
       .int .w64 (counter.zeroExtend 64), .int .w64 srkPtr,
       .int .w64 (prevCounter.zeroExtend 64), .int .w64 addrBufPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 32#64,
       .int .w64 (ab 0 + 304#64), .int .w64 remoteAddrPtr, .int .w64 18#64] := by
  have h33 : srk.serialize.length = 33 := smNew_pkSer_len srk
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B5: serialize senderRatchetKey
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr2_bupd_auto (xs := [srkPtr])
    (hc.pkSer srkPtr dqSrk srk (physAvail - mallocPhysCost 18) (slotsAvail - mallocSlotsCost 18)) rfl rfl
  · dsimp only [publicKeySerializeSpec]; ws_norm_regs
    apply sep_pull_pure_bupd_frame ⟨rfl, hbud0.pa33, hbud0.sa33⟩
    apply sep_bupd_pull_frame (P := bupdP)
    · ws_frame
    · ws_frame
  intro rkPtr rkLen
  dsimp only [publicKeySerializeSpec]; ws_norm_regs
  rw [show BoxSliceRegsOwn m.Block rkPtr rkLen srk.serialize =
    (⌜srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
      rkPtr.toNat + srk.serialize.length ≤ 2 ^ 64 ∧
      rkLen = BitVec.ofNat 64 srk.serialize.length⌝ ∗
    (if srk.serialize.length = 0 then emp else
      ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr srk.serialize.length)) from rfl]
  ipm enter as [[hSrk, [pure hBox, hBoxData], hHeap], hFrame]
  rcases hBox with ⟨_, hrkNe, hrkBd, hrkLen⟩
  ipm exit
  rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  prog_steps_block
  prog_branch_false by rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  -- B6 → B7: alloc ctTmpPtr & memcpy
  sm_enter_cut wsL1
  apply wpCall_gpr0_auto (xs := []) hc.shim rfl rfl
  · dsimp only [rustNoAllocShimSpec]; ws_frame
  dsimp only [rustNoAllocShimSpec]
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [BitVec.ofNat 64 ct.length, 1#64])
    (hc.alloc (physAvail - mallocPhysCost 18 - mallocPhysCost 33)
      (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33)) rfl rfl
  · dsimp only [rdlAllocSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
      by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
      by rw [hct_toNat]; exact hbud0.paCt, by rw [hct_toNat]; exact hbud0.saCt⟩
    ws_frame
  intro ctTmpPtr
  dsimp only [rdlAllocSpec]; ws_norm_regs
  simp only [hct_toNat]
  ipm enter as [[pure hCtAlloc, hCtUninit, hCtBlk, hHeap], hFrame]
  rcases hCtAlloc with ⟨hctTmpNe, _, _, hctTmpBd⟩
  ipm exit
  prog_steps_block
  prog_branch_false by simp [hctTmpNe]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit ctTmpPtr ct.length = ptsToUninit ctTmpPtr (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
  apply wpCall_gpr1_auto (xs := [ctTmpPtr, ctPtr, BitVec.ofNat 64 ct.length])
    (hc.memcpy dqCt ct) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hct_toNat], by rw [hct_toNat]; exact hctTmpBd, by rw [hct_toNat]; exact hctNw⟩
    ws_frame
  intro _mcCt
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  prog_steps_block
  prog_branch_false by rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz]
  -- B8 → B9: alloc pqTmpPtr & memcpy
  sm_enter_cut wsL1
  apply wpCall_gpr0_auto (xs := []) hc.shim rfl rfl
  · dsimp only [rustNoAllocShimSpec]; ws_frame
  dsimp only [rustNoAllocShimSpec]
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [BitVec.ofNat 64 pqMsg.length, 1#64])
    (hc.alloc (physAvail - mallocPhysCost 18 - mallocPhysCost 33 - mallocPhysCost ct.length)
      (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 - mallocSlotsCost ct.length)) rfl rfl
  · dsimp only [rdlAllocSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact hpqMax,
      by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
      by rw [hpq_toNat]; simpa [smNewPaC, smNewPaB, hctNz] using hbud0.paPq,
      by rw [hpq_toNat]; simpa [smNewSaC, smNewSaB, hctNz] using hbud0.saPq⟩
    ws_frame
  intro pqTmpPtr
  dsimp only [rdlAllocSpec]; ws_norm_regs
  simp only [hpq_toNat]
  ipm enter as [[pure hPqAlloc, hPqUninit, hPqBlk, hHeap], hFrame]
  rcases hPqAlloc with ⟨hpqTmpNe, _, _, hpqTmpBd⟩
  ipm exit
  prog_steps_block
  prog_branch_false by simp [hpqTmpNe]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit pqTmpPtr pqMsg.length = ptsToUninit pqTmpPtr (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
  apply wpCall_gpr1_auto (xs := [pqTmpPtr, pqMsgPtr, BitVec.ofNat 64 pqMsg.length])
    (hc.memcpy dqPq pqMsg) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hpq_toNat], by rw [hpq_toNat]; exact hpqTmpBd, by rw [hpq_toNat]; exact hpqNw⟩
    ws_frame
  intro _mcPq
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  prog_steps_block
  refine Entails.trans ?_ (hcont rkPtr ctTmpPtr pqTmpPtr hrkNe hrkBd hctTmpNe hctTmpBd hpqTmpNe hpqTmpBd)
  sep_perm

private theorem ws_b12_to_b19 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (ver : BitVec 8) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (frameP : SepProp) (cutPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hlenMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hmax63 : MAX_MALLOC_REQ < 2 ^ 58)
    (hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (hcont :
      let hdr : ProtoWireSignalMessageHdr :=
        { ratchetKey := some ⟨33, rkPtr, 33⟩
          ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
          pqRatchet := some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
          addresses := some ⟨18, addrBufPtr, 18⟩
          counter := some counter, previousCounter := some prevCounter }
      let cap := protoWireSignalMessageEncodedLen hdr + 9
      ∀ serPtr : BitVec 64, serPtr ≠ 0#64 → serPtr.toNat + cap ≤ 2 ^ 64 →
        (VecU8CapOwn (ab 0 + 216#64) serPtr cap [versionByte ver] ∗
          ProtoWireSignalMessageAt (ab 0 + 104#64) .full hdr ∗
          m.Block serPtr cap ∗
          m.Heap (physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
              mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap)
            (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
              mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap) ∗
          ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
          ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
          ptsToU32 (ab 0 + 64#64) .full counter ∗
          ptsToU32 (ab 0 + 68#64) .full (ver.zeroExtend 32) ∗
          ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
          frameP) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
          (fun o _ => onExit o) 19
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
           .int .w64 (BitVec.ofNat 64 cap), .int .w64 33#64,
           .int .w64 serPtr, .int .w64 addrBufPtr,
           .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
           .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr]) :
    (m.Heap (physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
        mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
      (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
        mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
      ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
      ptsToU32 (ab 0 + 68#64) .full (ver.zeroExtend 32) ∗
      ptsToUninit (ab 0 + 4#64) 4 ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 64#64) 4 ∗
      ptsToUninit (ab 0 + 88#64) 8 ∗
      ptsToUninit (ab 0 + 104#64) 112 ∗
      ptsToUninit (ab 0 + 216#64) 24 ∗
      frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
      (fun o _ => onExit o) 12
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
       .int .w64 (counter.zeroExtend 64), .int .w64 33#64,
       .int .w64 (prevCounter.zeroExtend 64), .int .w64 addrBufPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
       .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr, .int .w64 18#64,
       .int .w64 (BitVec.ofNat 64 pqMsg.length)] := by
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
      pqRatchet := some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
      addresses := some ⟨18, addrBufPtr, 18⟩
      counter := some counter, previousCounter := some prevCounter }
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
    smNew_wireLen_le hdr ct.length pqMsg.length rfl rfl
      (by simp [hdr, hpqNz]) (fun s hs => by cases hs; simp)
  set wireLen := protoWireSignalMessageEncodedLen hdr
  set cap := wireLen + 9
  have hcap_le : cap ≤ ct.length + pqMsg.length + 144 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    (mallocPhysCost 18) (mallocSlotsCost 18) smNew_mallocPhys18_le
    (mallocSlotsCost_le_32 18) (by omega) hphys hslots
  prog_alloca_split (ab 0 + 104#64) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4]
  sm_enter_cut wsL1
  prog_steps_block
  have hhdr_at : (ptsTo (ab 0 + 104#64) .full (leBytes64 33#64) ∗
      ptsTo (ab 0 + 104#64 + 8#64) .full (leBytes64 rkPtr) ∗
      ptsTo (ab 0 + 104#64 + 16#64) .full (leBytes64 33#64) ∗
      ptsTo (ab 0 + 104#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 ct.length)) ∗
      ptsTo (ab 0 + 136#64) .full (leBytes64 ctTmpPtr) ∗
      ptsTo (ab 0 + 136#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 ct.length)) ∗
      ptsTo (ab 0 + 152#64) .full (leBytes64 (BitVec.ofNat 64 pqMsg.length)) ∗
      ptsTo (ab 0 + 152#64 + 8#64) .full (leBytes64 pqTmpPtr) ∗
      ptsTo (ab 0 + 168#64) .full (leBytes64 (BitVec.ofNat 64 pqMsg.length)) ∗
      ptsTo (ab 0 + 168#64 + 8#64) .full (leBytes64 18#64) ∗
      ptsTo (ab 0 + 184#64) .full (leBytes64 addrBufPtr) ∗
      ptsTo (ab 0 + 184#64 + 8#64) .full (leBytes64 18#64) ∗
      ptsTo (ab 0 + 200#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 200#64 + 4#64) .full (leBytes32 counter) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 208#64 + 4#64) .full (leBytes32 prevCounter)) ⊢
      ProtoWireSignalMessageAt (ab 0 + 104#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    have h1 := smNew_pack_optSlot_some (ab 0 + 104#64) rkPtr 33 (by bv_omega) (by decide)
    have h2 := smNew_pack_optSlot_some (ab 0 + 104#64 + 0x18#64) ctTmpPtr ct.length
      (by bv_omega) (by omega)
    have h3 := smNew_pack_optSlot_some (ab 0 + 104#64 + 0x30#64) pqTmpPtr pqMsg.length
      (by bv_omega) (by omega)
    have h4 := smNew_pack_optSlot_some (ab 0 + 104#64 + 0x48#64) addrBufPtr 18
      (by bv_omega) (by decide)
    have h5 := smNew_pack_optU32 (ab 0 + 104#64 + 0x60#64) counter (by bv_omega)
    have h6 := smNew_pack_optU32 (ab 0 + 104#64 + 0x68#64) prevCounter (by bv_omega)
    have hp5 := smNew_u32_pair_of_pack (ab 0 + 200#64) 1#32 counter
    have hp6 := smNew_u32_pair_of_pack (ab 0 + 208#64) 1#32 prevCounter
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hdr] at h1 h2 h3 h4 h5 h6 hp5 hp6 ⊢
    rw [show ab 0 + 136#64 = ab 0 + 128#64 + 8#64 by bv_omega,
        show ab 0 + 144#64 = ab 0 + 128#64 + 16#64 by bv_omega,
        show ab 0 + 160#64 = ab 0 + 152#64 + 8#64 by bv_omega,
        show ab 0 + 176#64 = ab 0 + 168#64 + 8#64 by bv_omega,
        show ab 0 + 192#64 = ab 0 + 184#64 + 8#64 by bv_omega] at *
    sep_rw [← hp5, ← hp6]
    sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
  apply wpCall_gpr1_auto (xs := [ab 0 + 104#64]) (hc.encLen (ab 0 + 104#64) .full hdr) rfl rfl
  · dsimp only [wireSignalMessageEncodedLenSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, by omega⟩
    sep_rw [hhdr_at]
    ws_frame
  intro encLen1
  dsimp only [wireSignalMessageEncodedLenSpec]; ws_norm_regs
  ipm enter as [[pure henc1, hHdr], hFrame]
  subst henc1
  ipm exit
  prog_steps_block
  -- B93 → B13 → B14 → B17 → B18
  have hwire63 : wireLen + 9 < 2 ^ 63 := hcap63
  prog_branch_false by
    change BitVec.uaddOverflow (BitVec.ofNat 64 wireLen) 1#64 = false
    rw [BitVec.uaddOverflow]; simp; omega
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by
    dsimp only [evalOvfPred, evalCmpPred]
    simp [BitVec.ult]; omega
  sm_enter_cut wsL1
  prog_steps_block
  have hcap_eq : BitVec.ofNat 64 wireLen + 9#64 = BitVec.ofNat 64 cap := by
    rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]
  rw [hcap_eq]
  prog_branch_true by
    have h63 := smNew_ofNat64_bit63_false hcap63
    generalize BitVec.ofNat 64 cap = x at h63 ⊢
    clear * - h63; bv_solve
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr0_auto (xs := []) hc.shim rfl rfl
  · dsimp only [rustNoAllocShimSpec]; ws_frame
  dsimp only [rustNoAllocShimSpec]
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [BitVec.ofNat 64 cap, 1#64])
    (hc.alloc (physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
        mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
      (slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
        mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length)) rfl rfl
  · dsimp only [rdlAllocSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
      by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
      by rw [hcap_toNat]; simpa [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paCap,
      by rw [hcap_toNat]; simpa [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saCap⟩
    ws_frame
  intro serPtr
  dsimp only [rdlAllocSpec]; ws_norm_regs
  simp only [hcap_toNat]
  ipm enter as [[pure hSerAlloc, hSerUninit, hSerBlk, hHeap], hFrame]
  rcases hSerAlloc with ⟨hserNe, _, _, hserBd⟩
  ipm exit
  prog_steps_block
  prog_branch_false by simp [hserNe]
  -- B18: init VecU8CapOwn at ab 0 + 216
  prog_alloca_split (ab 0 + 216#64) into [8, 8, 8]
  have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by omega)
  rw [show 1 + (cap - 1) = cap by omega] at hser_sp1
  rw [hser_sp1]
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [ab 0 + 104#64]) (hc.encLen (ab 0 + 104#64) .full hdr) rfl rfl
  · dsimp only [wireSignalMessageEncodedLenSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, by omega⟩
    ws_frame
  intro encLen2
  dsimp only [wireSignalMessageEncodedLenSpec]; ws_norm_regs
  ipm enter as [[pure henc2, hHdr], hFrame]
  subst henc2
  ipm exit
  prog_steps_block
  prog_branch_false by
    rw [BitVec.ult]; simp [BitVec.toNat_ofNat]
    change wireLen % 18446744073709551616 ≤ 9223372036854775806; omega
  have hvb : ptsTo serPtr .full
      (Val.encodeLE MemW.w8 (Val.int W.w8 (BitVec.truncate 8 (4#32 ||| BitVec.zeroExtend 32 ver <<< 4)))) =
      ptsToU8 serPtr .full (versionByte ver) := by
    rw [smNew_versionByte_eq ver]; rfl
  have hvec0 := smNew_init_vec0 (ab 0 + 216#64) serPtr cap ver
    (by bv_omega) (by omega) hcap63 hserNe hserBd
  refine Entails.trans ?_ (hcont serPtr hserNe hserBd)
  rw [hvb]
  sep_rw [hvec0]
  sep_perm

private theorem vecU8CapOwn_open_push1' (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) := by
  refine Entails.trans (vecU8CapOwn_open_push1 vecPtr bufPtr cap bs hle) ?_
  ipm enter as [pure _, h]
  ipm exit
  sep_perm

private theorem vecU8CapOwn_open_copy' (vecPtr bufPtr : BitVec 64) (cap n : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) := by
  refine Entails.trans (vecU8CapOwn_open_copy vecPtr bufPtr cap n bs hle) ?_
  ipm enter as [pure _, h]
  ipm exit
  sep_perm

private theorem ws_b19_to_b30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (wireLen cap : Nat)
    (frameP : SepProp) (cutPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0)
    (hcapEq : cap = wireLen + 9) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hctTmpBd : ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length) + 20)
    (hcont : ∀ bs4 : List (BitVec 8),
      bs4 = [versionByte ver] ++ encodeBytesField 1 srk.serialize ++
        encodeUint32Field 2 counter ++ encodeUint32Field 3 prevCounter ++
        encodeBytesField 4 ct →
      bs4.length = 39 + varintLen (counter.zeroExtend 64) +
        varintLen (prevCounter.zeroExtend 64) +
        varintLen (BitVec.ofNat 64 ct.length) + ct.length →
      (VecU8CapOwn (ab 0 + 216#64) serPtr cap bs4 ∗
        ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
        ptsToU64 (ab 0 + 16#64) .full addrBufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
        ptsToU32 (ab 0 + 64#64) .full counter ∗
        ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
        ptsTo rkPtr .full srk.serialize ∗
        ptsTo ctTmpPtr .full ct ∗
        frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 30
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
         .int .w64 33#64, .int .w64 (BitVec.ofNat 64 bs4.length),
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
         .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr, .int .w64 18#64]) :
    (VecU8CapOwn (ab 0 + 216#64) serPtr cap [versionByte ver] ∗
      ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗
      ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
      ptsToU32 (ab 0 + 64#64) .full counter ∗
      ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
      ptsTo rkPtr .full srk.serialize ∗
      ptsTo ctTmpPtr .full ct ∗
      frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
      (fun o _ => onExit o) 19
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 33#64,
       .int .w64 serPtr, .int .w64 addrBufPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
       .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr] := by
  have h33 : srk.serialize.length = 33 := smNew_pkSer_len srk
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv216 : (ab 0 + 216#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hcapPos : 0 < cap := by omega
  have hvc := spqrProto_encodeVarint_length (counter.zeroExtend 64)
  have hvpc := spqrProto_encodeVarint_length (prevCounter.zeroExtend 64)
  have hvct := spqrProto_encodeVarint_length (BitVec.ofNat 64 ct.length)
  -- B19 → B23: field 1 ratchetKey
  have hbs0 : [versionByte ver].length = 1 := rfl
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by rw [smNew_sub_ne_zero cap 1 hcap63 (by omega)]
  sep_rw [vecU8CapOwn_open_push1' (ab 0 + 216#64) serPtr cap [versionByte ver] (by omega)]
  sm_enter_cut wsL1
  prog_steps_block
  -- B21
  sm_enter_cut wsL1
  prog_steps_block
  have hc1 := vecU8CapOwn_close_push1 (ab 0 + 216#64) serPtr cap [versionByte ver] 0x0a#8
    hv216 (by omega) hcap63 hserNe hserBd
  apply wpCall_gpr0_auto (xs := [33#64, ab 0 + 216#64])
    (hc.encVar 33#64 (ab 0 + 216#64) serPtr cap ([versionByte ver] ++ [0x0a#8])) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, by simp [smNew_encVar33_len]; omega⟩
    sep_rw [hc1]
    ws_frame
  dsimp only [prostEncodeVarintCapSpec]
  set bs1a := [versionByte ver] ++ [0x0a#8] ++ encodeVarint 33#64
  have hbs1a_len : bs1a.length = 3 := by simp [bs1a, smNew_encVar33_len]
  sep_rw [vecU8CapOwn_open_copy' (ab 0 + 216#64) serPtr cap 33 bs1a (by omega)]
  prog_steps_block
  prog_branch_false by
    exact smNew_bv64_ugt_append_false cap bs1a.length 33 hcap63 (by omega)
  -- B22 → B23
  sm_enter_cut wsL1
  prog_steps_block
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs1a.length) 33 =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs1a.length) (33#64 : BitVec 64).toNat from rfl]
  apply wpCall_gpr1_auto (xs := [serPtr + BitVec.ofNat 64 bs1a.length, rkPtr, 33#64])
    (hc.memcpy .full srk.serialize) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [h33]; rfl,
      smNew_bv64_add_bound serPtr bs1a.length 33 cap hserBd (by omega), hrkBd⟩
    ws_frame
  intro _mc1
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  prog_steps_block
  set bs1 := bs1a ++ srk.serialize
  have hbs1_len : bs1.length = 36 := by simp [bs1, hbs1a_len, h33]
  have hcl1 := vecU8CapOwn_close_copy (ab 0 + 216#64) serPtr cap bs1a srk.serialize
    hv216 (by omega) hcapPos hcap63 hserNe hserBd
  rw [show (36#64 : BitVec 64) =
      BitVec.ofNat 64 (bs1a.length + srk.serialize.length) by rw [hbs1a_len, h33],
    show bs1a.length + 33 = bs1a.length + srk.serialize.length by rw [h33]]
  sep_rw [hcl1]
  have hbs1_sum : bs1a.length + srk.serialize.length = bs1.length := (List.length_append ..).symm
  rw [hbs1_sum]
  -- B24 → B25: field 2 counter
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by exact smNew_sub_ne_zero cap bs1.length hcap63 (by omega)
  sep_rw [vecU8CapOwn_open_push1' (ab 0 + 216#64) serPtr cap bs1 (by omega)]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1.length + 1) by bv_omega]
  have hc2 := vecU8CapOwn_close_push1 (ab 0 + 216#64) serPtr cap bs1 0x10#8
    hv216 (by omega) hcap63 hserNe hserBd
  apply wpCall_gpr0_auto (xs := [counter.zeroExtend 64, ab 0 + 216#64])
    (hc.encVar (counter.zeroExtend 64) (ab 0 + 216#64) serPtr cap (bs1 ++ [0x10#8])) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvc]; omega⟩
    sep_rw [hc2]
    ws_frame
  dsimp only [prostEncodeVarintCapSpec]
  set bs2 := bs1 ++ [0x10#8] ++ encodeVarint (counter.zeroExtend 64)
  have hbs2_len : bs2.length = 37 + varintLen (counter.zeroExtend 64) := by
    simp only [bs2, List.length_append, List.length_singleton, hbs1_len, hvc]
  sep_rw [vecU8CapOwn_open_push1' (ab 0 + 216#64) serPtr cap bs2 (by omega)]
  prog_steps_block
  prog_branch_false by rw [smNew_sub_ne_zero cap bs2.length hcap63 (by omega)]
  -- B26: field 3 prevCounter
  sm_enter_cut wsL1
  prog_steps_block
  rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by bv_omega]
  have hc3 := vecU8CapOwn_close_push1 (ab 0 + 216#64) serPtr cap bs2 0x18#8
    hv216 (by omega) hcap63 hserNe hserBd
  apply wpCall_gpr0_auto (xs := [prevCounter.zeroExtend 64, ab 0 + 216#64])
    (hc.encVar (prevCounter.zeroExtend 64) (ab 0 + 216#64) serPtr cap (bs2 ++ [0x18#8])) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvpc]; omega⟩
    sep_rw [hc3]
    ws_frame
  dsimp only [prostEncodeVarintCapSpec]
  set bs3 := bs2 ++ [0x18#8] ++ encodeVarint (prevCounter.zeroExtend 64)
  have hbs3_len : bs3.length = 38 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) := by
    simp only [bs3, List.length_append, List.length_singleton, hbs2_len, hvpc]; omega
  sep_rw [vecU8CapOwn_open_push1' (ab 0 + 216#64) serPtr cap bs3 (by omega)]
  prog_steps_block
  prog_branch_false by rw [smNew_sub_ne_zero cap bs3.length hcap63 (by omega)]
  -- B27 → B29: field 4 ciphertext
  sm_enter_cut wsL1
  prog_steps_block
  rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by bv_omega]
  have hc4 := vecU8CapOwn_close_push1 (ab 0 + 216#64) serPtr cap bs3 0x22#8
    hv216 (by omega) hcap63 hserNe hserBd
  apply wpCall_gpr0_auto (xs := [BitVec.ofNat 64 ct.length, ab 0 + 216#64])
    (hc.encVar (BitVec.ofNat 64 ct.length) (ab 0 + 216#64) serPtr cap (bs3 ++ [0x22#8])) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvct]; omega⟩
    sep_rw [hc4]
    ws_frame
  dsimp only [prostEncodeVarintCapSpec]
  set bs4a := bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ct.length)
  have hbs4a_len : bs4a.length = 39 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) + varintLen (BitVec.ofNat 64 ct.length) := by
    simp only [bs4a, List.length_append, List.length_singleton, hbs3_len, hvct]; omega
  sep_rw [vecU8CapOwn_open_copy' (ab 0 + 216#64) serPtr cap ct.length bs4a (by omega)]
  prog_steps_block
  prog_branch_false by
    exact smNew_bv64_ugt_append_false cap bs4a.length ct.length hcap63 (by omega)
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) ct.length =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) (BitVec.ofNat 64 ct.length).toNat by
    rw [hct_toNat]]
  apply wpCall_gpr1_auto (xs := [serPtr + BitVec.ofNat 64 bs4a.length, ctTmpPtr, BitVec.ofNat 64 ct.length])
    (hc.memcpy .full ct) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hct_toNat],
      by rw [hct_toNat]; exact smNew_bv64_add_bound serPtr bs4a.length ct.length cap hserBd (by omega),
      by rw [hct_toNat]; exact hctTmpBd⟩
    ws_frame
  intro _mc4
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  prog_steps_block
  set bs4 := bs4a ++ ct
  have hbs4_len : bs4.length = bs4a.length + ct.length := List.length_append ..
  have hcl4 := vecU8CapOwn_close_copy (ab 0 + 216#64) serPtr cap bs4a ct
    hv216 (by omega) hcapPos hcap63 hserNe hserBd
  rw [show BitVec.ofNat 64 bs4a.length + BitVec.ofNat 64 ct.length =
      BitVec.ofNat 64 (bs4a.length + ct.length) by bv_omega]
  sep_rw [hcl4]
  rw [hbs4_len.symm]
  have hbs4_eq : bs4 = [versionByte ver] ++ encodeBytesField 1 srk.serialize ++
      encodeUint32Field 2 counter ++ encodeUint32Field 3 prevCounter ++
      encodeBytesField 4 ct := by
    have h1 : bs1 = [versionByte ver] ++ encodeBytesField 1 srk.serialize := by
      dsimp only [bs1, bs1a]
      rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) (by decide), h33]
      simp only [List.append_assoc]
    have h2 : bs2 = bs1 ++ encodeUint32Field 2 counter := by
      dsimp only [bs2]
      rw [encodeUint32Field_eq_spqr (tag := 2) (tagByte := 0x10#8) (by decide)]
      simp only [List.append_assoc]
    have h3 : bs3 = bs2 ++ encodeUint32Field 3 prevCounter := by
      dsimp only [bs3]
      rw [encodeUint32Field_eq_spqr (tag := 3) (tagByte := 0x18#8) (by decide)]
      simp only [List.append_assoc]
    have h4 : bs4 = bs3 ++ encodeBytesField 4 ct := by
      dsimp only [bs4, bs4a]
      rw [encodeBytesField_eq_spqr (tag := 4) (tagByte := 0x22#8) (by decide)]
      simp only [List.append_assoc]
    rw [h4, h3, h2, h1]
  have hbs4_len' : bs4.length = 39 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) +
      varintLen (BitVec.ofNat 64 ct.length) + ct.length := by omega
  refine Entails.trans ?_ (hcont bs4 hbs4_eq hbs4_len')
  ipm enter as [h1, h2, pure _, h3, h4, h5, h6, h7, h8, h9]
  ipm exit
  sep_perm

private theorem ws_b30_to_b41 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (sretPtr addrBufPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg recip18 bs4 : List (BitVec 8)) (wireLen cap : Nat)
    (frameP : SepProp) (cutPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hpqNz : pqMsg.length ≠ 0)
    (hrecip18_len : recip18.length = 18)
    (hcapEq : cap = wireLen + 9) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hpqTmpBd : pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length) + 20)
    (hbs4_eq : bs4 = [versionByte ver] ++ encodeBytesField 1 srk.serialize ++
      encodeUint32Field 2 counter ++ encodeUint32Field 3 prevCounter ++
      encodeBytesField 4 ct)
    (hbs4_len : bs4.length = 39 + varintLen (counter.zeroExtend 64) +
      varintLen (prevCounter.zeroExtend 64) +
      varintLen (BitVec.ofNat 64 ct.length) + ct.length)
    (hcont : ∀ content : List (BitVec 8),
      content = serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg (some recip18) →
      content.length = 1 + wireLen →
      (ptsTo serPtr .full content ∗
        ptsTo addrBufPtr .full recip18 ∗
        ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 216#64 + 8#64) .full serPtr ∗
        ptsToU64 (ab 0 + 216#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (cap - content.length) ∗
        ptsTo pqTmpPtr .full pqMsg ∗
        ptsToU64 (ab 0 + 16#64) .full addrBufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
        ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 41
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
         .int .w64 33#64, .int .w64 serPtr,
         .int .w64 (BitVec.ofNat 64 content.length),
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
         .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr]) :
    (VecU8CapOwn (ab 0 + 216#64) serPtr cap bs4 ∗
      ptsTo pqTmpPtr .full pqMsg ∗
      ptsTo addrBufPtr .full recip18 ∗
      ptsToU64 (ab 0 + 16#64) .full addrBufPtr ∗
      ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
      (fun o _ => onExit o) 30
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
       .int .w64 33#64, .int .w64 (BitVec.ofNat 64 bs4.length),
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
       .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr, .int .w64 18#64] := by
  have hpqEmpty : pqMsg.isEmpty = false := by
    cases pqMsg with | nil => exact absurd rfl hpqNz | cons _ _ => rfl
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv216 : (ab 0 + 216#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hcapPos : 0 < cap := by omega
  have hvpq := spqrProto_encodeVarint_length (BitVec.ofNat 64 pqMsg.length)
  -- B30 → B34: field 5 pqRatchet
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by exact smNew_add_one_ne_zero pqMsg.length (by omega)
  sep_rw [vecU8CapOwn_open_push1' (ab 0 + 216#64) serPtr cap bs4 (by omega)]
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by exact smNew_sub_ne_zero cap bs4.length hcap63 (by omega)
  sm_enter_cut wsL1
  prog_steps_block
  rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by bv_omega]
  have hc5 := vecU8CapOwn_close_push1 (ab 0 + 216#64) serPtr cap bs4 0x2a#8
    hv216 (by omega) hcap63 hserNe hserBd
  apply wpCall_gpr0_auto (xs := [BitVec.ofNat 64 pqMsg.length, ab 0 + 216#64])
    (hc.encVar (BitVec.ofNat 64 pqMsg.length) (ab 0 + 216#64) serPtr cap (bs4 ++ [0x2a#8])) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, hvpq]; omega⟩
    sep_rw [hc5]
    ws_frame
  dsimp only [prostEncodeVarintCapSpec]
  set bs5a := bs4 ++ [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqMsg.length)
  have hbs5a_len : bs5a.length + pqMsg.length + 20 = 1 + wireLen := by
    simp only [bs5a, List.length_append, List.length_singleton, hvpq]; omega
  sep_rw [vecU8CapOwn_open_copy' (ab 0 + 216#64) serPtr cap pqMsg.length bs5a (by omega)]
  prog_steps_block
  prog_branch_false by
    exact smNew_bv64_ugt_append_false cap bs5a.length pqMsg.length hcap63 (by omega)
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs5a.length) pqMsg.length =
    ptsToUninit (serPtr + BitVec.ofNat 64 bs5a.length) (BitVec.ofNat 64 pqMsg.length).toNat by
    rw [hpq_toNat]]
  apply wpCall_gpr1_auto (xs := [serPtr + BitVec.ofNat 64 bs5a.length, pqTmpPtr, BitVec.ofNat 64 pqMsg.length])
    (hc.memcpy .full pqMsg) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hpq_toNat],
      by rw [hpq_toNat]; exact smNew_bv64_add_bound serPtr bs5a.length pqMsg.length cap hserBd (by omega),
      by rw [hpq_toNat]; exact hpqTmpBd⟩
    ws_frame
  intro _mc5
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  prog_steps_block
  set bs5 := bs5a ++ pqMsg
  have hbs5_len : bs5.length = bs5a.length + pqMsg.length := List.length_append ..
  have hcl5 := vecU8CapOwn_close_copy (ab 0 + 216#64) serPtr cap bs5a pqMsg
    hv216 (by omega) hcapPos hcap63 hserNe hserBd
  rw [show BitVec.ofNat 64 bs5a.length + BitVec.ofNat 64 pqMsg.length =
      BitVec.ofNat 64 (bs5a.length + pqMsg.length) by bv_omega]
  sep_rw [hcl5]
  rw [hbs5_len.symm]
  -- B35 → B39: field 6 addresses (18B)
  sm_enter_cut wsL1
  prog_steps_block
  sep_rw [vecU8CapOwn_open_push1' (ab 0 + 216#64) serPtr cap bs5 (by omega)]
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by exact smNew_sub_ne_zero cap bs5.length hcap63 (by omega)
  sm_enter_cut wsL1
  prog_steps_block
  rw [show BitVec.ofNat 64 bs5.length + 1#64 = BitVec.ofNat 64 (bs5.length + 1) by bv_omega]
  have hc6 := vecU8CapOwn_close_push1 (ab 0 + 216#64) serPtr cap bs5 0x32#8
    hv216 (by omega) hcap63 hserNe hserBd
  apply wpCall_gpr0_auto (xs := [18#64, ab 0 + 216#64])
    (hc.encVar 18#64 (ab 0 + 216#64) serPtr cap (bs5 ++ [0x32#8])) rfl rfl
  · dsimp only [prostEncodeVarintCapSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, by simp [smNew_encVar18_len]; omega⟩
    sep_rw [hc6]
    ws_frame
  dsimp only [prostEncodeVarintCapSpec]
  set bs6a := bs5 ++ [0x32#8] ++ encodeVarint 18#64
  have hbs6a_len : bs6a.length + 18 = 1 + wireLen := by
    simp [bs6a, smNew_encVar18_len]; omega
  sep_rw [vecU8CapOwn_open_copy' (ab 0 + 216#64) serPtr cap 18 bs6a (by omega)]
  prog_steps_block
  prog_branch_false by
    rw [smNew_bv64_sub_ofNat cap bs6a.length hcap63 (by omega), BitVec.ule]
    simp [BitVec.toNat_ofNat]; omega
  sm_enter_cut wsL1
  prog_steps_block
  prog_alloca_split (serPtr + BitVec.ofNat 64 bs6a.length) into [16, 2]
  sep_rw [smNew_ptsTo_split18_Q_H addrBufPtr .full recip18 hrecip18_len]
  sm_enter_cut wsL1
  prog_steps_block
  set content := bs6a ++ recip18
  have hcontent_eq : content = serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg (some recip18) := by
    have h5 : bs5 = bs4 ++ encodeBytesField 5 pqMsg := by
      dsimp only [bs5, bs5a]
      rw [encodeBytesField_eq_spqr (tag := 5) (tagByte := 0x2a#8) (by decide)]
      simp only [List.append_assoc]
    have h6 : content = bs5 ++ encodeBytesField 6 recip18 := by
      dsimp only [content, bs6a]
      rw [encodeBytesField_eq_spqr (tag := 6) (tagByte := 0x32#8) (by decide), hrecip18_len]
      simp only [List.append_assoc]
    rw [h6, h5, hbs4_eq]
    unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
    simp only [hpqEmpty, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc]
  have hclen : content.length = 1 + wireLen := by
    simp only [content, List.length_append, hrecip18_len]; omega
  have hlen18 : BitVec.ofNat 64 bs6a.length + 18#64 = BitVec.ofNat 64 content.length := by
    rw [show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hnat18 : bs6a.length + 18 = content.length := by omega
  have hsub18 : ptsToUninit (serPtr + BitVec.ofNat 64 (bs6a.length + 18)) (cap - (bs6a.length + 18)) =
      ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (cap - content.length) := by
    rw [hnat18]
  rw [hlen18]
  refine Entails.trans ?_ (hcont content hcontent_eq hclen)
  sep_rw [hsub18]
  sep_rw [← smNew_ptsTo_split18_Q_H addrBufPtr .full recip18 hrecip18_len]
  have hrec18 : (ptsTo (serPtr + BitVec.ofNat 64 bs6a.length) .full (leBytes128 (word128OfBytesLE recip18 0)) ∗
      ptsTo (serPtr + BitVec.ofNat 64 bs6a.length + 16#64) .full (leBytes16 (word16OfBytesLE recip18 16))) =
      ptsTo (serPtr + BitVec.ofNat 64 bs6a.length) .full recip18 :=
    (smNew_ptsTo_split18_Q_H (serPtr + BitVec.ofNat 64 bs6a.length) .full recip18 hrecip18_len).symm
  sep_rw [hrec18]
  have hcat : (ptsTo serPtr .full bs6a ∗ ptsTo (serPtr + BitVec.ofNat 64 bs6a.length) .full recip18) =
      ptsTo serPtr .full content := (ptsTo_append (by omega)).symm
  sep_rw [hcat]
  sep_perm

private theorem ws_b41_to_b62 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (macKeyPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (dqMac dqCt dqLik dqRik dqPq : Dfrac)
    (macKey : BitVec 256)
    (ct pqMsg content : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail cap : Nat)
    (frameP : SepProp) (cutPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hmacNw : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hmax63 : MAX_MALLOC_REQ < 2 ^ 58)
    (hcap63 : cap < 2 ^ 63) (hcapEq : cap = content.length + 8)
    (hcontent58 : content.length < 2 ^ 58)
    (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hbud : SmNewBudgets ct.length pqMsg.length cap physAvail slotsAvail
      (mallocPhysCost 18) (mallocSlotsCost 18))
    (hcont :
      let paEnc := physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
        mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap
      let saEnc := slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
        mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap
      ∀ ctOutPtr pqOutPtr : BitVec 64,
        ctOutPtr ≠ 0#64 → ctOutPtr.toNat + ct.length ≤ 2 ^ 64 →
        pqOutPtr ≠ 0#64 → pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64 →
        (ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
          ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
          ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
          m.Heap (computeMacPhysAfter paEnc - mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
            (computeMacSlotsAfter saEnc - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
          ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 216#64 + 8#64) .full serPtr ∗
          ptsToU64 (ab 0 + 216#64 + 16#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 240#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 240#64 + 8#64) .full
            (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0) ∗
          ptsToUninit (ab 0 + 240#64 + 16#64) 32 ∗
          ptsToU64 (ab 0 + 32#64) .full 32#64 ∗
          ptsToU64 (ab 0 + 40#64) .full localIkPtr ∗
          ptsToU64 (ab 0 + 48#64) .full remoteIkPtr ∗
          ptsToU64 (ab 0 + 56#64) .full macKeyPtr ∗
          ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
          ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
          ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
          IdentityKeyAt localIkPtr dqLik localIk ∗
          IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
          ptsTo ctPtr dqCt ct ∗
          ptsTo pqMsgPtr dqPq pqMsg ∗
          frameP) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
          (fun o _ => onExit o) 62
          [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
           .int .w64 ctOutPtr, .int .w64 33#64, .int .w64 serPtr,
           .int .w64 (BitVec.ofNat 64 cap), .int .w64 (BitVec.ofNat 64 pqMsg.length),
           .int .w64 ctTmpPtr, .int .w64 pqTmpPtr, .int .w64 pqOutPtr]) :
    let paEnc := physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
      mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap
    let saEnc := slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
      mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap
    (ptsTo serPtr .full content ∗
      ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 216#64 + 8#64) .full serPtr ∗
      ptsToU64 (ab 0 + 216#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (cap - content.length) ∗
      ptsToU64 (ab 0 + 32#64) .full 32#64 ∗
      ptsToU64 (ab 0 + 40#64) .full localIkPtr ∗
      ptsToU64 (ab 0 + 48#64) .full remoteIkPtr ∗
      ptsToU64 (ab 0 + 56#64) .full macKeyPtr ∗
      ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
      ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
      ptsToUninit (ab 0 + 240#64) 48 ∗
      m.Heap paEnc saEnc ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo ctPtr dqCt ct ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab cutPost (fun _ => ⌜False⌝)
      (fun o _ => onExit o) 41
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
       .int .w64 33#64, .int .w64 serPtr,
       .int .w64 (BitVec.ofNat 64 content.length),
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 ctTmpPtr,
       .int .w64 (ab 0 + 304#64), .int .w64 pqTmpPtr] := by
  intro paEnc saEnc
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B41: compute_mac
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [ab 0 + 240#64, localIkPtr, remoteIkPtr, macKeyPtr,
      32#64, serPtr, BitVec.ofNat 64 content.length])
    (hc.mac (ab 0 + 240#64) localIkPtr remoteIkPtr macKeyPtr serPtr
      dqLik dqRik dqMac .full localIk remoteIk macKey content paEnc saEnc) rfl rfl
  · dsimp only [computeMacSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by bv_omega, hmacNw,
      by omega, hcontent58,
      by have h := hbud.paMac; simp only [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz, ↓reduceIte] at h; dsimp only [paEnc]; clear * - h; omega,
      by have h := hbud.saMac; simp only [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz, ↓reduceIte] at h; dsimp only [saEnc]; clear * - h; omega⟩
    ws_frame
  intro _cm
  dsimp only [computeMacSpec]
  have hml := computeMac_length F localIk remoteIk macKey content
  sep_rw [smNew_ptsToU64_of_len8 (ab 0 + 240#64 + 8#64) _ hml]
  prog_steps_block
  prog_branch_false by decide
  -- B42 → B43: store 8B MAC
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by
    rw [smNew_bv64_sub_ofNat cap content.length hcap63 (by omega), BitVec.ule]
    simp [BitVec.toNat_ofNat]; omega
  rw [show ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (cap - content.length) =
    ptsToUninit (serPtr + BitVec.ofNat 64 content.length) 8 by rw [show cap - content.length = 8 by omega]]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 cap by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)]
  have hmac_cat : (ptsTo serPtr .full content ∗
      ptsTo (serPtr + BitVec.ofNat 64 content.length) .full
        (leBytes64 (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0))) =
      ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) := by
    rw [show ptsTo (serPtr + BitVec.ofNat 64 content.length) .full
        (leBytes64 (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0)) =
      ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full
        (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0) from rfl,
      ← smNew_ptsToU64_of_len8 _ _ hml,
      ← ptsTo_append (by rw [hml]; change content.length + 8 ≤ 2 ^ 64; omega)]
  sep_rw [hmac_cat]
  prog_branch_true by simp [BitVec.ule]
  -- B45 → B47: clone ctOutPtr
  sm_enter_cut wsL1
  prog_steps_block
  prog_branch_false by rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  sm_enter_cut wsL1
  apply wpCall_gpr0_auto (xs := []) hc.shim rfl rfl
  · dsimp only [rustNoAllocShimSpec]; ws_frame
  dsimp only [rustNoAllocShimSpec]
  prog_steps_block
  let paMac := computeMacPhysAfter paEnc
  let saMac := computeMacSlotsAfter saEnc
  apply wpCall_gpr1_auto (xs := [BitVec.ofNat 64 ct.length, 1#64])
    (hc.alloc paMac saMac) rfl rfl
  · dsimp only [rdlAllocSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
      by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
      by rw [hct_toNat]; simpa [paMac, paEnc, smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paOutCt,
      by rw [hct_toNat]; simpa [saMac, saEnc, smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saOutCt⟩
    ws_frame
  intro ctOutPtr
  dsimp only [rdlAllocSpec]; ws_norm_regs
  simp only [hct_toNat]
  ipm enter as [[pure hCtOut, hCtOutUninit, hCtOutBlk, hHeap], hFrame]
  rcases hCtOut with ⟨hctOutNe, _, _, hctOutBd⟩
  ipm exit
  prog_steps_block
  prog_branch_false by simp [hctOutNe]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit ctOutPtr ct.length =
    ptsToUninit ctOutPtr (BitVec.ofNat 64 ct.length).toNat by rw [hct_toNat]]
  apply wpCall_gpr1_auto (xs := [ctOutPtr, ctPtr, BitVec.ofNat 64 ct.length])
    (hc.memcpy dqCt ct) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hct_toNat], by rw [hct_toNat]; exact hctOutBd, by rw [hct_toNat]; exact hctNw⟩
    ws_frame
  intro _mcOutCt
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  prog_steps_block
  prog_branch_false by rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz]
  -- B48 → B49: clone pqOutPtr
  sm_enter_cut wsL1
  apply wpCall_gpr0_auto (xs := []) hc.shim rfl rfl
  · dsimp only [rustNoAllocShimSpec]; ws_frame
  dsimp only [rustNoAllocShimSpec]
  prog_steps_block
  apply wpCall_gpr1_auto (xs := [BitVec.ofNat 64 pqMsg.length, 1#64])
    (hc.alloc (paMac - mallocPhysCost ct.length) (saMac - mallocSlotsCost ct.length)) rfl rfl
  · dsimp only [rdlAllocSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact hpqMax,
      by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
      by rw [hpq_toNat]; simpa [paMac, paEnc, smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paOutPq,
      by rw [hpq_toNat]; simpa [saMac, saEnc, smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saOutPq⟩
    ws_frame
  intro pqOutPtr
  dsimp only [rdlAllocSpec]; ws_norm_regs
  simp only [hpq_toNat]
  ipm enter as [[pure hPqOut, hPqOutUninit, hPqOutBlk, hHeap], hFrame]
  rcases hPqOut with ⟨hpqOutNe, _, _, hpqOutBd⟩
  ipm exit
  prog_steps_block
  prog_branch_false by simp [hpqOutNe]
  sm_enter_cut wsL1
  prog_steps_block
  rw [show ptsToUninit pqOutPtr pqMsg.length =
    ptsToUninit pqOutPtr (BitVec.ofNat 64 pqMsg.length).toNat by rw [hpq_toNat]]
  apply wpCall_gpr1_auto (xs := [pqOutPtr, pqMsgPtr, BitVec.ofNat 64 pqMsg.length])
    (hc.memcpy dqPq pqMsg) rfl rfl
  · dsimp only [memcpyUninitSpec]; ws_norm_regs
    apply sep_pull_pure_frame ⟨by rw [hpq_toNat], by rw [hpq_toNat]; exact hpqOutBd, by rw [hpq_toNat]; exact hpqNw⟩
    ws_frame
  intro _mcOutPq
  dsimp only [memcpyUninitSpec]; ws_norm_regs
  dsimp only [wpOps, wpTerm, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine Entails.trans ?_ (hcont ctOutPtr pqOutPtr hctOutNe hctOutBd hpqOutNe hpqOutBd)
  ipm enter as [[h1, h2, pure _], _, h3, h4, h5, h6, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]
  ipm exit
  sep_perm

private theorem ws_materialize_uninit_load {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} (addr : BitVec 64) (len : Nat)
    (hPre : Pre ⊢ ptsToUninit addr len ∗ F)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
          .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k) :
    Pre ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k := by
  refine Entails.trans hPre ?_
  have : AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k) :=
    ProofLib.Core.V5.instElimUninitWpOpsLoad
      (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      ext cfg ab (fun o _ => onExit o) w addrVar rest env k
  ipm enter as [hu, hf]
  ipm update exists bs, [pure hbs, hpts] from hyp hu
  ipm exit
  exact Entails.trans (by sep_perm) (hCont bs hbs)

private theorem ws_b62_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (F : ShaCompress) (m : MallocngIface onExit pl)
    (hc : WsCalls onExit pl ctx F m)
    (ab : AllocaId → BitVec 64)
    (macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr ctOutPtr pqOutPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (recip18 : List (BitVec 8))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg content : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail cap : Nat) (hdr : ProtoWireSignalMessageHdr)
    (callerFrame finalPost : SepProp) (normalPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 304 ≤ 2 ^ 64)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63)
    (hcap63 : cap < 2 ^ 63) (hcapEq : cap = content.length + 8)
    (habNe : addrBufPtr ≠ 0#64) (habBd : addrBufPtr.toNat + 18 ≤ 2 ^ 64)
    (hrecip18_len : recip18.length = 18)
    (hdrop18 : serializedAddrs.map (·.drop 18) = some recip18)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hrkNe : rkPtr ≠ 0#64) (hctTmpNe : ctTmpPtr ≠ 0#64) (hpqTmpNe : pqTmpPtr ≠ 0#64)
    (hctOutNe : ctOutPtr ≠ 0#64) (hctOutBd : ctOutPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqOutNe : pqOutPtr ≠ 0#64) (hpqOutBd : pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hhdrC : hdr.counter = some counter) (hhdrPC : hdr.previousCounter = some prevCounter)
    (hcontent_eq : content = serializeContent protoSignalCodec ver srk counter
      prevCounter ct pqMsg (some recip18))
    (hbud : SmNewBudgets ct.length pqMsg.length cap physAvail slotsAvail
      (mallocPhysCost 18) (mallocSlotsCost 18))
    (hfinal :
      (SignalMessageResultOwn m.Block sretPtr .full
          (.ok (wrongSenderSmNew F ver macKey serializedAddrs srk counter prevCounter
            ct localIk remoteIk pqMsg)) ∗
        ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
        PublicKeyAt srkPtr dqSrk srk ∗
        ptsTo ctPtr dqCt ct ∗
        IdentityKeyAt localIkPtr dqLik localIk ∗
        IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
        ptsTo pqMsgPtr dqPq pqMsg ∗
        callerFrame) ⊢ finalPost) :
    let paEnc := physAvail - mallocPhysCost 18 - mallocPhysCost 33 -
      mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap
    let saEnc := slotsAvail - mallocSlotsCost 18 - mallocSlotsCost 33 -
      mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap
    let paFin := computeMacPhysAfter paEnc - mallocPhysCost ct.length - mallocPhysCost pqMsg.length
    let saFin := computeMacSlotsAfter saEnc - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length
    (ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
      ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
      ptsTo serPtr .full (content ++ computeMac F localIk remoteIk macKey content) ∗
      m.Block serPtr cap ∗
      ptsTo addrBufPtr .full recip18 ∗ m.Block addrBufPtr 18 ∗
      ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
      ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length ∗
      ptsTo pqTmpPtr .full pqMsg ∗ m.Block pqTmpPtr pqMsg.length ∗
      m.Heap paFin saFin ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo ctPtr dqCt ct ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      ptsToUninit sretPtr 120 ∗
      ptsToUninit (ab 0) 4 ∗
      ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
      ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
      ptsToU64 (ab 0 + 16#64) .full addrBufPtr ∗
      ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
      ptsToU64 (ab 0 + 32#64) .full 32#64 ∗
      ptsToU64 (ab 0 + 40#64) .full localIkPtr ∗
      ptsToU64 (ab 0 + 48#64) .full remoteIkPtr ∗
      ptsToU64 (ab 0 + 56#64) .full macKeyPtr ∗
      ptsToU32 (ab 0 + 64#64) .full counter ∗
      ptsToU32 (ab 0 + 68#64) .full (ver.zeroExtend 32) ∗
      ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
      ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
      ProtoWireSignalMessageAt (ab 0 + 104#64) .full hdr ∗
      ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 216#64 + 8#64) .full serPtr ∗
      ptsToU64 (ab 0 + 216#64 + 16#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 240#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 240#64 + 8#64) .full
        (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0) ∗
      ptsToUninit (ab 0 + 240#64 + 16#64) 32 ∗
      ptsToUninit (ab 0 + 288#64) 16 ∗
      callerFrame) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (wsExt ctx m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (wsExt ctx m) { tlsBase := 0#64 } (cutTailRetFn 10 10 wsL2) ab
      (smNewTailCutPost normalPost
        (smNewDeallocTailPre [{ size := 304, align := 16 }] ab m.Heap m.Block
          physAvail slotsAvail ct.length pqMsg.length finalPost))
      (fun _ => ⌜False⌝) (fun o _ => onExit o) 62
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 sretPtr,
       .int .w64 ctOutPtr, .int .w64 33#64, .int .w64 serPtr,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 (BitVec.ofNat 64 pqMsg.length),
       .int .w64 ctTmpPtr, .int .w64 pqTmpPtr, .int .w64 pqOutPtr] := by
  intro paEnc saEnc paFin saFin
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hml := computeMac_length F localIk remoteIk macKey content
  have hsrk32 : srk.bytes.toList.length = 32 := srk.bytes.toList_length
  -- B62: write SignalMessageResultOwn to sretPtr
  prog_alloca_split sretPtr into [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
  rw [show PublicKeyAt srkPtr dqSrk srk =
    (⌜srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo srkPtr dqSrk srk.bytes.toList) from rfl]
  ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, [pure hsrkBd, hSrkBytes], rest]
  ipm exit
  sep_rw [smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  sm_enter_cut wsL1
  prog_pure
  apply ws_materialize_uninit_load (sretPtr + 113#64) 7
  · ws_frame
  intro pad7 hpad7
  prog_steps_block
  -- Pack SignalMessageResultOwn at sretPtr
  sep_rw [← smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  have hsrk_out : (ptsTo (sretPtr + 56#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE srk.bytes.toList 0))) ∗
      ptsTo (sretPtr + 72#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE srk.bytes.toList 16)))) =
      ptsTo (sretPtr + 56#64) .full srk.bytes.toList := by
    rw [smNew_ptsTo_split32_2Q (sretPtr + 56#64) .full srk.bytes.toList hsrk32, BitVec.add_assoc]; rfl
  sep_rw [hsrk_out]
  rw [smNew_insertBits32_pack counter prevCounter]
  have hsm_eq : wrongSenderSmNew F ver macKey serializedAddrs srk counter prevCounter
      ct localIk remoteIk pqMsg = (
      { messageVersion := ver, senderRatchetKey := srk, counter := counter,
        previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
        addresses := some recip18,
        serialized := content ++ computeMac F localIk remoteIk macKey content },
      some recip18) := by
    unfold wrongSenderSmNew SignalMessage.new
    rw [hdrop18]; dsimp only; rw [← hcontent_eq]
  have hsm_own := smNew_pack_resultOwn m.Block sretPtr ver srk counter prevCounter
    ct pqMsg content (computeMac F localIk remoteIk macKey content)
    (some recip18) 18 pqOutPtr ctOutPtr serPtr addrBufPtr 18#64 pad7 hsret120
    hpad7 hct63 hpq63 (by omega) hml (fun h => absurd h hctNz)
    (fun _ => ⟨hctOutNe, hctOutBd⟩) (fun h => absurd h hpqNz)
    (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hserNe (by omega) (fun h => by cases h)
    (fun ab_ h => by cases h; exact ⟨by decide, by decide, habNe, habBd, hrecip18_len, rfl⟩)
  simp only [hpqNz, hctNz, ↓reduceIte, smNewOptAddrBufOwn, Option.elim] at hsm_own
  rw [← hsm_eq, ← hcapEq] at hsm_own
  dsimp only [Val.encodeLE]
  sep_rw [hsm_own]
  sep_rw [show ptsTo srkPtr dqSrk srk.bytes.toList ⊢ PublicKeyAt srkPtr dqSrk srk from
    pure_sepConj_intro_left hsrkBd Entails.rfl]
  -- B63: free rkPtr
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr0_bupd_auto (xs := [rkPtr, 33#64, 1#64])
    (hc.dealloc rkPtr 33 paFin saFin) rfl rfl
  · dsimp only [freeBlockNoRefundSpec]; ws_norm_regs
    apply sep_pull_pure_bupd_frame ⟨rfl, hrkNe⟩
    have hrk_u : ptsTo rkPtr .full srk.serialize ⊢ |==> ptsToUninit rkPtr 33 := by
      rw [show (33 : Nat) = srk.serialize.length by exact (smNew_pkSer_len srk).symm]
      exact ptsTo_uninit_of_full rkPtr srk.serialize
    sep_rw [hrk_u]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    ws_frame
  dsimp only [freeBlockNoRefundSpec]
  prog_steps_block
  -- B64 → B65: free ctTmpPtr
  prog_branch_false by rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  sm_enter_cut wsL1
  prog_steps_block
  apply wpCall_gpr0_bupd_auto (xs := [ctTmpPtr, BitVec.ofNat 64 ct.length, 1#64])
    (hc.dealloc ctTmpPtr ct.length paFin saFin) rfl rfl
  · dsimp only [freeBlockNoRefundSpec]; ws_norm_regs
    apply sep_pull_pure_bupd_frame ⟨rfl, hctTmpNe⟩
    sep_rw [ptsTo_uninit_of_full ctTmpPtr ct]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    ws_frame
  dsimp only [freeBlockNoRefundSpec]
  prog_steps_block
  -- B66 → B67 → B68: reclaim ab 0 and cut tail-call dealloc(pqTmpPtr)
  prog_branch_false by exact smNew_add_one_ne_zero pqMsg.length (by omega)
  sm_enter_cut wsL1
  prog_steps_block
  sm_enter_cut wsL1
  prog_steps_block
  dsimp only [wpOps, wpTerm, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply smNew_tailCutPost_tail
  unfold smNewDeallocTailPre
  refine Entails.trans ?_ (sepExists_intro _ pqTmpPtr)
  refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
  refine Entails.trans ?_ (sepExists_intro _ paFin)
  refine Entails.trans ?_ (sepExists_intro _ saFin)
  refine pure_sepConj_intro_left ⟨rfl, hpqTmpNe,
    by simpa [paFin, paEnc, smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paFin,
    by simpa [saFin, saEnc, smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saFin⟩ ?_
  have hrecl :
      (ptsToUninit (ab 0) 4 ∗
        ptsToU32 (ab 0 + 4#64) .full prevCounter ∗
        ptsToU64 (ab 0 + 8#64) .full srkPtr ∗
        ptsToU64 (ab 0 + 16#64) .full addrBufPtr ∗
        ptsToU64 (ab 0 + 24#64) .full 18#64 ∗
        ptsToU64 (ab 0 + 32#64) .full 32#64 ∗
        ptsToU64 (ab 0 + 40#64) .full localIkPtr ∗
        ptsToU64 (ab 0 + 48#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 56#64) .full macKeyPtr ∗
        ptsToU32 (ab 0 + 64#64) .full counter ∗
        ptsToU32 (ab 0 + 68#64) .full (ver.zeroExtend 32) ∗
        ptsToU64 (ab 0 + 72#64) .full pqMsgPtr ∗
        ptsToU64 (ab 0 + 80#64) .full ctPtr ∗
        ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
        ptsToU64 (ab 0 + 96#64) .full rkPtr ∗
        ProtoWireSignalMessageAt (ab 0 + 104#64) .full hdr ∗
        ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 216#64 + 8#64) .full serPtr ∗
        ptsToU64 (ab 0 + 216#64 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 240#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
        ptsToU64 (ab 0 + 240#64 + 8#64) .full
          (word64OfBytesLE (computeMac F localIk remoteIk macKey content) 0) ∗
        ptsToUninit (ab 0 + 240#64 + 16#64) 32 ∗
        ptsToUninit (ab 0 + 288#64) 16) ⊢
      |==> midAllocaRes arm64V4Arch.logic [{ size := 304, align := 16 }] ab := by
    sep_rw [smNew_protoWire_uninit (ab 0 + 104#64) hdr counter prevCounter hhdrC hhdrPC]
    prog_alloca_reclaim
  refine Entails.trans ?_
    (AtomSep.sepConj_mono hrecl (AtomSep.sepConj_mono (ptsTo_uninit_of_full pqTmpPtr pqMsg)
      (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl hfinal))))
  sep_perm

theorem wrong_sender_signal_message_new_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq dqL dqR : Dfrac)
    (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32)
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hlocalNz : localAddrOptPtr ≠ 0#64)
    (hserEq : serializedAddrs =
      serializeProtocolAddresses uuidTryParse lName lDev rName rDev)
    (haddrSome : serializedAddrs.isSome = true)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcode : ctx ⊢ CodeAtomLoaded wrongSenderNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt wrongSenderNewAtom.id off = none)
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
    (hsidParse : ∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx
        (serviceIdParseSpec sretPtr strPtr dqStr str))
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
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    AbiCallOk onExit (pl.atomAddr wrongSenderNewAtom.id) ctx
      (signalMessageNewCallSpecOf (wrongSenderSmNew F) m.Heap m.Block
        macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey
        (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)
        serializedAddrs srk counter prevCounter ct pqMsg
        localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  obtain ⟨_, hmStk, hfStk, hsidStk, _, hmacStk, hpkStk, h64Stk⟩ :=
    smNew_stackNeed_bounds m 400 (by decide)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded wrongSenderNewAtom pl := by
    have hv := AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (atom := wrongSenderNewAtom) hnoVen
    exact Entails.trans (by sep_cancel) hv
  have hFrLe : wsHints.frameSize ≤ smNewStackNeed m := by
    dsimp [wsHints, wrongSenderNew_hints, smNewStackNeed]; omega
  have hStackLe : ∀ d ∈ wsHints.callees, wsStackOf m d.sym ≤ smNewStackNeed m - wsHints.frameSize := by
    intro d hd
    simp only [wsHints, wrongSenderNew_hints, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [wsStackOf, wsHints, wrongSenderNew_hints]
    all_goals omega
  have hTargets : ∀ d ∈ wsHints.callees,
      d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend = (wsExt ctx m).symAddr d.sym := by
    intro d hd
    simp only [wsHints, wrongSenderNew_hints, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨rfl, rfl, ?_⟩
    all_goals simp only [wsExt, smNewAbiEnvCtx, wsSymAddr, serviceIdParseSym, rustNoAllocShimSym,
      rustAllocSym, publicKeySerializeSym, rustDeallocSym,
      LinkPlacement.resolveTarget_sym_zero, LinkPlacement.resolveTarget_atom_zero]
    all_goals rfl
  refine smNew_v5_lift_ok m wrongSenderNewAtom wsCcTable wrongSenderNew_cc wsHints
    wsL1 wsL2 10 10 68 (wsExt ctx m) (wsStackOf m) (wrongSenderSmNew F)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
    (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev)
    serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
    hcode hVen wsL1_atom_ok wsL1_noTls rfl rfl (by decide) wsL1_pres
    (by intro dc hdc; cases hdc; exact ⟨rfl, rfl⟩) rfl
    hFrLe
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) wsL1_noOpTail wsL1_noTailL1
    wsL1_tailBlk
    wsL1_retLenL1 wsL1_tailLenL1
    hfStk hStackLe hTargets
    rfl
    (smNewAbiEnvCtx_sound wsCcTable (wsSymAddr pl) (wsStackOf m))
    hdealloc
    ?_
  intro sp0 args ab hLayout
  have hc := mkWsCalls F m halloc hdealloc hshim hpkSer hsidParse hmemcpy hencVar hmacOk hencLen
  dsimp only [wpFnTerm, smNewV5Spec]
  rw [show (cutTailRetFn 10 10 wsL2).entry = 0 from wsL2_entry]
  rw [wsL2_allocas, midAllocaRes_arm64_eq]
  dsimp only [allocaRes, allocaResAux]
  have hab0_sp0 : ab 0 + 400#64 = sp0 := hLayout.ab0_add_frameSize_eq_sp0 (by decide)
  have hsp0_8 : sp0 + 8#64 = ab 0 + 408#64 := by rw [← hab0_sp0]; bv_omega
  have hsp0_16 : sp0 + 16#64 = ab 0 + 416#64 := by rw [← hab0_sp0]; bv_omega
  have hsp0_24 : sp0 + 24#64 = ab 0 + 424#64 := by rw [← hab0_sp0]; bv_omega
  have hsp0_32 : sp0 + 32#64 = ab 0 + 432#64 := by rw [← hab0_sp0]; bv_omega
  have hsp0_40 : sp0 + 40#64 = ab 0 + 440#64 := by rw [← hab0_sp0]; bv_omega
  have hparse_both : ∃ sSid rSid,
      serviceIdParse uuidTryParse lName = some sSid ∧
      serviceIdParse uuidTryParse rName = some rSid ∧
      serializedAddrs =
        some (addrBytes sSid (lDev.truncate 8) ++
          addrBytes rSid (rDev.truncate 8)) := by
    rw [hserEq] at haddrSome ⊢
    unfold serializeProtocolAddresses at haddrSome ⊢
    cases hs : serviceIdParse uuidTryParse lName with
    | none => simp [hs] at haddrSome
    | some sSid =>
      cases hr : serviceIdParse uuidTryParse rName with
      | none => simp [hs, hr] at haddrSome
      | some rSid => exact ⟨sSid, rSid, rfl, rfl, rfl⟩
  obtain ⟨sSid, rSid, _hsParse, hrParse, hserSome⟩ := hparse_both
  set recip18 := addrBytes rSid (rDev.truncate 8)
  have hrecip18_len : recip18.length = 18 := by
    dsimp only [recip18, addrBytes]; simp [rSid.2.toList_length]
  have hdrop18 : serializedAddrs.map (·.drop 18) = some recip18 := by
    rw [hserSome]; dsimp only [Option.map]
    refine congrArg some ?_
    have hs18 : (addrBytes sSid (lDev.truncate 8)).length = 18 := by
      dsimp only [addrBytes]; simp [sSid.2.toList_length]
    rw [List.drop_append, ← hs18]; simp
  ipm enter as [exists w6, exists w7, [pure hPure, hSp0, hSp8, hSp16, hSp24, hSp32, hSp40, hSret, hMac, hAddr, hSrk, hCt, hLik, hRik, hPq, hHeap], [pure hab0_bd, hAb0, _]]
  rcases hPure with ⟨rfl, hw6, hw7, hsp0Bd, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax, hphys, hslots⟩
  ipm exit
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hctMax : ct.length ≤ MAX_MALLOC_REQ := by omega
  have hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ := by omega
  have hbud0 := smNew_budgets_ok ct.length pqMsg.length
    (ct.length + pqMsg.length + 144) physAvail slotsAvail
    (mallocPhysCost 18) (mallocSlotsCost 18) smNew_mallocPhys18_le
    (mallocSlotsCost_le_32 18) (by omega) hphys hslots
  have hsp_lhs :
      (ptsToU64 sp0 .full ctPtr ∗
        ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
        ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
        ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
        ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
        ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length)) =
      (ptsToU64 (ab 0 + 400#64) .full ctPtr ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 ct.length) ∗
        ptsToU64 (ab 0 + 416#64) .full localIkPtr ∗
        ptsToU64 (ab 0 + 424#64) .full remoteIkPtr ∗
        ptsToU64 (ab 0 + 432#64) .full pqMsgPtr ∗
        ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 pqMsg.length)) := by
    rw [hsp0_8, hsp0_16, hsp0_24, hsp0_32, hsp0_40, ← hab0_sp0]
  refine Entails.trans ?_ (ws_b0_to_b5 F m hc ab
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq dqL dqR lName rName lDev rDev ver macKey srk
    counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail rSid _
    hlocalNz hrParse hab0_bd hphys hslots w6 w7 hw6 hw7 ?_)
  · sep_rw [hsp_lhs]; sep_perm
  intro addrBufPtr habNe habBd
  refine Entails.trans ?_ (ws_b5_to_b12 F m hc ab
    remoteAddrPtr srkPtr ctPtr pqMsgPtr sretPtr addrBufPtr dqSrk dqCt dqPq
    srk counter prevCounter ct pqMsg physAvail slotsAvail
    (ptsToUninit (ab 0 + 104#64) 112 ∗ ptsToUninit (ab 0 + 240#64) 48 ∗
      ptsToUninit (ab 0 + 288#64) 16) ?f5 _
    hctNw hpqNw hctNz hpqNz hctMax hpqMax hmax63 hbud0 ?_)
  · ws_frame
  intro rkPtr ctTmpPtr pqTmpPtr hrkNe hrkBd hctTmpNe hctTmpBd hpqTmpNe hpqTmpBd
  refine Entails.trans ?_ (ws_b12_to_b19 F m hc ab
    sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr ver counter prevCounter ct pqMsg
    physAvail slotsAvail ?f12 _
    hab0_bd hctNz hpqNz hctMax hpqMax hlenMax hmax63 hphys hslots ?_)
  · ws_frame
  intro hdr cap serPtr hserNe hserBd
  set wireLen := protoWireSignalMessageEncodedLen hdr
  have hwire_le : wireLen ≤ ct.length + pqMsg.length + 135 :=
    smNew_wireLen_le hdr ct.length pqMsg.length rfl rfl
      (by simp [hdr, hpqNz]) (fun s hs => by cases hs; simp)
  have hcap_le : cap ≤ ct.length + pqMsg.length + 144 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    (mallocPhysCost 18) (mallocSlotsCost 18) smNew_mallocPhys18_le
    (mallocSlotsCost_le_32 18) (by omega) hphys hslots
  have hwire_eq : wireLen = 35 + (1 + varintLen (counter.zeroExtend 64)) +
      (1 + varintLen (prevCounter.zeroExtend 64)) +
      (1 + varintLen (BitVec.ofNat 64 ct.length) + ct.length) +
      (1 + varintLen (BitVec.ofNat 64 pqMsg.length) + pqMsg.length) + 20 := by
    unfold wireLen protoWireSignalMessageEncodedLen
    dsimp only [hdr, Option.map, optBytesFieldLen, optU32FieldLen]
    have : varintLen 33#64 = 1 := by decide
    have : varintLen 18#64 = 1 := by decide
    omega
  refine Entails.trans ?_ (ws_b19_to_b30 F m hc ab
    sretPtr addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr ver srk counter prevCounter
    ct pqMsg wireLen cap ?f19 _
    hab0_bd hctNz rfl hcap63 hserNe hserBd hrkBd hctTmpBd hwire_eq ?_)
  · ws_frame
  intro bs4 hbs4_eq hbs4_len
  refine Entails.trans ?_ (ws_b30_to_b41 F m hc ab
    sretPtr addrBufPtr ctTmpPtr pqTmpPtr serPtr ver srk counter prevCounter
    ct pqMsg recip18 bs4 wireLen cap ?f30 _
    hab0_bd hpqNz hrecip18_len rfl hcap63 hserNe hserBd hpqTmpBd hwire_eq hbs4_eq hbs4_len ?_)
  · ws_frame
  intro content hcontent_eq hclen
  refine Entails.trans ?_ (ws_b41_to_b62 F m hc ab
    macKeyPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr ctTmpPtr pqTmpPtr serPtr
    dqMac dqCt dqLik dqRik dqPq macKey ct pqMsg content localIk remoteIk
    physAvail slotsAvail cap ?f41 _
    hab0_bd hmacNw hctNw hpqNw hctNz hpqNz hctMax hpqMax hmax63 hcap63
    (by omega) (by omega) hserBd hbud ?_)
  · ws_frame
  intro paEnc saEnc ctOutPtr pqOutPtr hctOutNe hctOutBd hpqOutNe hpqOutBd
  refine Entails.trans ?_ (ws_b62_to_ret F m hc ab
    macKeyPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    addrBufPtr rkPtr ctTmpPtr pqTmpPtr serPtr ctOutPtr pqOutPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey serializedAddrs recip18
    srk counter prevCounter ct pqMsg content localIk remoteIk
    physAvail slotsAvail cap hdr
    (ptsToU64 (ab 0 + 400#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 416#64) .full localIkPtr ∗
      ptsToU64 (ab 0 + 424#64) .full remoteIkPtr ∗
      ptsToU64 (ab 0 + 432#64) .full pqMsgPtr ∗
      ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev))
    _ _
    hab0_bd hsret120 hctNz hpqNz (by omega) (by omega) hcap63 (by omega)
    habNe habBd hrecip18_len hdrop18 hserNe hserBd hrkNe hctTmpNe hpqTmpNe
    hctOutNe hctOutBd hpqOutNe hpqOutBd rfl rfl hcontent_eq hbud ?_)
  · sep_perm
  · sep_rw [← hsp_lhs]; sep_perm

end BugInjection.Proofs.Computational.Tier1a.WrongSenderNew
