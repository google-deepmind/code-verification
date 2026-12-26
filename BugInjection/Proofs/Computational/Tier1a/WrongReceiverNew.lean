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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
import BugInjection.Proofs.Computational.Tier1a.SessionDecode
import GeneratedLean.VDec.BugV5WrongReceiverNewDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# `Historical/WrongReceiverUks` `SignalMessage::new` Proof (`WrongReceiverNew`)

Proves the `0-sorry` ProofLib V5 `AbiCallOk` contract for the mutated
`SignalMessage::new` (`wrongReceiverNewAtom`) under `Historical/WrongReceiverUks`
when `ct.length ≠ 0 ∧ pqMsg.length ≠ 0`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp ptsTo
  ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_intro_left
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
  IdentityKey PublicKey ShaCompress SignalMessage computeMac serializeContent
  versionByte
)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (computeMac_length)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (
  wrongReceiverNewAtom wrongReceiverNewAtomId
  wrongReceiverNew_ro_10300Id wrongReceiverNew_ro_10301Id
)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt PublicKeyAt SignalMessageResultOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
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
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter computeMacSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr signalMessageNewPhysNeed
  spqrProto_encodeVarint_length vecU8CapOwn_close_copy vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open GeneratedLean.VDec.BugV5WrongReceiverNewDecomp (
  wrongReceiverNew_atom_no_tpidr_ok wrongReceiverNew_atom_ok wrongReceiverNew_cc
  wrongReceiverNew_ccEntries wrongReceiverNew_ccTable wrongReceiverNew_hints
  wrongReceiverNew_l1 wrongReceiverNew_l2 wrongReceiverNew_lowerSound
  wrongReceiverNew_lowerSoundWith wrongReceiverNew_no_tpidr
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open ProofLib.V4.L2 (raiseFn raiseBlock)

/-- Mutated `SignalMessage::new` model under `Historical/WrongReceiverUks`:
always drops addresses (`none`). -/
@[expose] def wrongReceiverSmNew (F : ShaCompress)
    (ver : BitVec 8) (macKey : BitVec 256)
    (_serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  (SignalMessage.new F protoSignalCodec ver macKey none srk counter prevCounter
    ct localIk remoteIk pqMsg, none)

private def wrCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id =>
      if id == 10 then some (aapcs64CallConv 2 0 0 0 false)
      else wrongReceiverNew_ccTable.lookup id }

private def wrPatchCallee (c : Arm64AtomCalleeDesc) : Arm64AtomCalleeDesc :=
  if c.sym == 6 then { c with ccId := 10 } else c

private def wrPatchBlockHint (i : Nat) (bh : Arm64AtomBlockHint) : Arm64AtomBlockHint :=
  if i == 68 || i == 71 then { bh with dead := true } else bh

private def wrHints : Arm64AtomHints :=
  { wrongReceiverNew_hints with
    callees := wrongReceiverNew_hints.callees.map wrPatchCallee
    syms := []
    blocks := wrongReceiverNew_hints.blocks.mapIdx wrPatchBlockHint }

private def wrPatchCall6 (args : List VarId) (ops : List Op) : List Op :=
  ops.map fun
    | .call 6 2 [] => .call 6 10 args
    | op => op

private def wrPatchBlock (i : Nat) (b : V4Block) : V4Block :=
  match i with
  | 16 => { b with ops := wrPatchCall6 [2, 4] b.ops }
  | 20 => { b with ops := wrPatchCall6 [0, 11] b.ops }
  | 21 => { b with ops := wrPatchCall6 [0, 6] b.ops }
  | 22 => { b with ops := wrPatchCall6 [6, 2] b.ops }
  | 27 => { b with ops := wrPatchCall6 [6, 8] b.ops }
  | 68 => { b with ops := [], term := .unreachable }
  | 71 => { b with ops := [], term := .unreachable }
  | _ => b

private def wrL1 : V4Fn :=
  { wrongReceiverNew_l1 with blocks := wrongReceiverNew_l1.blocks.mapIdx wrPatchBlock }

private def wrL2 : V4Fn := raiseFn .erased wrL1 {}

private theorem wr_atom_ok :
    checkArm64Atom wrongReceiverNewAtom wrCcTable wrHints wrL1 = true := by
  decide +kernel

private theorem wr_no_tls : fnUsesTlsBase wrL1 = false := by
  decide +kernel

private theorem wr_no_op_tail :
    ∀ b ∈ wrL1.blocks, ∀ op ∈ b.ops, ∀ c args, op ≠ .call smNewTailDeallocSym c args := by
  have h : wrL1.blocks.all (fun b => b.ops.all (fun
      | .call s _ _ => s != smNewTailDeallocSym
      | _ => true)) = true := by decide +kernel
  intro b hb op hop c args heq
  rw [List.all_eq_true] at h
  have h1 := h b hb
  rw [List.all_eq_true] at h1
  have h2 := h1 op hop
  subst heq; simp at h2

private theorem wr_no_tail_l1 :
    ∀ i, i ≠ 46 → ∀ b, wrL1.blocks[i]? = some b → ∀ c avs, b.term ≠ .tailCall 9 c avs := by
  have h : (wrL1.blocks.zipIdx.all fun (b, i) =>
      (i == 46) || match b.term with | .tailCall 9 _ _ => false | _ => true) = true := by
    decide +kernel
  intro i hne b hb c avs hterm
  rw [List.all_eq_true] at h
  have hmem : (b, i) ∈ wrL1.blocks.zipIdx := by
    rw [List.mem_iff_getElem?]
    refine ⟨i, ?_⟩
    rw [List.getElem?_zipIdx, hb]; simp
  have h1 := h (b, i) hmem
  simp [hne, hterm] at h1

private theorem wr_tail_blk :
    ∃ b1, wrL1.blocks[46]? = some b1 ∧
      raiseBlock .erased {} (splitTailSymBlock 9 smNewTailDeallocSym b1) =
        splitTailSymBlock 9 smNewTailDeallocSym (raiseBlock .erased {} b1) :=
  ⟨wrL1.blocks[46]'(by decide), by simp, by decide +kernel⟩

private theorem wr_ret_len_l1 :
    ∀ b ∈ wrL1.blocks, ∀ rvs, b.term = .ret rvs → rvs.length ≠ 3 := by
  have h : wrL1.blocks.all (fun b =>
      match b.term with | .ret rvs => rvs.length != 3 | _ => true) = true := by
    decide +kernel
  intro b hb rvs ht
  rw [List.all_eq_true] at h
  have h1 := h b hb
  simp [ht] at h1; exact h1

private theorem wr_tail_len_l1 :
    ∀ b ∈ wrL1.blocks, ∀ s c avs,
      b.term = .tailCall s c avs → s = 9 ∧ c = 9 ∧ avs.length = 3 := by
  have h : wrL1.blocks.all (fun b =>
      match b.term with
      | .tailCall s c avs => (s == 9) && (c == 9) && (avs.length == 3)
      | _ => true) = true := by
    decide +kernel
  intro b hb s c avs ht
  rw [List.all_eq_true] at h
  have h1 := h b hb
  simp [ht] at h1; exact ⟨h1.1.1, h1.1.2, h1.2⟩

private def wrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr publicKeySerializeSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr
      rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
  | 5 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 6 => pl.atomAddr
      rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  | 7 => pl.atomAddr
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  | 8 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
  | 9 => pl.symAddr rustDeallocSym
  | 10 => pl.atomAddr
      LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 12 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 16 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"
  | 17 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
  | _ => 0#64

private def wrStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat :=
  fun _ => smNewStackNeed m - 384

private def wrExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  smNewAbiEnvCtx (onExit := onExit) ctx wrCcTable (wrSymAddr pl) (wrStackOf m)


/-! ## 1. Callee Environment -/

/-! ## 2. Main `WrongReceiverUks` `SignalMessage::new` Theorem (`0-sorry`) -/

attribute [local irreducible]
  wrongReceiverSmNew serializeContent protoSignalCodec signalMessageNewPhysNeed
  PublicKey.serialize versionByte encodeVarint
  computeMac keyToBytes32 encodeBytesField encodeUint32Field

open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)

private def wrMemcpySpec (dst src : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AtomSep.AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ srcBs.length = rb.x2.toNat ∧
      dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
  post := fun _ _ =>
    ptsTo dst .full srcBs ∗ ptsTo src dq srcBs

private structure WrCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) : Prop where
  pkSer : ∀ pkPtr dq pk pa sa,
    ext.calls 0 1 (mkV4GprSpec 1 1 2
      (fun xs => (publicKeySerializeSpec m pkPtr dq pk pa sa).pre (smNewRegsOfGprs xs))
      (fun xs rs => (publicKeySerializeSpec m pkPtr dq pk pa sa).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  shim :
    ext.calls 1 2 (mkV4GprSpec 2 0 0
      (fun xs => rustNoAllocShimSpec.pre (smNewRegsOfGprs xs))
      (fun xs rs => rustNoAllocShimSpec.post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  alloc : ∀ pa sa,
    ext.calls 2 3 (mkV4GprSpec 3 2 1
      (fun xs => (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed).pre (smNewRegsOfGprs xs))
      (fun xs rs => (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  memcpy : ∀ dst src dq srcBs,
    ext.calls 3 4 (mkV4GprSpec 4 3 1
      (fun xs => (wrMemcpySpec dst src dq srcBs).pre (smNewRegsOfGprs xs))
      (fun xs rs => (wrMemcpySpec dst src dq srcBs).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  encLen : ∀ ptr dq hdr,
    ext.calls 4 5 (mkV4GprSpec 5 1 1
      (fun xs => (wireSignalMessageEncodedLenSpec ptr dq hdr).pre (smNewRegsOfGprs xs))
      (fun xs rs => (wireSignalMessageEncodedLenSpec ptr dq hdr).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  encVar : ∀ val vecPtr bufPtr cap bs,
    ext.calls 6 10 (mkV4GprSpec 10 2 0
      (fun xs => (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).pre (smNewRegsOfGprs xs))
      (fun xs rs => (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  mac : ∀ sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa,
    ext.calls 7 7 (mkV4GprSpec 7 7 1
      (fun xs => (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
        sIk rIk mk msg pa sa).pre (smNewRegsOfGprs xs))
      (fun xs rs => (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
        sIk rIk mk msg pa sa).post (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))
  dealloc : ∀ ptr size pa sa,
    ext.calls 9 9 (mkV4GprSpec 9 3 0
      (fun xs => (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed).pre
        (smNewRegsOfGprs xs))
      (fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed).post
        (smNewRegsOfGprs xs) (smNewRegsOfGprs rs)))

private theorem wr_calls_mk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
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
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    WrCalls F m (wrExt (onExit := onExit) ctx m) := by
  obtain ⟨_, halloc_stk, hfree_stk, _, _, hmac_stk, hpk_stk, h64_stk⟩ :=
    smNew_stackNeed_bounds m 384 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pkPtr dq pk pa sa
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 0 1 1 2 rfl
      (by dsimp [publicKeySerializeSpec, wrStackOf]; omega)
      (hpkSer pkPtr dq pk pa sa) (fun _ => rfl) (fun _ _ => rfl)).2
  · exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 1 2 0 0 rfl
      (by dsimp [rustNoAllocShimSpec, wrStackOf]; omega)
      hshim (fun _ => rfl) (fun _ _ => rfl)).2
  · intro pa sa
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 2 3 2 1 rfl
      (by dsimp [rdlAllocSpec, wrStackOf]; omega)
      (halloc pa sa) (fun _ => rfl) (fun _ _ => rfl)).2
  · intro dst src dq srcBs
    have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (wrMemcpySpec dst src dq srcBs) := by
      refine AtomSep.AbiCallOk.of_exact_stack fun rb hsp => ?_
      dsimp only [wrMemcpySpec]
      refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢
        ⌜rb.x0 = dst ∧ rb.x1 = src ∧ srcBs.length = rb.x2.toNat ∧
          dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp 0 ∗
            ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs)) ?_
      refine AtomSep.Reaches.pure_left fun ⟨hx0, hx1, hlen, hd, hs⟩ => ?_
      refine AtomSep.Reaches.mono_pre (by
          dsimp only [memcpyUninitSpec]
          rw [hx0, hx1, ← hlen]
          refine Entails.trans (by sep_perm : _ ⊢
            (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp 0) ∗
              (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs)) ?_
          refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
            (pure_sepConj_intro_left (φ := srcBs.length = srcBs.length ∧
              dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64)
              ⟨rfl, hd, hs⟩ Entails.rfl)) (by sep_perm))
        (AtomSep.Reaches.mono_post (fun pc' => by
          dsimp only [memcpyUninitSpec]
          rw [hx0, hx1]
          refine AtomSep.sepConj_mono Entails.rfl (AtomSep.sepExists_mono fun rb' => ?_)
          sep_cancel)
          ((hmemcpy dq srcBs) rb 0 hsp (le_refl _)))
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 3 4 3 1 rfl
      (by dsimp [wrMemcpySpec, wrStackOf]; omega)
      hmc (fun _ => rfl) (fun _ _ => rfl)).2
  · intro ptr dq hdr
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 4 5 1 1 rfl
      (by dsimp [wireSignalMessageEncodedLenSpec, wrStackOf]; omega)
      (hencLen ptr dq hdr) (fun _ => rfl) (fun _ _ => rfl)).2
  · intro val vecPtr bufPtr cap bs
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 6 10 2 0 rfl
      (by dsimp [prostEncodeVarintCapSpec, wrStackOf]; omega)
      (hencVar val vecPtr bufPtr cap bs) (fun _ => rfl) (fun _ _ => rfl)).2
  · intro sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 7 7 7 1 rfl
      (by dsimp [computeMacSpec, wrStackOf]; omega)
      (hmacOk sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa)
      (fun _ => rfl) (fun _ _ => rfl)).2
  · intro ptr size pa sa
    exact (smNewAbiEnvCtx_calls_gpr (onExit := onExit) (ctx := ctx) wrCcTable
      (wrSymAddr pl) (wrStackOf m) 9 9 3 0 rfl
      (by dsimp [freeBlockNoRefundSpec, wrStackOf]; omega)
      (hdealloc ptr size pa sa) (fun _ => rfl) (fun _ _ => rfl)).2

private theorem wr_targets_ok (pl : LinkPlacement) :
    ∀ d ∈ wrHints.callees,
      d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend = wrSymAddr pl d.sym := by
  intro d hd
  simp only [wrHints, wrongReceiverNew_hints, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, wrPatchCallee] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, by simp [wrSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      publicKeySerializeSym, rustNoAllocShimSym, rustAllocSym, rustDeallocSym,
      rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId,
      rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId,
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId]⟩

local macro "wr_norm_call" : tactic => `(tactic|
  simp only [smNewRegsOfGprs, List.getD_cons_zero, List.getD_cons_succ])

private theorem wr_elim_pure_post {φ : Prop} {A F G : SepProp}
    (h : φ → ((A ∗ F) ⊢ G)) : ((⌜φ⌝ ∗ A) ∗ F) ⊢ G :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem wr_elim_pure_mid {φ : Prop} {A B C F G : SepProp}
    (h : φ → ((A ∗ B ∗ C ∗ F) ⊢ G)) : ((A ∗ (⌜φ⌝ ∗ B) ∗ C) ∗ F) ⊢ G :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem wr_sep_apply_left {P Q F G : SepProp} (hPQ : P ⊢ Q) (hCont : (Q ∗ F) ⊢ G) :
    (P ∗ F) ⊢ G :=
  Entails.trans (AtomSep.sepConj_mono hPQ Entails.rfl) hCont

private theorem wr_b1_to_b7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (sretPtr rkPtr ctPtr pqMsgPtr : BitVec 64)
    (dqCt dqPq : Dfrac)
    (prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64) (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctMax : ct.length ≤ MAX_MALLOC_REQ) (hpqMax : pqMsg.length ≤ MAX_MALLOC_REQ)
    (hmax63 : MAX_MALLOC_REQ < 2 ^ 58)
    (hbud0 : SmNewBudgets ct.length pqMsg.length (ct.length + pqMsg.length + 144)
      physAvail slotsAvail 0 0)
    (hcalls : WrCalls F m ext)
    (hcont : ∀ ctTmpPtr pqTmpPtr : BitVec 64,
      ctTmpPtr ≠ 0#64 → ctTmpPtr.toNat + ct.length ≤ 2 ^ 64 →
      pqTmpPtr ≠ 0#64 → pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64 →
      (ptsTo pqTmpPtr .full pqMsg ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       m.Block pqTmpPtr pqMsg.length ∗
       m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
         (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
       ptsToU64 (ab 0 + 24#64) .full ctPtr ∗ ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗
       ptsTo ctTmpPtr .full ct ∗ ptsTo ctPtr dqCt ct ∗
       m.Block ctTmpPtr ct.length ∗ frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 7
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (prevCounter.zeroExtend 64),
         .int .w64 rkPtr, .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr,
         .int .w64 18446744073709551615#64]) :
    (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
     m.Heap (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33) ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 1
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 ctPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 pqMsgPtr,
       .int .w64 (prevCounter.zeroExtend 64), .int .w64 rkPtr, .int .w64 (ab 0 + 288#64)] := by
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B1: shim + alloc ctTmpPtr
  sm_enter_cut wrL1
  prog_ext_call! hcalls.shim => _
  prog_steps
  prog_ext_call! (hcalls.alloc (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33))
    => ctTmpPtr
  · wr_norm_call
    exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact hctMax,
      by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
      by rw [hct_toNat]; simpa [smNewPaB] using hbud0.paCt,
      by rw [hct_toNat]; simpa [smNewSaB] using hbud0.saCt⟩
  wr_norm_call; simp only [hct_toNat]
  refine wr_elim_pure_post fun ⟨hctTmpNe, _, _, hctTmpBd⟩ => ?_
  prog_steps
  prog_branch
  -- B2: memcpy ct -> ctTmpPtr
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy ctTmpPtr ctPtr dqCt ct) => _mcCt
  · wr_norm_call; exact ⟨trivial, trivial, by rw [hct_toNat], hctTmpBd, hctNw⟩
  prog_steps
  prog_branch
  -- B3: shim + alloc pqTmpPtr
  sm_enter_cut wrL1
  prog_ext_call! hcalls.shim => _
  prog_steps
  prog_ext_call! (hcalls.alloc (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length)
    (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length)) => pqTmpPtr
  · wr_norm_call
    exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact hpqMax,
      by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
      by rw [hpq_toNat]; simpa [smNewPaC, smNewPaB, hctNz] using hbud0.paPq,
      by rw [hpq_toNat]; simpa [smNewSaC, smNewSaB, hctNz] using hbud0.saPq⟩
  wr_norm_call; simp only [hpq_toNat]
  refine wr_elim_pure_post fun ⟨hpqTmpNe, _, _, hpqTmpBd⟩ => ?_
  prog_steps
  prog_branch
  -- B4: memcpy pqMsg -> pqTmpPtr
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy pqTmpPtr pqMsgPtr dqPq pqMsg) => _mcPq
  · wr_norm_call; exact ⟨trivial, trivial, by rw [hpq_toNat], hpqTmpBd, hpqNw⟩
  prog_steps_block
  exact Entails.trans (by sep_perm)
    (hcont ctTmpPtr pqTmpPtr hctTmpNe hctTmpBd hpqTmpNe hpqTmpBd)

private theorem wr_materialize_call {P R : SepProp} {addr : BitVec 64} {len : Nat}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hpull : P ⊢ ptsToUninit addr len ∗ R)
    (hcont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hpull
    ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall MidProg.empty ext cfg ab
      (fun o _ => onExit o) sym cc argVars rest env k).elim_uninit addr len R hcont)

private abbrev wrHdr (rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (counter prevCounter : BitVec 32) (ctLen pqLen : Nat) : ProtoWireSignalMessageHdr :=
  { ratchetKey := some ⟨33, rkPtr, 33⟩
    ciphertext := some ⟨ctLen, ctTmpPtr, ctLen⟩
    pqRatchet := some ⟨pqLen, pqTmpPtr, pqLen⟩
    addresses := none, counter := some counter, previousCounter := some prevCounter }

private theorem wr_b7_to_b14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (sretPtr rkPtr ctTmpPtr pqTmpPtr : BitVec 64)
    (ver : BitVec 8) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hlenMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (hcalls : WrCalls F m ext)
    (hcont : ∀ (serPtr : BitVec 64),
      let hdr := wrHdr rkPtr ctTmpPtr pqTmpPtr counter prevCounter ct.length pqMsg.length
      let wireLen := protoWireSignalMessageEncodedLen hdr
      let cap := wireLen + 9
      serPtr ≠ 0#64 → serPtr.toNat + cap ≤ 2 ^ 64 →
      (ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr ∗
       VecU8CapOwn (ab 0 + 208#64) serPtr cap [versionByte ver] ∗
       m.Block serPtr cap ∗
       m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length -
                mallocPhysCost cap)
              (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length -
                mallocSlotsCost cap) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
       ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
       ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
       ptsToU32 (ab 0 + 92#64) .full counter ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 14
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 serPtr,
         .int .w64 rkPtr, .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr,
         .int .w64 (BitVec.ofNat 64 cap)]) :
    (ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
     ptsToU32 (ab 0 + 92#64) .full counter ∗
     ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab 0 + 96#64) 112 ∗ ptsToUninit (ab 0 + 208#64) 24 ∗
     m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
       (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 7
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 (prevCounter.zeroExtend 64),
       .int .w64 rkPtr, .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr,
       .int .w64 18446744073709551615#64] := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  let hdr := wrHdr rkPtr ctTmpPtr pqTmpPtr counter prevCounter ct.length pqMsg.length
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
    smNew_wireLen_le hdr ct.length pqMsg.length rfl rfl
      (by simp [hdr, hpqNz]) (fun _ hs => by cases hs)
  set wireLen := protoWireSignalMessageEncodedLen hdr
  set cap := wireLen + 9
  have hcap_le : cap ≤ ct.length + pqMsg.length + 144 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    0 0 (by decide) (by decide) (by omega) hphys hslots
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B7: populate ProtoWireSignalMessageAt at ab 0 + 96, call encoded_len
  prog_alloca_split (ab 0 + 96#64) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 4, 4, 4, 4]
  sm_enter_cut wrL1
  prog_steps
  refine wr_materialize_call (addr := ab 0 + 96#64 + 80#64) (len := 16)
    (R := ptsToU64 (ab 0 + 96#64) .full 33#64 ∗
          ptsToU64 (ab 0 + 96#64 + 8#64) .full rkPtr ∗
          ptsToU64 (ab 0 + 96#64 + 16#64) .full 33#64 ∗
          ptsToU64 (ab 0 + 96#64 + 24#64) .full (BitVec.ofNat 64 ct.length) ∗
          ptsToU64 (ab 0 + 96#64 + 32#64) .full ctTmpPtr ∗
          ptsToU64 (ab 0 + 96#64 + 40#64) .full (BitVec.ofNat 64 ct.length) ∗
          ptsToU64 (ab 0 + 96#64 + 48#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (ab 0 + 96#64 + 56#64) .full pqTmpPtr ∗
          ptsToU64 (ab 0 + 96#64 + 64#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (ab 0 + 96#64 + 72#64) .full 18446744073709551615#64 ∗
          ptsToU32 (ab 0 + 96#64 + 96#64) .full 1#32 ∗
          ptsToU32 (ab 0 + 96#64 + 100#64) .full counter ∗
          ptsToU32 (ab 0 + 96#64 + 104#64) .full 1#32 ∗
          ptsToU32 (ab 0 + 96#64 + 108#64) .full prevCounter ∗
          ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
          ptsToU32 (ab 0 + 92#64) .full counter ∗
          ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
          ptsToUninit (ab 0 + 208#64) 24 ∗
          m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
            (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
          frameP)
    (by sep_perm) fun addrTail16 haddrTail16 => ?_
  have hhdr_at : (ptsToU64 (ab 0 + 96#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 96#64 + 8#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 96#64 + 16#64) .full 33#64 ∗
      ptsToU64 (ab 0 + 96#64 + 24#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 96#64 + 32#64) .full ctTmpPtr ∗
      ptsToU64 (ab 0 + 96#64 + 40#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 96#64 + 48#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 96#64 + 56#64) .full pqTmpPtr ∗
      ptsToU64 (ab 0 + 96#64 + 64#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (ab 0 + 96#64 + 72#64) .full 18446744073709551615#64 ∗
      ptsTo (ab 0 + 96#64 + 80#64) .full addrTail16 ∗
      ptsToU32 (ab 0 + 96#64 + 96#64) .full 1#32 ∗
      ptsToU32 (ab 0 + 96#64 + 100#64) .full counter ∗
      ptsToU32 (ab 0 + 96#64 + 104#64) .full 1#32 ∗
      ptsToU32 (ab 0 + 96#64 + 108#64) .full prevCounter) ⊢
      ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    have h1 := smNew_pack_optSlot_some (ab 0 + 96#64) rkPtr 33 (by bv_omega) (by decide)
    have h2 := smNew_pack_optSlot_some (ab 0 + 96#64 + 0x18#64) ctTmpPtr ct.length
      (by bv_omega) (by omega)
    have h3 := smNew_pack_optSlot_some (ab 0 + 96#64 + 0x30#64) pqTmpPtr pqMsg.length
      (by bv_omega) (by omega)
    have h4 := smNew_pack_optSlot_none_bytes (ab 0 + 96#64 + 0x48#64) addrTail16
      (by bv_omega) haddrTail16
    have h5 : (ptsToU32 (ab 0 + 96#64 + 0x60#64) .full 1#32 ∗
        ptsToU32 (ab 0 + 96#64 + 0x60#64 + 4#64) .full counter) ⊢
        LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.OptU32WordAt (ab 0 + 96#64 + 0x60#64) .full (some counter) := by
      rw [← smNew_u32_pair_of_pack]; exact smNew_pack_optU32 (ab 0 + 96#64 + 0x60#64) counter (by bv_omega)
    have h6 : (ptsToU32 (ab 0 + 96#64 + 0x68#64) .full 1#32 ∗
        ptsToU32 (ab 0 + 96#64 + 0x68#64 + 4#64) .full prevCounter) ⊢
        LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.OptU32WordAt (ab 0 + 96#64 + 0x68#64) .full (some prevCounter) := by
      rw [← smNew_u32_pair_of_pack]; exact smNew_pack_optU32 (ab 0 + 96#64 + 0x68#64) prevCounter (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord] at h1 h2 h3 h4 h5 h6 ⊢
    sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 96#64) .full 33#64 ∗
     ptsToU64 (ab 0 + 96#64 + 8#64) .full rkPtr ∗
     ptsToU64 (ab 0 + 96#64 + 16#64) .full 33#64 ∗
     ptsToU64 (ab 0 + 96#64 + 24#64) .full (BitVec.ofNat 64 ct.length) ∗
     ptsToU64 (ab 0 + 96#64 + 32#64) .full ctTmpPtr ∗
     ptsToU64 (ab 0 + 96#64 + 40#64) .full (BitVec.ofNat 64 ct.length) ∗
     ptsToU64 (ab 0 + 96#64 + 48#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsToU64 (ab 0 + 96#64 + 56#64) .full pqTmpPtr ∗
     ptsToU64 (ab 0 + 96#64 + 64#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsToU64 (ab 0 + 96#64 + 72#64) .full 18446744073709551615#64 ∗
     ptsTo (ab 0 + 96#64 + 80#64) .full addrTail16 ∗
     ptsToU32 (ab 0 + 96#64 + 96#64) .full 1#32 ∗
     ptsToU32 (ab 0 + 96#64 + 100#64) .full counter ∗
     ptsToU32 (ab 0 + 96#64 + 104#64) .full 1#32 ∗
     ptsToU32 (ab 0 + 96#64 + 108#64) .full prevCounter) ∗ _) ?_
  refine wr_sep_apply_left hhdr_at ?_
  prog_ext_call! (hcalls.encLen (ab 0 + 96#64) .full hdr) => encLen1
  · wr_norm_call; exact ⟨trivial, by omega⟩
  wr_norm_call
  refine wr_elim_pure_post fun henc1 => ?_
  subst henc1
  prog_steps_block
  -- B74 -> B8: wireLen + 1 does not overflow u64
  rw [show ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 wireLen) 1#64 = false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not, Nat.not_le]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change wireLen + 1 < 2 ^ 64; omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  -- B8 -> B9: (wireLen + 9).ult (wireLen + 1) = false
  rw [show ((BitVec.ofNat 64 wireLen + 9#64).ult (BitVec.ofNat 64 wireLen + 1#64)) = false by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]; bv_omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B9 -> B12: (wireLen + 9) < 2^63
  sm_enter_cut wrL1
  prog_steps
  have hcap_eq : BitVec.ofNat 64 wireLen + 9#64 = BitVec.ofNat 64 cap := by
    simp [cap, BitVec.ofNat_add]
  rw [hcap_eq, show (BitVec.ofNat 64 cap &&& 9223372036854775808#64 == 0#64) = true by
    rw [beq_iff_eq]
    have hbit : ∀ i : Fin 64, i.val ≠ 63 → (9223372036854775808#64).getLsbD i.val = false := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h63 : i = 63
    · rw [h63, smNew_ofNat64_getLsbD63_false hcap63]; rfl
    · rw [hbit ⟨i, hi⟩ h63, Bool.and_false]]
  simp only [↓reduceIte]
  -- B12: shim, alloc serPtr (size = cap)
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! hcalls.shim => _
  prog_steps
  prog_ext_call! (hcalls.alloc
      (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
      (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length)) => serPtr
  · wr_norm_call
    exact ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
      by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
      by rw [hcap_toNat]; simpa [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz] using hbud.paCap,
      by rw [hcap_toNat]; simpa [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz] using hbud.saCap⟩
  wr_norm_call; simp only [hcap_toNat]
  refine wr_elim_pure_post fun ⟨hserNe, _, _, hserBd⟩ => ?_
  prog_steps
  prog_branch
  -- B13: init VecU8CapOwn at ab 0 + 208 with [versionByte ver], store prevCounter & pqLen
  prog_alloca_split (ab 0 + 208#64) into [8, 8, 8]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit serPtr cap ∗ _) ?_
  refine wr_sep_apply_left (by
    rw [show cap = 1 + (cap - 1) by omega, ptsToUninit_add (by omega : 1 + (cap - 1) ≤ 2 ^ 64)]
    exact Entails.refl _) ?_
  sm_enter_cut wrL1
  prog_steps
  -- Pack VecU8CapOwn (ab 0 + 208) serPtr cap [versionByte ver]
  have hvec0 : (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
      ptsToU64 (ab 0 + 208#64 + 16#64) .full 1#64 ∗
      ptsToU8 serPtr .full (versionByte ver) ∗
      ptsToUninit (serPtr + 1#64) (cap - 1)) ⊢
      VecU8CapOwn (ab 0 + 208#64) serPtr cap [versionByte ver] :=
    smNew_init_vec0 (ab 0 + 208#64) serPtr cap ver (by bv_omega) (by omega) hcap63 hserNe hserBd
  rw [smNew_versionByte_eq ver]
  rw [show Val.encodeLE MemW.w8 (Val.int W.w8 (versionByte ver)) = [versionByte ver] from rfl]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full 1#64 ∗
     ptsToU8 serPtr .full (versionByte ver) ∗
     ptsToUninit (serPtr + 1#64) (cap - 1)) ∗ _) ?_
  refine wr_sep_apply_left hvec0 ?_
  -- Second encoded_len call in B13
  prog_ext_call! (hcalls.encLen (ab 0 + 96#64) .full hdr) => encLen2
  · wr_norm_call; exact ⟨trivial, by omega⟩
  wr_norm_call
  refine wr_elim_pure_post fun henc2 => ?_
  subst henc2
  prog_steps_block
  -- wireLen ≤ 2^63 - 2 -> branch to B14
  rw [show (9223372036854775806#64).ult (BitVec.ofNat 64 wireLen) = false by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]; bv_omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans (by sep_perm) (hcont serPtr hserNe hserBd)

private theorem wr_open_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) :=
  Entails.trans (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_open_push1 vecPtr bufPtr cap bs hle)
    (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)

private theorem wr_open_copy (vecPtr bufPtr : BitVec 64) (cap n : Nat) (bs : List (BitVec 8))
    (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) :=
  Entails.trans (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_open_copy vecPtr bufPtr cap n bs hle)
    (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)

private theorem wr_split_vec_after_encVar (vecPtr bufPtr : BitVec 64) (cap n : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
     ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo bufPtr .full bs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) := by
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  rw [LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.uninit_split_at bufPtr bs.length n cap hle hbd]
  sep_perm

private theorem wr_b14_to_b21 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter : BitVec 32)
    (ctLen pqLen cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64)
    (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hcap63 : cap < 2 ^ 63)
    (hlen : 1 + (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64).length + 33) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)).length) + 1 ≤ cap)
    (hcalls : WrCalls F m ext)
    (hcont :
      let bs := [versionByte ver] ++ [10#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64 ++
        srk.serialize ++ [16#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)
      (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
       ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsTo serPtr .full bs ∗
       ptsToUninit (serPtr + BitVec.ofNat 64 bs.length) 1 ∗
       ptsToUninit (serPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       ptsTo rkPtr .full srk.serialize ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqLen) ∗
       ptsToU32 (ab 0 + 92#64) .full counter ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 21
        [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 ctLen), .int .w64 33#64,
         .int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 rkPtr, .int .w64 (ab 0 + 288#64),
         .int .w64 ctTmpPtr]) :
    (VecU8CapOwn (ab 0 + 208#64) serPtr cap [versionByte ver] ∗
     ptsTo rkPtr .full srk.serialize ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqLen) ∗
     ptsToU32 (ab 0 + 92#64) .full counter ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 14
      [.int .w64 (BitVec.ofNat 64 ctLen), .int .w64 33#64, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 sretPtr, .int .w64 serPtr,
       .int .w64 rkPtr, .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr,
       .int .w64 (BitVec.ofNat 64 cap)] := by
  have hrkLen : srk.serialize.length = 33 := smNew_pkSer_len srk
  have hab208_bd : (ab 0 + 208#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  -- B14: cap != 1 -> B15 (push tag 0x0a)
  sm_enter_cut wrL1
  prog_steps
  rw [show (BitVec.ofNat 64 cap == 1#64) = false from
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.cap_ne_len_of_lt (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B15 -> B16: push 0x0a, call encode_varint(33)
  refine wr_sep_apply_left (wr_open_push1 (ab 0 + 208#64) serPtr cap [versionByte ver] (by simp; omega)) ?_
  sm_enter_cut wrL1
  prog_steps
  set b1 : List (BitVec 8) := [versionByte ver] ++ [10#8]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 ([versionByte ver].length + 1)) ∗
     ptsTo serPtr .full [versionByte ver] ∗
     ptsTo (serPtr + BitVec.ofNat 64 [versionByte ver].length) .full [10#8] ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 ([versionByte ver].length + 1)) (cap - ([versionByte ver].length + 1))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_push1
    (ab 0 + 208#64) serPtr cap [versionByte ver] 10#8 hab208_bd (by simp; omega) hcap63 hserNe hserBd) ?_
  prog_ext_call! (hcalls.encVar 33#64 (ab 0 + 208#64) serPtr cap b1) => _
  · wr_norm_call; exact ⟨trivial, trivial, by simp [b1]; omega⟩
  set b2 : List (BitVec 8) := b1 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64
  have hb2_len : b2.length = 2 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64).length := by
    simp [b2, b1]; omega
  -- Split uninit for copy(33) of srk.serialize
  refine wr_sep_apply_left (wr_split_vec_after_encVar (ab 0 + 208#64) serPtr cap srk.serialize.length b2 (by omega) hserBd) ?_
  prog_steps
  -- cap - b2.length >= 33 -> B17 (memcpy srk.serialize)
  rw [show (BitVec.ofNat 64 cap - BitVec.ofNat 64 b2.length).ult 33#64 = false by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]; bv_omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy (serPtr + BitVec.ofNat 64 b2.length) rkPtr .full srk.serialize) => _mcRk
  · wr_norm_call; exact ⟨trivial, trivial, by simp [hrkLen], by bv_omega, by rw [hrkLen]; exact hrkBd⟩
  prog_steps
  -- Close copy(srk.serialize) -> b3
  set b3 : List (BitVec 8) := b2 ++ srk.serialize
  have hb3_len : b3.length = b2.length + 33 := by simp [b3, hrkLen]
  have hb3_bv : BitVec.ofNat 64 b2.length + 33#64 = BitVec.ofNat 64 b3.length := by
    rw [hb3_len, BitVec.ofNat_add]
  rw [hb3_bv]
  refine Entails.trans (by rw [hrkLen, ← hb3_len]; sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (b2.length + srk.serialize.length)) ∗
     ptsTo serPtr .full b2 ∗
     ptsTo (serPtr + BitVec.ofNat 64 b2.length) .full srk.serialize ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (b2.length + srk.serialize.length))
       (cap - (b2.length + srk.serialize.length))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_copy
    (ab 0 + 208#64) serPtr cap b2 srk.serialize hab208_bd (by omega) (by omega) hcap63 hserNe hserBd) ?_
  -- Field 2 (counter): cap != b3.length -> push 0x10 (16#8), encode_varint(counter)
  rw [show (BitVec.ofNat 64 cap == BitVec.ofNat 64 b3.length) = false from
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.cap_ne_len_of_lt (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine wr_sep_apply_left (wr_open_push1 (ab 0 + 208#64) serPtr cap b3 (by omega)) ?_
  sm_enter_cut wrL1
  prog_steps
  set b4 : List (BitVec 8) := b3 ++ [16#8]
  have hb4_len : b4.length = b3.length + 1 := by simp [b4]
  have hb4_bv : BitVec.ofNat 64 b3.length + 1#64 = BitVec.ofNat 64 (b3.length + 1) := by
    rw [BitVec.ofNat_add]
  rw [hb4_bv]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (b3.length + 1)) ∗
     ptsTo serPtr .full b3 ∗
     ptsTo (serPtr + BitVec.ofNat 64 b3.length) .full [16#8] ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (b3.length + 1)) (cap - (b3.length + 1))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_push1
    (ab 0 + 208#64) serPtr cap b3 16#8 hab208_bd (by omega) hcap63 hserNe hserBd) ?_
  prog_ext_call! (hcalls.encVar (counter.zeroExtend 64) (ab 0 + 208#64) serPtr cap b4) => _
  · wr_norm_call; exact ⟨trivial, trivial, by omega⟩
  set b5 : List (BitVec 8) := b4 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)
  have hb5_len : b5.length = b4.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)).length := by
    simp [b5]
  refine wr_sep_apply_left (wr_split_vec_after_encVar (ab 0 + 208#64) serPtr cap 1 b5 (by omega) hserBd) ?_
  prog_steps
  rw [show (BitVec.ofNat 64 cap == BitVec.ofNat 64 b5.length) = false from
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.cap_ne_len_of_lt (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans (by sep_perm) hcont

private theorem wr_b21_to_b27 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (prevCounter : BitVec 32) (ct : List (BitVec 8)) (bs0 : List (BitVec 8))
    (pqLen cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64)
    (hctTmpBd : ctTmpPtr.toNat + ct.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hcap63 : cap < 2 ^ 63) (hctNz : ct.length ≠ 0) (hpq63 : pqLen < 2 ^ 63)
    (hlen : bs0.length + (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64)).length) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)).length + ct.length) + 1 ≤ cap)
    (hcalls : WrCalls F m ext)
    (hcont :
      let bs := bs0 ++ [24#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64) ++
        [34#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length) ++ ct
      (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
       ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsTo serPtr .full bs ∗
       ptsToUninit (serPtr + BitVec.ofNat 64 bs.length) 1 ∗
       ptsToUninit (serPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
       ptsTo ctTmpPtr .full ct ∗
       ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 27
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 pqLen),
         .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr, .int .w64 (BitVec.ofNat 64 bs.length)]) :
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 bs0.length) ∗
     ptsTo serPtr .full bs0 ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 bs0.length) 1 ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (bs0.length + 1)) (cap - (bs0.length + 1)) ∗
     ptsTo ctTmpPtr .full ct ∗
     ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 21
      [.int .w64 (BitVec.ofNat 64 bs0.length), .int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64,
       .int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 sretPtr,
       .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 rkPtr, .int .w64 (ab 0 + 288#64),
       .int .w64 ctTmpPtr] := by
  have hab208_bd : (ab 0 + 208#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B21: push 0x18 (24#8), call encode_varint(prevCounter)
  sm_enter_cut wrL1
  prog_steps
  set b1 : List (BitVec 8) := bs0 ++ [24#8]
  have hb1_len : b1.length = bs0.length + 1 := by simp [b1]
  have hb1_bv : BitVec.ofNat 64 bs0.length + 1#64 = BitVec.ofNat 64 (bs0.length + 1) := by
    rw [BitVec.ofNat_add]
  rw [hb1_bv]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (bs0.length + 1)) ∗
     ptsTo serPtr .full bs0 ∗
     ptsTo (serPtr + BitVec.ofNat 64 bs0.length) .full [24#8] ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (bs0.length + 1)) (cap - (bs0.length + 1))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_push1
    (ab 0 + 208#64) serPtr cap bs0 24#8 hab208_bd (by omega) hcap63 hserNe hserBd) ?_
  prog_ext_call! (hcalls.encVar (prevCounter.zeroExtend 64) (ab 0 + 208#64) serPtr cap b1) => _
  · wr_norm_call; exact ⟨trivial, trivial, by omega⟩
  set b2 : List (BitVec 8) := b1 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64)
  have hb2_len : b2.length = b1.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64)).length := by
    simp [b2]
  -- Field 4 (ciphertext): cap != b2.length -> B22 (push 0x22 = 34#8, encode_varint ct.length)
  refine wr_sep_apply_left (wr_split_vec_after_encVar (ab 0 + 208#64) serPtr cap 1 b2 (by omega) hserBd) ?_
  prog_steps
  rw [show (BitVec.ofNat 64 cap == BitVec.ofNat 64 b2.length) = false from
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.cap_ne_len_of_lt (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  set b3 : List (BitVec 8) := b2 ++ [34#8]
  have hb3_len : b3.length = b2.length + 1 := by simp [b3]
  have hb3_bv : BitVec.ofNat 64 b2.length + 1#64 = BitVec.ofNat 64 (b2.length + 1) := by
    rw [BitVec.ofNat_add]
  rw [hb3_bv]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (b2.length + 1)) ∗
     ptsTo serPtr .full b2 ∗
     ptsTo (serPtr + BitVec.ofNat 64 b2.length) .full [34#8] ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (b2.length + 1)) (cap - (b2.length + 1))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_push1
    (ab 0 + 208#64) serPtr cap b2 34#8 hab208_bd (by omega) hcap63 hserNe hserBd) ?_
  prog_ext_call! (hcalls.encVar (BitVec.ofNat 64 ct.length) (ab 0 + 208#64) serPtr cap b3) => _
  · wr_norm_call; exact ⟨trivial, trivial, by omega⟩
  set b4 : List (BitVec 8) := b3 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)
  have hb4_len : b4.length = b3.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)).length := by
    simp [b4]
  -- Split uninit for copy(ct.length) of ct
  refine wr_sep_apply_left (wr_split_vec_after_encVar (ab 0 + 208#64) serPtr cap ct.length b4 (by omega) hserBd) ?_
  prog_steps
  -- cap - b4.length >= ct.length -> B23 (memcpy ct)
  rw [show (BitVec.ofNat 64 cap - BitVec.ofNat 64 b4.length).ult (BitVec.ofNat 64 ct.length) = false by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]; bv_omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  -- B23: ct.length != 0 -> B24 (memcpy ct)
  rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy (serPtr + BitVec.ofNat 64 b4.length) ctTmpPtr .full ct) => _mcCt
  · wr_norm_call; exact ⟨trivial, trivial, by rw [hct_toNat], by bv_omega, hctTmpBd⟩
  prog_steps
  -- Close copy(ct) -> b5
  set b5 : List (BitVec 8) := b4 ++ ct
  have hb5_len : b5.length = b4.length + ct.length := by simp [b5]
  have hb5_bv : BitVec.ofNat 64 b4.length + BitVec.ofNat 64 ct.length = BitVec.ofNat 64 b5.length := by
    rw [hb5_len, BitVec.ofNat_add]
  rw [hb5_bv]
  refine Entails.trans (by rw [← hb5_len]; sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (b4.length + ct.length)) ∗
     ptsTo serPtr .full b4 ∗
     ptsTo (serPtr + BitVec.ofNat 64 b4.length) .full ct ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (b4.length + ct.length)) (cap - (b4.length + ct.length))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_copy
    (ab 0 + 208#64) serPtr cap b4 ct hab208_bd (by omega) (by omega) hcap63 hserNe hserBd) ?_
  -- B25: pqLen + 1 != 0 -> B26
  rw [smNew_add_one_ne_zero pqLen hpq63]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  -- B26: open push1 on b5, cap != b5.length -> B27
  refine wr_sep_apply_left (wr_open_push1 (ab 0 + 208#64) serPtr cap b5 (by omega)) ?_
  prog_steps
  rw [show (BitVec.ofNat 64 cap == BitVec.ofNat 64 b5.length) = false from
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.cap_ne_len_of_lt (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans (by sep_perm) hcont

private theorem wr_b27_to_b30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (sretPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (pqMsg bs0 : List (BitVec 8)) (ctLen cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64)
    (hpqTmpBd : pqTmpPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hcap63 : cap < 2 ^ 63) (hpqNz : pqMsg.length ≠ 0)
    (hlen : bs0.length + 1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length)).length +
      pqMsg.length ≤ cap)
    (hcalls : WrCalls F m ext)
    (hcont :
      let bs := bs0 ++ [42#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg
      (VecU8CapOwn (ab 0 + 208#64) serPtr cap bs ∗
       ptsTo pqTmpPtr .full pqMsg ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 30
        [.int .w64 (BitVec.ofNat 64 ctLen), .int .w64 33#64, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
         .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr, .int .w64 (BitVec.ofNat 64 bs.length)]) :
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 bs0.length) ∗
     ptsTo serPtr .full bs0 ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 bs0.length) 1 ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (bs0.length + 1)) (cap - (bs0.length + 1)) ∗
     ptsTo pqTmpPtr .full pqMsg ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 27
      [.int .w64 (BitVec.ofNat 64 ctLen), .int .w64 33#64, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length),
       .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr, .int .w64 (BitVec.ofNat 64 bs0.length)] := by
  have hab208_bd : (ab 0 + 208#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B27: push 0x2a (42#8), call encode_varint(pqMsg.length)
  sm_enter_cut wrL1
  prog_steps
  set b1 : List (BitVec 8) := bs0 ++ [42#8]
  have hb1_len : b1.length = bs0.length + 1 := by simp [b1]
  have hb1_bv : BitVec.ofNat 64 bs0.length + 1#64 = BitVec.ofNat 64 (bs0.length + 1) := by
    rw [BitVec.ofNat_add]
  rw [hb1_bv]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (bs0.length + 1)) ∗
     ptsTo serPtr .full bs0 ∗
     ptsTo (serPtr + BitVec.ofNat 64 bs0.length) .full [42#8] ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (bs0.length + 1)) (cap - (bs0.length + 1))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_push1
    (ab 0 + 208#64) serPtr cap bs0 42#8 hab208_bd (by omega) hcap63 hserNe hserBd) ?_
  prog_ext_call! (hcalls.encVar (BitVec.ofNat 64 pqMsg.length) (ab 0 + 208#64) serPtr cap b1) => _
  · wr_norm_call; exact ⟨trivial, trivial, by omega⟩
  set b2 : List (BitVec 8) := b1 ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length)
  have hb2_len : b2.length = b1.length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length)).length := by
    simp [b2]
  -- Split uninit for copy(pqMsg.length) of pqMsg
  refine wr_sep_apply_left (wr_split_vec_after_encVar (ab 0 + 208#64) serPtr cap pqMsg.length b2 (by omega) hserBd) ?_
  prog_steps
  -- cap - b2.length >= pqMsg.length -> B28 -> B29 (memcpy pqMsg) -> B30
  rw [show (BitVec.ofNat 64 cap - BitVec.ofNat 64 b2.length).ult (BitVec.ofNat 64 pqMsg.length) = false by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]; bv_omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B28: pqMsg.length != 0 -> B29 (memcpy pqMsg) -> B30
  sm_enter_cut wrL1
  prog_steps
  rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy (serPtr + BitVec.ofNat 64 b2.length) pqTmpPtr .full pqMsg) => _mcPq
  · wr_norm_call; exact ⟨trivial, trivial, by rw [hpq_toNat], by bv_omega, hpqTmpBd⟩
  prog_steps_block
  set b3 : List (BitVec 8) := b2 ++ pqMsg
  have hb3_len : b3.length = b2.length + pqMsg.length := by simp [b3]
  have hb3_bv : BitVec.ofNat 64 b2.length + BitVec.ofNat 64 pqMsg.length = BitVec.ofNat 64 b3.length := by
    rw [hb3_len, BitVec.ofNat_add]
  rw [hb3_bv]
  refine Entails.trans (by rw [← hb3_len]; sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 (b2.length + pqMsg.length)) ∗
     ptsTo serPtr .full b2 ∗
     ptsTo (serPtr + BitVec.ofNat 64 b2.length) .full pqMsg ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (b2.length + pqMsg.length)) (cap - (b2.length + pqMsg.length))) ∗ _) ?_
  refine wr_sep_apply_left (LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.vecU8CapOwn_close_copy
    (ab 0 + 208#64) serPtr cap b2 pqMsg hab208_bd (by omega) (by omega) hcap63 hserNe hserBd) ?_
  exact Entails.trans (by sep_perm) hcont

private theorem wr_b30_to_b34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (macKeyPtr localIkPtr remoteIkPtr sretPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (dqMac dqLik dqRik : Dfrac)
    (macKey : BitVec 256) (content : List (BitVec 8))
    (localIk remoteIk : IdentityKey)
    (ctLen pqLen physAvail slotsAvail cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64)
    (hmacBd : macKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hctNz : ctLen ≠ 0) (hpqNz : pqLen ≠ 0)
    (hlenMax : ctLen + pqLen + 256 ≤ MAX_MALLOC_REQ)
    (hcap_eq : content.length + 8 = cap) (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (hcalls : WrCalls F m ext)
    (hcont :
      let mac := computeMac F localIk remoteIk macKey content
      (ptsTo serPtr .full (content ++ mac) ∗
       IdentityKeyAt localIkPtr dqLik localIk ∗
       IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
       ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
       ptsToU64 (ab 0 + 232#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
       ptsToU64 (ab 0 + 232#64 + 8#64) .full (word64OfBytesLE mac 0) ∗
       ptsToUninit (ab 0 + 232#64 + 16#64) 32 ∗
       m.Heap (computeMacPhysAfter
                (physAvail - mallocPhysCost 33 - mallocPhysCost ctLen - mallocPhysCost pqLen - mallocPhysCost cap))
              (computeMacSlotsAfter
                (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ctLen - mallocSlotsCost pqLen - mallocSlotsCost cap)) ∗
       ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
       ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
       ptsToU64 (ab 0 + 56#64) .full localIkPtr ∗
       ptsToU64 (ab 0 + 64#64) .full remoteIkPtr ∗
       ptsToU64 (ab 0 + 72#64) .full macKeyPtr ∗
       ptsToU64 (ab 0 + 80#64) .full 32#64 ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 34
        [.int .w64 (BitVec.ofNat 64 ctLen), .int .w64 33#64, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 sretPtr, .int .w64 serPtr,
         .int .w64 (BitVec.ofNat 64 cap), .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr]) :
    (VecU8CapOwn (ab 0 + 208#64) serPtr cap content ∗
     ptsToUninit (ab 0 + 232#64) 48 ∗
     ptsToU64 (ab 0 + 56#64) .full localIkPtr ∗
     ptsToU64 (ab 0 + 64#64) .full remoteIkPtr ∗
     ptsToU64 (ab 0 + 72#64) .full macKeyPtr ∗
     ptsToU64 (ab 0 + 80#64) .full 32#64 ∗
     IdentityKeyAt localIkPtr dqLik localIk ∗
     IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
     ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
     m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost ctLen - mallocPhysCost pqLen -
              mallocPhysCost cap)
            (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ctLen - mallocSlotsCost pqLen -
              mallocSlotsCost cap) ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 30
      [.int .w64 (BitVec.ofNat 64 ctLen), .int .w64 33#64, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqLen), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 pqLen),
       .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr, .int .w64 (BitVec.ofNat 64 content.length)] := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hcap63 : cap < 2 ^ 63 := by omega
  have hab208_bd : (ab 0 + 208#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hbud := smNew_budgets_ok ctLen pqLen cap physAvail slotsAvail
    0 0 (by decide) (by decide) hcap_le hphys hslots
  -- B30: open VecU8CapOwn for append(8), call compute_mac
  refine wr_sep_apply_left (wr_open_copy (ab 0 + 208#64) serPtr cap 8 content (by omega)) ?_
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.mac (ab 0 + 232#64) localIkPtr remoteIkPtr macKeyPtr serPtr
      dqLik dqRik dqMac .full localIk remoteIk macKey content
      (physAvail - mallocPhysCost 33 - mallocPhysCost ctLen - mallocPhysCost pqLen - mallocPhysCost cap)
      (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ctLen - mallocSlotsCost pqLen - mallocSlotsCost cap))
      => _macRes
  · wr_norm_call
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      by bv_omega, hmacBd, by omega, by omega,
      by have := hbud.paMac; simp only [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this; omega,
      by have := hbud.saMac; simp only [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this; omega⟩
  set mac := computeMac F localIk remoteIk macKey content
  have hmac8 : mac.length = 8 := computeMac_length F localIk remoteIk macKey content
  rw [smNew_ptsToU64_of_len8 (ab 0 + 232#64 + 8#64) mac hmac8]
  prog_steps
  -- B30 -> B31: resultOkNeg2Word + 2 == 0
  rw [show (LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word + 2#64 != 0#64) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B31 -> B32: cap - content.length > 7
  sm_enter_cut wrL1
  prog_steps
  rw [show (BitVec.ofNat 64 cap - BitVec.ofNat 64 content.length).ule 7#64 = false by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le]; bv_omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B32: store 8B MAC word at serPtr + content.length, cap <= content.length + 8 -> B34
  sm_enter_cut wrL1
  prog_steps
  have hmac_merge : (ptsTo serPtr .full content ∗
      ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full (word64OfBytesLE mac 0) ∗
      ptsToUninit (serPtr + BitVec.ofNat 64 (content.length + 8)) (cap - (content.length + 8))) ⊢
      ptsTo serPtr .full (content ++ mac) := by
    rw [← smNew_ptsToU64_of_len8 _ mac hmac8,
      show cap - (content.length + 8) = 0 by omega, AtomSep.ptsToUninit_zero]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo serPtr .full content ∗ ptsTo (serPtr + BitVec.ofNat 64 content.length) .full mac) ?_
    rw [← ptsTo_append (by omega : content.length + mac.length ≤ 2 ^ 64)]
    exact Entails.refl _
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo serPtr .full content ∗
     ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full (word64OfBytesLE mac 0) ∗
     ptsToUninit (serPtr + BitVec.ofNat 64 (content.length + 8)) (cap - (content.length + 8))) ∗ _) ?_
  refine wr_sep_apply_left hmac_merge ?_
  have hcap_bv : BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 cap := by
    rw [← hcap_eq, BitVec.ofNat_add]
  rw [hcap_bv, show (BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 cap) = true by simp [BitVec.ule]]
  simp only [↓reduceIte]
  exact Entails.trans (by sep_perm) hcont

private theorem wr_b34_to_b49 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (ctPtr pqMsgPtr sretPtr ctTmpPtr pqTmpPtr serPtr : BitVec 64)
    (dqCt dqPq : Dfrac) (ct pqMsg : List (BitVec 8))
    (physAvail slotsAvail cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hlenMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ)
    (hcap_le : cap ≤ ct.length + pqMsg.length + 256)
    (hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail)
    (hcalls : WrCalls F m ext)
    (hcont : ∀ (ctOutPtr pqOutPtr : BitVec 64),
      ctOutPtr ≠ 0#64 → ctOutPtr.toNat + ct.length ≤ 2 ^ 64 →
      pqOutPtr ≠ 0#64 → pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64 →
      (ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
       ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
       ptsTo ctPtr dqCt ct ∗ ptsTo pqMsgPtr dqPq pqMsg ∗
       ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗
       ptsToU64 (ab 0 + 24#64) .full ctPtr ∗
       m.Heap (computeMacPhysAfter
                (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap) -
                mallocPhysCost ct.length - mallocPhysCost pqMsg.length)
              (computeMacSlotsAfter
                (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap) -
                mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length) ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 49
        [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
         .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 serPtr,
         .int .w64 (BitVec.ofNat 64 cap), .int .w64 pqOutPtr, .int .w64 ctTmpPtr, .int .w64 ctOutPtr]) :
    (ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗
     ptsToU64 (ab 0 + 24#64) .full ctPtr ∗
     ptsTo ctPtr dqCt ct ∗
     ptsTo pqMsgPtr dqPq pqMsg ∗
     m.Heap (computeMacPhysAfter
              (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap))
            (computeMacSlotsAfter
              (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap)) ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 34
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 serPtr,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 (ab 0 + 288#64), .int .w64 ctTmpPtr] := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    0 0 (by decide) (by decide) hcap_le hphys hslots
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpq_toNat : (BitVec.ofNat 64 pqMsg.length).toNat = pqMsg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- B34: ct.length != 0 -> B35 (shim, alloc ctOutPtr) -> B36 (memcpy ct -> ctOutPtr)
  sm_enter_cut wrL1
  prog_steps
  rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_ext_call! hcalls.shim => _
  prog_steps
  prog_ext_call! (hcalls.alloc
      (computeMacPhysAfter
        (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap))
      (computeMacSlotsAfter
        (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap)))
      => ctOutPtr
  · wr_norm_call
    exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; omega,
      by decide, by rw [hct_toNat]; change 1 ≤ ct.length; omega,
      by rw [hct_toNat]; have := hbud.paOutCt; simp only [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this; exact this,
      by rw [hct_toNat]; have := hbud.saOutCt; simp only [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this; exact this⟩
  wr_norm_call; simp only [hct_toNat]
  refine wr_elim_pure_post fun ⟨hctOutNe, _, _, hctOutBd⟩ => ?_
  prog_steps
  prog_branch
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy ctOutPtr ctPtr dqCt ct) => _mcCtOut
  · wr_norm_call; exact ⟨trivial, trivial, by rw [hct_toNat], hctOutBd, hctNw⟩
  prog_steps
  -- B36 -> B37: pqMsg.length != 0 -> shim, alloc pqOutPtr -> B38 (memcpy pqMsg -> pqOutPtr) -> B49
  rw [smNew_ofNat_ne_zero pqMsg.length (by omega) hpqNz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_ext_call! hcalls.shim => _
  prog_steps
  prog_ext_call! (hcalls.alloc
      (computeMacPhysAfter
        (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap) -
        mallocPhysCost ct.length)
      (computeMacSlotsAfter
        (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap) -
        mallocSlotsCost ct.length))
      => pqOutPtr
  · wr_norm_call
    exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; omega,
      by decide, by rw [hpq_toNat]; change 1 ≤ pqMsg.length; omega,
      by rw [hpq_toNat]; have := hbud.paOutPq; simp only [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this; exact this,
      by rw [hpq_toNat]; have := hbud.saOutPq; simp only [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this; exact this⟩
  wr_norm_call; simp only [hpq_toNat]
  refine wr_elim_pure_post fun ⟨hpqOutNe, _, _, hpqOutBd⟩ => ?_
  prog_steps
  prog_branch
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.memcpy pqOutPtr pqMsgPtr dqPq pqMsg) => _mcPqOut
  · wr_norm_call; exact ⟨trivial, trivial, by rw [hpq_toNat], hpqOutBd, hpqNw⟩
  dsimp only [wpOps, wpTerm, envGetList, List.getD, List.map]
  exact Entails.trans (by sep_perm) (hcont ctOutPtr pqOutPtr hctOutNe hctOutBd hpqOutNe hpqOutBd)

private theorem wr_bupd_call {P P' : SepProp}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hb : P ⊢ |==> P')
    (hcont : P' ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hb
    (Entails.trans (AtomSep.bupd_mono hcont)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall MidProg.empty ext cfg ab
        (fun o _ => onExit o) sym cc argVars rest env k).elim_bupd)

private theorem wr_bupd_ptsTo_call {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hlen : bs.length = len)
    (hpull : P ⊢ ptsTo addr .full bs ∗ R)
    (hcont : (ptsToUninit addr len ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  have h1 : ptsTo addr .full bs ⊢ |==> ptsToUninit addr len := by
    rw [← hlen]; exact ptsTo_uninit_of_full addr bs
  exact wr_bupd_call (Entails.trans hpull
    (Entails.trans (AtomSep.sepConj_mono h1 (Entails.refl _)) (AtomSep.bupd_frame_r _ _))) hcont

private theorem wr_b49_to_b46 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (srkPtr sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr ctOutPtr pqOutPtr : BitVec 64)
    (dqSrk : Dfrac) (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg content mac : List (BitVec 8))
    (paFin saFin cap : Nat)
    (frameP : SepProp) (post tailPost : List Val → SepProp)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hrkNe : rkPtr ≠ 0#64) (hctTmpNe : ctTmpPtr ≠ 0#64)
    (hctOutNe : ctOutPtr ≠ 0#64) (hctOutBd : ctOutPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpqOutNe : pqOutPtr ≠ 0#64) (hpqOutBd : pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcap_eq : content.length + 8 = cap) (hcap63 : cap < 2 ^ 63)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63) (hmac8 : mac.length = 8)
    (hcalls : WrCalls F m ext)
    (hcont :
      (SignalMessageResultOwn m.Block sretPtr .full (.ok ({
         messageVersion := ver, senderRatchetKey := srk, counter := counter,
         previousCounter := prevCounter, ciphertext := ct, serialized := content ++ mac,
         pqRatchet := pqMsg, addresses := none }, none)) ∗
       PublicKeyAt srkPtr dqSrk srk ∗
       ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
       ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
       ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
       ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
       ptsToU32 (ab 0 + 92#64) .full counter ∗
       m.Heap paFin saFin ∗
       frameP) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 46
        [.int .w64 pqTmpPtr, .int .w64 (BitVec.ofNat 64 pqMsg.length)]) :
    (ptsToUninit sretPtr 120 ∗
     ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
     ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
     ptsToU32 (ab 0 + 92#64) .full counter ∗
     PublicKeyAt srkPtr dqSrk srk ∗
     ptsTo serPtr .full (content ++ mac) ∗ m.Block serPtr cap ∗
     ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
     ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
     ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
     ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length ∗
     m.Heap paFin saFin ∗
     frameP) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } (cutTailRetFn 9 9 wrL2) ab post tailPost (fun o _ => onExit o) 49
      [.int .w64 (BitVec.ofNat 64 ct.length), .int .w64 33#64, .int .w64 pqTmpPtr,
       .int .w64 (BitVec.ofNat 64 pqMsg.length), .int .w64 sretPtr, .int .w64 serPtr,
       .int .w64 (BitVec.ofNat 64 cap), .int .w64 pqOutPtr, .int .w64 ctTmpPtr, .int .w64 ctOutPtr] := by
  have hsrk32 : srk.bytes.toList.length = 32 := by simp
  have hrkLen : srk.serialize.length = 33 := smNew_pkSer_len srk
  -- Split sretPtr (120B) and PublicKeyAt srkPtr (32B = 2 x u128)
  prog_alloca_split sretPtr into [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt srkPtr dqSrk srk ∗ _) ?_
  unfold PublicKeyAt
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hsrkBd => ?_
  rw [smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
  -- B49 -> B50: write sretPtr, auto-branch 33 != 0 into B50, stop at Op.call 9 9 (dealloc rkPtr)
  sm_enter_cut wrL1
  prog_steps
  -- Materialize sretPtr + 96 (8B) and sretPtr + 113 (7B), pack SignalMessageResultOwn & PublicKeyAt
  refine wr_materialize_call (addr := sretPtr + 96#64) (len := 8)
    (R := ptsToUninit (sretPtr + 113#64) 7 ∗
          ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
          ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
          ptsToU64 (sretPtr + 40#64) .full serPtr ∗
          ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
          ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16) ∗
          ptsToU64 (sretPtr + 88#64) .full 0#64 ∗
          ptsToU64 (sretPtr + 104#64) .full
            (ProofLib.V4.bvInsertBits 32 32 (counter.zeroExtend 64) (prevCounter.zeroExtend 64)) ∗
          ptsToU8 (sretPtr + 112#64) .full ver ∗
          ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
          ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
          ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
          ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
          ptsToU32 (ab 0 + 92#64) .full counter ∗
          ptsTo serPtr .full (content ++ mac) ∗ m.Block serPtr cap ∗
          ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
          ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length ∗
          m.Heap paFin saFin ∗ frameP)
    (by sep_perm) fun addrPad8 haddrPad8 => ?_
  refine wr_materialize_call (addr := sretPtr + 113#64) (len := 7)
    (R := ptsTo (sretPtr + 96#64) .full addrPad8 ∗
          ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
          ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
          ptsToU64 (sretPtr + 40#64) .full serPtr ∗
          ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
          ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16) ∗
          ptsToU64 (sretPtr + 88#64) .full 0#64 ∗
          ptsToU64 (sretPtr + 104#64) .full
            (ProofLib.V4.bvInsertBits 32 32 (counter.zeroExtend 64) (prevCounter.zeroExtend 64)) ∗
          ptsToU8 (sretPtr + 112#64) .full ver ∗
          ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
          ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
          ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
          ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
          ptsToU32 (ab 0 + 92#64) .full counter ∗
          ptsTo serPtr .full (content ++ mac) ∗ m.Block serPtr cap ∗
          ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
          ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
          ptsTo rkPtr .full srk.serialize ∗ m.Block rkPtr 33 ∗
          ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length ∗
          m.Heap paFin saFin ∗ frameP)
    (by sep_perm) fun pad7 hpad7 => ?_
  -- Pack PublicKeyAt srkPtr and SignalMessageResultOwn sretPtr
  have hsrk_repack : (ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
      ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16)) ⊢
      PublicKeyAt srkPtr dqSrk srk := by
    unfold PublicKeyAt
    rw [← smNew_ptsTo_split32_2Q srkPtr dqSrk srk.bytes.toList hsrk32]
    exact pure_sepConj_intro_left hsrkBd (Entails.refl _)
  have hres_pack : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
      ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
      ptsToU64 (sretPtr + 40#64) .full serPtr ∗
      ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 cap) ∗
      ptsTo serPtr .full (content ++ mac) ∗ m.Block serPtr cap ∗
      ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
      ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16) ∗
      ptsToU64 (sretPtr + 88#64) .full 0#64 ∗
      ptsTo (sretPtr + 96#64) .full addrPad8 ∗
      ptsToU64 (sretPtr + 104#64) .full
        (ProofLib.V4.bvInsertBits 32 32 (counter.zeroExtend 64) (prevCounter.zeroExtend 64)) ∗
      ptsToU8 (sretPtr + 112#64) .full ver ∗
      ptsTo (sretPtr + 113#64) .full pad7) ⊢
      SignalMessageResultOwn m.Block sretPtr .full (.ok ({
        messageVersion := ver, senderRatchetKey := srk, counter := counter,
        previousCounter := prevCounter, ciphertext := ct, serialized := content ++ mac,
        pqRatchet := pqMsg, addresses := none }, none)) := by
    have hpack := smNew_pack_resultOwn m.Block sretPtr ver srk counter prevCounter ct pqMsg
      content mac none 0 pqOutPtr ctOutPtr serPtr 0#64 (word64OfBytesLE addrPad8 0) pad7
      hsret120 hpad7 hct63 hpq63 (by omega) hmac8
      (fun h => absurd h hctNz) (fun _ => ⟨hctOutNe, hctOutBd⟩)
      (fun h => absurd h hpqNz) (fun _ => ⟨hpqOutNe, hpqOutBd⟩)
      hserNe (by omega) (fun _ => rfl) (fun _ h => by cases h)
    rw [smNew_ptsTo_split32_2Q (sretPtr + 56#64) .full srk.bytes.toList hsrk32,
      show sretPtr + 56#64 + 16#64 = sretPtr + 72#64 by bv_omega, hcap_eq] at hpack
    refine Entails.trans ?_ hpack
    rw [smNew_insertBits32_pack,
      smNew_ptsToU64_of_len8 (sretPtr + 96#64) addrPad8 haddrPad8]
    simp only [hctNz, hpqNz, ↓reduceIte, smNewOptAddrBufOwn, Option.elim]
    sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU128 srkPtr dqSrk (word128OfBytesLE srk.bytes.toList 0) ∗
     ptsToU128 (srkPtr + 16#64) dqSrk (word128OfBytesLE srk.bytes.toList 16)) ∗ _) ?_
  refine wr_sep_apply_left hsrk_repack ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsTo pqOutPtr .full pqMsg ∗ m.Block pqOutPtr pqMsg.length ∗
     ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
     ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
     ptsTo ctOutPtr .full ct ∗ m.Block ctOutPtr ct.length ∗
     ptsToU64 (sretPtr + 40#64) .full serPtr ∗
     ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 cap) ∗
     ptsTo serPtr .full (content ++ mac) ∗ m.Block serPtr cap ∗
     ptsToU128 (sretPtr + 56#64) .full (word128OfBytesLE srk.bytes.toList 0) ∗
     ptsToU128 (sretPtr + 72#64) .full (word128OfBytesLE srk.bytes.toList 16) ∗
     ptsToU64 (sretPtr + 88#64) .full 0#64 ∗
     ptsTo (sretPtr + 96#64) .full addrPad8 ∗
     ptsToU64 (sretPtr + 104#64) .full
       (ProofLib.V4.bvInsertBits 32 32 (counter.zeroExtend 64) (prevCounter.zeroExtend 64)) ∗
     ptsToU8 (sretPtr + 112#64) .full ver ∗
     ptsTo (sretPtr + 113#64) .full pad7) ∗ _) ?_
  refine wr_sep_apply_left hres_pack ?_
  -- B50: dealloc rkPtr (33B)
  refine wr_bupd_ptsTo_call (addr := rkPtr) (bs := srk.serialize) (len := 33) hrkLen
    (R := SignalMessageResultOwn m.Block sretPtr .full (.ok ({
            messageVersion := ver, senderRatchetKey := srk, counter := counter,
            previousCounter := prevCounter, ciphertext := ct, serialized := content ++ mac,
            pqRatchet := pqMsg, addresses := none }, none)) ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
          ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
          ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
          ptsToU32 (ab 0 + 92#64) .full counter ∗
          m.Block rkPtr 33 ∗
          ptsTo ctTmpPtr .full ct ∗ m.Block ctTmpPtr ct.length ∗
          m.Heap paFin saFin ∗ frameP)
    (by sep_perm) ?_
  prog_ext_call! (hcalls.dealloc rkPtr 33 paFin saFin) => _
  -- B50 -> B51: ct.length != 0 -> B52 (dealloc ctTmpPtr)
  prog_steps
  rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sm_enter_cut wrL1
  prog_steps
  refine wr_bupd_ptsTo_call (addr := ctTmpPtr) (bs := ct) (len := ct.length) rfl
    (R := SignalMessageResultOwn m.Block sretPtr .full (.ok ({
            messageVersion := ver, senderRatchetKey := srk, counter := counter,
            previousCounter := prevCounter, ciphertext := ct, serialized := content ++ mac,
            pqRatchet := pqMsg, addresses := none }, none)) ∗
          PublicKeyAt srkPtr dqSrk srk ∗
          ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
          ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
          ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
          ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
          ptsToU32 (ab 0 + 92#64) .full counter ∗
          m.Block ctTmpPtr ct.length ∗
          m.Heap paFin saFin ∗ frameP)
    (by sep_perm) ?_
  prog_ext_call! (hcalls.dealloc ctTmpPtr ct.length paFin saFin) => _
  -- B52 -> B53: pqMsg.length + 1 != 0 -> B46
  prog_steps
  rw [show ProofLib.V4.evalCmpPred (ProofLib.V4.L2.cmpPredInvert .eq) .w64
      (BitVec.ofNat 64 pqMsg.length + 1#64) 0#64 = true by
    simp only [ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.evalCmpPred, bne_iff_ne]
    intro h; have := smNew_add_one_ne_zero pqMsg.length hpq63; simp [h] at this]
  simp only [↓reduceIte]
  exact Entails.trans (by sep_perm) hcont

private theorem wr_ptsToU64_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem wr_ptsToU32_uninit (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full p (leBytes32 v)

private theorem wr_bupd_sep2 {A B A' B' : SepProp}
    (ha : A ⊢ |==> A') (hb : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') := by
  refine Entails.trans (AtomSep.sepConj_mono ha hb)
    (Entails.trans (AtomSep.bupd_frame_r _ _) ?_)
  rw [← AtomSep.bupd_trans (A' ∗ B')]
  exact AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)

private theorem wr_reclaim_ab0 (ab : AllocaId → BitVec 64)
    (rkPtr pqMsgPtr ctPtr srkPtr localIkPtr remoteIkPtr macKeyPtr serPtr : BitVec 64)
    (ver : BitVec 8) (counter prevCounter : BitVec 32)
    (pqLen cap contentLen : Nat) (hdr : ProtoWireSignalMessageHdr)
    (mac0 : BitVec 64)
    (hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64)
    (hc : hdr.counter = some counter) (hpc : hdr.previousCounter = some prevCounter) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
     ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗
     ptsToU64 (ab 0 + 24#64) .full ctPtr ∗
     ptsToUninit (ab 0 + 32#64) 4 ∗
     ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqLen) ∗
     ptsToU64 (ab 0 + 48#64) .full srkPtr ∗
     ptsToU64 (ab 0 + 56#64) .full localIkPtr ∗
     ptsToU64 (ab 0 + 64#64) .full remoteIkPtr ∗
     ptsToU64 (ab 0 + 72#64) .full macKeyPtr ∗
     ptsToU64 (ab 0 + 80#64) .full 32#64 ∗
     ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗
     ptsToU32 (ab 0 + 92#64) .full counter ∗
     ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr ∗
     ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 contentLen) ∗
     ptsToU64 (ab 0 + 232#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
     ptsToU64 (ab 0 + 232#64 + 8#64) .full mac0 ∗
     ptsToUninit (ab 0 + 232#64 + 16#64) 32 ∗
     ptsToUninit (ab 0 + 280#64) 8) ⊢
    |==> midAllocaRes arm64V4Arch.logic [{ size := 288, align := 16 }] ab := by
  have h1 : (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
      ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 24#64) .full ctPtr) ⊢
      |==> ptsToUninit (ab 0) 32 := by
    refine Entails.trans (wr_bupd_sep2 (AtomSep.bupd_intro _)
      (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
        (wr_bupd_sep2 (wr_ptsToU64_uninit _ _) (wr_ptsToU64_uninit _ _)))) (AtomSep.bupd_mono ?_)
    rw [show (32 : Nat) = 8 + 24 by rfl, ptsToUninit_add (by decide),
      show (24 : Nat) = 8 + 16 by rfl, ptsToUninit_add (by decide),
      show (16 : Nat) = 8 + 8 by rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have h2 : (ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqLen) ∗
      ptsToU64 (ab 0 + 48#64) .full srkPtr ∗ ptsToU64 (ab 0 + 56#64) .full localIkPtr ∗
      ptsToU64 (ab 0 + 64#64) .full remoteIkPtr ∗ ptsToU64 (ab 0 + 72#64) .full macKeyPtr ∗
      ptsToU64 (ab 0 + 80#64) .full 32#64 ∗
      ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗ ptsToU32 (ab 0 + 92#64) .full counter) ⊢
      |==> ptsToUninit (ab 0 + 32#64) 64 := by
    refine Entails.trans (wr_bupd_sep2 (AtomSep.bupd_intro _)
      (wr_bupd_sep2 (wr_ptsToU32_uninit _ _)
        (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
          (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
            (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
              (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
                (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
                  (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
                    (wr_bupd_sep2 (wr_ptsToU32_uninit _ _) (wr_ptsToU32_uninit _ _))))))))))
      (AtomSep.bupd_mono ?_)
    have m1 : ptsToUninit (ab 0 + 32#64) 64 = (ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 32#64 + 4#64) 60) := @ptsToUninit_add _ 4 60 (by decide)
    have m2 : ptsToUninit (ab 0 + 36#64) 60 = (ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 36#64 + 4#64) 56) := @ptsToUninit_add _ 4 56 (by decide)
    have m3 : ptsToUninit (ab 0 + 40#64) 56 = (ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 40#64 + 8#64) 48) := @ptsToUninit_add _ 8 48 (by decide)
    have m4 : ptsToUninit (ab 0 + 48#64) 48 = (ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 48#64 + 8#64) 40) := @ptsToUninit_add _ 8 40 (by decide)
    have m5 : ptsToUninit (ab 0 + 56#64) 40 = (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 56#64 + 8#64) 32) := @ptsToUninit_add _ 8 32 (by decide)
    have m6 : ptsToUninit (ab 0 + 64#64) 32 = (ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 64#64 + 8#64) 24) := @ptsToUninit_add _ 8 24 (by decide)
    have m7 : ptsToUninit (ab 0 + 72#64) 24 = (ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 72#64 + 8#64) 16) := @ptsToUninit_add _ 8 16 (by decide)
    have m8 : ptsToUninit (ab 0 + 80#64) 16 = (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 80#64 + 8#64) 8) := @ptsToUninit_add _ 8 8 (by decide)
    have m9 : ptsToUninit (ab 0 + 88#64) 8 = (ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 88#64 + 4#64) 4) := @ptsToUninit_add _ 4 4 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at m1 m2 m3 m4 m5 m6 m7 m8 m9
    rw [m1, m2, m3, m4, m5, m6, m7, m8, m9]; sep_perm
  have h3 : (ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr ∗
      ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
      ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 contentLen) ∗
      ptsToU64 (ab 0 + 232#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 232#64 + 8#64) .full mac0 ∗
      ptsToUninit (ab 0 + 232#64 + 16#64) 32 ∗
      ptsToUninit (ab 0 + 280#64) 8) ⊢
      |==> ptsToUninit (ab 0 + 96#64) 192 := by
    refine Entails.trans (wr_bupd_sep2 (smNew_protoWire_uninit (ab 0 + 96#64) hdr counter prevCounter hc hpc)
      (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
        (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
          (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
            (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
              (wr_bupd_sep2 (wr_ptsToU64_uninit _ _)
                (wr_bupd_sep2 (AtomSep.bupd_intro _) (AtomSep.bupd_intro _))))))))
      (AtomSep.bupd_mono ?_)
    have m1 : ptsToUninit (ab 0 + 96#64) 192 = (ptsToUninit (ab 0 + 96#64) 112 ∗ ptsToUninit (ab 0 + 96#64 + 112#64) 80) := @ptsToUninit_add _ 112 80 (by decide)
    have m2 : ptsToUninit (ab 0 + 208#64) 80 = (ptsToUninit (ab 0 + 208#64) 8 ∗ ptsToUninit (ab 0 + 208#64 + 8#64) 72) := @ptsToUninit_add _ 8 72 (by decide)
    have m3 : ptsToUninit (ab 0 + 216#64) 72 = (ptsToUninit (ab 0 + 216#64) 8 ∗ ptsToUninit (ab 0 + 216#64 + 8#64) 64) := @ptsToUninit_add _ 8 64 (by decide)
    have m4 : ptsToUninit (ab 0 + 224#64) 64 = (ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 224#64 + 8#64) 56) := @ptsToUninit_add _ 8 56 (by decide)
    have m5 : ptsToUninit (ab 0 + 232#64) 56 = (ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 232#64 + 8#64) 48) := @ptsToUninit_add _ 8 48 (by decide)
    have m6 : ptsToUninit (ab 0 + 240#64) 48 = (ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 240#64 + 8#64) 40) := @ptsToUninit_add _ 8 40 (by decide)
    have m7 : ptsToUninit (ab 0 + 248#64) 40 = (ptsToUninit (ab 0 + 248#64) 32 ∗ ptsToUninit (ab 0 + 248#64 + 32#64) 8) := @ptsToUninit_add _ 32 8 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at m1 m2 m3 m4 m5 m6 m7 ⊢
    rw [m1, m2, m3, m4, m5, m6, m7]; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
     ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 24#64) .full ctPtr) ∗
    (ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqLen) ∗
     ptsToU64 (ab 0 + 48#64) .full srkPtr ∗ ptsToU64 (ab 0 + 56#64) .full localIkPtr ∗
     ptsToU64 (ab 0 + 64#64) .full remoteIkPtr ∗ ptsToU64 (ab 0 + 72#64) .full macKeyPtr ∗
     ptsToU64 (ab 0 + 80#64) .full 32#64 ∗
     ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗ ptsToU32 (ab 0 + 92#64) .full counter) ∗
    (ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr ∗
     ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 contentLen) ∗
     ptsToU64 (ab 0 + 232#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
     ptsToU64 (ab 0 + 232#64 + 8#64) .full mac0 ∗
     ptsToUninit (ab 0 + 232#64 + 16#64) 32 ∗
     ptsToUninit (ab 0 + 280#64) 8)) ?_
  refine Entails.trans (wr_bupd_sep2 h1 (wr_bupd_sep2 h2 h3)) (AtomSep.bupd_mono ?_)
  rw [midAllocaRes_arm64_eq]; dsimp only [allocaRes, allocaResAux]
  refine pure_sepConj_intro_left hab0_bd ?_
  rw [show (288 : Nat) = 32 + 256 by rfl, ptsToUninit_add (by decide),
    show (256 : Nat) = 64 + 192 by rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem wrong_receiver_signal_message_new_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hctNz : ct.length ≠ 0) (hpqNz : pqMsg.length ≠ 0)
    (hcode : ctx ⊢ CodeAtomLoaded wrongReceiverNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none)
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
        (computeMacSpec F m sretPtr sIkPtr rIkPtr mkPtr msgPtr dqS dqR dqK dqM
          sIk rIk mk msg pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    AbiCallOk onExit (pl.atomAddr wrongReceiverNewAtom.id) ctx
      (signalMessageNewCallSpecOf (wrongReceiverSmNew F) m.Heap m.Block
        macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
        localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  obtain ⟨_, _, hfree_stk, _, _, _, _, _⟩ := smNew_stackNeed_bounds m 384 (by decide)
  have hcalls := wr_calls_mk F m halloc hdealloc hshim hpkSer hmemcpy hencVar hmacOk hencLen
  refine smNew_v5_lift_ok m wrongReceiverNewAtom wrCcTable wrongReceiverNew_cc wrHints
    wrL1 wrL2 9 9 46 (wrExt (onExit := onExit) ctx m) (wrStackOf m) (wrongReceiverSmNew F)
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
    ct pqMsg localIk remoteIk physAvail slotsAvail
    hcode (Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hnoVen))
    wr_atom_ok wr_no_tls rfl rfl ⟨rfl, rfl⟩ (fun _ h => h)
    (by intro dc hdc; cases hdc; exact ⟨rfl, rfl⟩) rfl
    (by unfold smNewStackNeed; dsimp [wrHints, wrongReceiverNew_hints]; omega)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
    wr_no_op_tail wr_no_tail_l1 wr_tail_blk wr_ret_len_l1 wr_tail_len_l1
    hfree_stk (fun _ _ => le_refl _) (wr_targets_ok pl) rfl
    (smNewAbiEnvCtx_sound wrCcTable (wrSymAddr pl) (wrStackOf m)) hdealloc ?_
  intro sp0 args ab hLayout
  have hsp0_eq : ab 0 + 384#64 = sp0 := hLayout.ab0_add_frameSize_eq_sp0 (by decide)
  have hsp0_add : ∀ off : Nat, ab 0 + BitVec.ofNat 64 (384 + off) = sp0 + BitVec.ofNat 64 off :=
    fun off => hLayout.ab0_add_eq_sp0_add off (by decide)
  have hwrL2_meta := ProofLib.V4.L2.raiseFn_meta .erased wrL1 {}
  have hwrL2_allocas : wrL2.allocas = [{ size := 288, align := 16 }] := hwrL2_meta.2.2
  have hwrL2_entry : (cutTailRetFn 9 9 wrL2).entry = 0 := hwrL2_meta.2.1
  rw [hwrL2_allocas, midAllocaRes_arm64_eq]
  dsimp only [smNewV5Spec, allocaRes, allocaResAux]
  v5_ipm_unpack
  rename_i w6
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜args = [Val.int W.w64 sretPtr, Val.int W.w64 (BitVec.zeroExtend 64 ver), Val.int W.w64 macKeyPtr,
             Val.int W.w64 32#64, Val.int W.w64 localAddrOptPtr, Val.int W.w64 remoteAddrPtr,
             Val.int W.w64 srkPtr, Val.int W.w64 w6, Val.int W.w64 x] ∧
     BitVec.truncate 32 w6 = counter ∧ BitVec.truncate 32 x = prevCounter ∧
     sp0.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
     ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧ pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
     sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
     ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
     signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail ∧ smNewSlotsNeed ≤ slotsAvail⌝ ∗
    ⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hargs, hcnt, hprev, _, hmacBd, hctNw, hpqNw,
      _, hsret120, hlenMax, hphys, hslots⟩ =>
    AtomSep.pure_sepConj_elim_left fun hab0_bd => ?_
  subst hargs
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  have hbud0 := smNew_budgets_ok ct.length pqMsg.length (ct.length + pqMsg.length + 144) physAvail slotsAvail
    0 0 (by decide) (by decide) (by omega) hphys hslots
  have hrkLen : srk.serialize.length = 33 := smNew_pkSer_len srk
  -- Enter Block 0: rewrite sp0+off -> ab 0 + (384+off) on LHS and split ab 0 (288B)
  have hstk_rw : (ptsToU64 sp0 .full ctPtr ∗
      ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
      ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
      ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
      ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length)) ⊢
      (ptsToU64 (ab 0 + 384#64) .full ctPtr ∗
       ptsToU64 (ab 0 + 392#64) .full (BitVec.ofNat 64 ct.length) ∗
       ptsToU64 (ab 0 + 400#64) .full localIkPtr ∗
       ptsToU64 (ab 0 + 408#64) .full remoteIkPtr ∗
       ptsToU64 (ab 0 + 416#64) .full pqMsgPtr ∗
       ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 pqMsg.length)) := by
    rw [hsp0_eq, hsp0_add 8, hsp0_add 16, hsp0_add 24, hsp0_add 32, hsp0_add 40]
    exact Entails.refl _
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 sp0 .full ctPtr ∗
     ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
     ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
     ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
     ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
     ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗ _) ?_
  refine wr_sep_apply_left hstk_rw ?_
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 8, 4, 4, 112, 24, 48, 8]
  unfold wpFnTerm
  rw [hwrL2_entry]
  sm_enter_cut wrL1
  prog_steps
  prog_ext_call! (hcalls.pkSer srkPtr dqSrk srk physAvail slotsAvail) => (rkPtr, rkLen)
  · wr_norm_call
    exact ⟨trivial, by simpa using hbud0.pa33, by simpa using hbud0.sa33⟩
  unfold LibsignalBinary.Proofs.Protocol.CoreCurve.BoxSliceRegsOwn
  wr_norm_call
  rw [hrkLen]
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜33 < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧ rkPtr.toNat + 33 ≤ 2 ^ 64 ∧ rkLen = 33#64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hrkNe, hrkBd, hrkLenEq⟩ => ?_
  subst hrkLenEq
  rw [hcnt, hprev, smNew_ver_trunc32_zext64]
  prog_steps
  dsimp only [Val.encodeLE]
  rw [smNew_ofNat_ne_zero ct.length (by omega) hctNz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Chain B1 -> B7
  refine Entails.trans (by sep_perm)
    (wr_b1_to_b7 F m (wrExt (onExit := onExit) ctx m) ab sretPtr rkPtr ctPtr pqMsgPtr
      dqCt dqPq prevCounter ct pqMsg physAvail slotsAvail _ _ _
      hctNz hpqNz hctNw hpqNw (by omega) (by omega) hmax63 hbud0 hcalls ?_)
  intro ctTmpPtr pqTmpPtr hctTmpNe hctTmpBd hpqTmpNe hpqTmpBd
  -- Chain B7 -> B14
  refine Entails.trans (by sep_perm)
    (wr_b7_to_b14 F m (wrExt (onExit := onExit) ctx m) ab sretPtr rkPtr ctTmpPtr pqTmpPtr
      ver counter prevCounter ct pqMsg physAvail slotsAvail _ _ _
      hab0_bd hctNz hpqNz hlenMax hphys hslots hcalls ?_)
  intro serPtr hdr wireLen cap hserNe hserBd
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ ct.length + pqMsg.length + 135 :=
    smNew_wireLen_le hdr ct.length pqMsg.length rfl rfl
      (by simp [hdr, hpqNz]) (fun _ hs => by cases hs)
  have hcap_le : cap ≤ ct.length + pqMsg.length + 256 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  let protoMsg : CryptoGames.LibsignalSession.ProtoSignalMessage :=
    { ratchetKey := some srk.serialize
      counter := some counter
      previousCounter := some prevCounter
      ciphertext := some ct
      pqRatchet := some pqMsg
      addresses := none }
  have hwire_eq : protoWireSignalMessageEncodedLen hdr =
      (CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode protoMsg).length :=
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.protoWireSignalMessageEncodedLen_eq hdr protoMsg
      (by simp [hdr, protoMsg, hrkLen]) rfl rfl (by simp [hdr, protoMsg])
      (by simp [hdr, protoMsg]) rfl
  have henc_eq : CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode protoMsg =
      [10#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64 ++ srk.serialize ++
      [16#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64) ++
      [24#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64) ++
      [34#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length) ++ ct ++
      [42#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg := by
    simp only [CryptoVerification.LibsignalProtoCodec.protoSignalCodec,
      CryptoVerification.LibsignalProtoCodec.encode, protoMsg,
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.encodeBytesField_eq_spqr (tag := 1) (tagByte := 10#8) (by decide),
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.encodeUint32Field_eq_spqr (tag := 2) (tagByte := 16#8) (by decide),
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.encodeUint32Field_eq_spqr (tag := 3) (tagByte := 24#8) (by decide),
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.encodeBytesField_eq_spqr (tag := 4) (tagByte := 34#8) (by decide),
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a.encodeBytesField_eq_spqr (tag := 5) (tagByte := 42#8) (by decide),
      CryptoVerification.LibsignalProtoCodec.encodeBytesField, hrkLen, List.append_nil, List.append_assoc]
  have hlen_tot : 1 + (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64).length + 33 +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)).length) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64)).length) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)).length + ct.length) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length)).length + pqMsg.length)) + 8 = cap := by
    have h1 := congrArg List.length henc_eq
    simp only [List.length_append, List.length_cons, List.length_nil, hrkLen] at h1
    omega
  -- Chain B14 -> B21 -> B27 -> B30
  refine Entails.trans (by sep_perm)
    (wr_b14_to_b21 F m (wrExt (onExit := onExit) ctx m) ab sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr
      ver srk counter ct.length pqMsg.length cap _ _ _
      hab0_bd hrkBd hserNe hserBd hcap63 (by omega) hcalls ?_)
  set bs21 := [versionByte ver] ++ [10#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64 ++
    srk.serialize ++ [16#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)
  have hbs21_len : bs21.length = 1 + (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint 33#64).length + 33) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (counter.zeroExtend 64)).length) := by
    simp [bs21, hrkLen]; omega
  refine Entails.trans (by sep_perm)
    (wr_b21_to_b27 F m (wrExt (onExit := onExit) ctx m) ab sretPtr rkPtr ctTmpPtr pqTmpPtr serPtr
      prevCounter ct bs21 pqMsg.length cap _ _ _
      hab0_bd hctTmpBd hserNe hserBd hcap63 hctNz (by omega) (by omega) hcalls ?_)
  set bs27 := bs21 ++ [24#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64) ++
    [34#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length) ++ ct
  have hbs27_len : bs27.length = bs21.length +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (prevCounter.zeroExtend 64)).length) +
      (1 + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ct.length)).length + ct.length) := by
    simp [bs27]; omega
  refine Entails.trans (by sep_perm)
    (wr_b27_to_b30 F m (wrExt (onExit := onExit) ctx m) ab sretPtr ctTmpPtr pqTmpPtr serPtr
      pqMsg bs27 ct.length cap _ _ _
      hab0_bd hpqTmpBd hserNe hserBd hcap63 hpqNz (by omega) hcalls ?_)
  set content := bs27 ++ [42#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 pqMsg.length) ++ pqMsg
  have hcontent_eq : content = versionByte ver :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode protoMsg := by
    simp only [content, bs27, bs21, henc_eq, List.cons_append, List.nil_append, List.append_assoc]
  have hcontent_cap : content.length + 8 = cap := by
    rw [hcontent_eq]; simp only [List.length_cons, cap, wireLen]; omega
  -- Chain B30 -> B34
  refine Entails.trans (by sep_perm)
    (wr_b30_to_b34 F m (wrExt (onExit := onExit) ctx m) ab macKeyPtr localIkPtr remoteIkPtr
      sretPtr ctTmpPtr pqTmpPtr serPtr dqMac dqLik dqRik macKey content localIk remoteIk
      ct.length pqMsg.length physAvail slotsAvail cap _ _ _
      hab0_bd hmacBd hserBd hctNz hpqNz hlenMax hcontent_cap hcap_le hphys hslots hcalls ?_)
  set mac := computeMac F localIk remoteIk macKey content
  have hmac8 : mac.length = 8 := computeMac_length F localIk remoteIk macKey content
  -- Chain B34 -> B49
  refine Entails.trans (by sep_perm)
    (wr_b34_to_b49 F m (wrExt (onExit := onExit) ctx m) ab ctPtr pqMsgPtr sretPtr ctTmpPtr pqTmpPtr serPtr
      dqCt dqPq ct pqMsg physAvail slotsAvail cap _ _ _
      hctNw hpqNw hctNz hpqNz hlenMax hcap_le hphys hslots hcalls ?_)
  intro ctOutPtr pqOutPtr hctOutNe hctOutBd hpqOutNe hpqOutBd
  set paFin := computeMacPhysAfter
      (physAvail - mallocPhysCost 33 - mallocPhysCost ct.length - mallocPhysCost pqMsg.length - mallocPhysCost cap) -
      mallocPhysCost ct.length - mallocPhysCost pqMsg.length
  set saFin := computeMacSlotsAfter
      (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length - mallocSlotsCost cap) -
      mallocSlotsCost ct.length - mallocSlotsCost pqMsg.length
  -- Chain B49 -> B46
  refine Entails.trans (by sep_perm)
    (wr_b49_to_b46 F m (wrExt (onExit := onExit) ctx m) ab srkPtr sretPtr rkPtr ctTmpPtr pqTmpPtr
      serPtr ctOutPtr pqOutPtr dqSrk ver srk counter prevCounter ct pqMsg content mac
      paFin saFin cap _ _ _
      hsret120 hrkNe hctTmpNe hctOutNe hctOutBd hpqOutNe hpqOutBd hserNe hserBd
      hctNz hpqNz hcontent_cap hcap63 (by omega) (by omega) hmac8 hcalls ?_)
  -- B46: cut tail-call return -> smNew_tailCutPost_tail + wr_reclaim_ab0
  sm_enter_cut wrL1
  prog_steps
  refine smNew_tailCutPost_tail ?_
  unfold smNewDeallocTailPre
  have hbud := smNew_budgets_ok ct.length pqMsg.length cap physAvail slotsAvail
    0 0 (by decide) (by decide) hcap_le hphys hslots
  have hpaFin : physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ paFin := by
    have := hbud.paFin
    simp only [smNewPaD, smNewPaC, smNewPaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this
    exact this
  have hsaFin : slotsAvail - smNewSlotsNeed ≤ saFin := by
    have := hbud.saFin
    simp only [smNewSaD, smNewSaC, smNewSaB, hctNz, hpqNz, ↓reduceIte, Nat.sub_zero] at this
    exact this
  have hsm_eq : wrongReceiverSmNew F ver macKey serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg =
      ({ messageVersion := ver, senderRatchetKey := srk, counter := counter,
         previousCounter := prevCounter, ciphertext := ct, serialized := content ++ mac,
         pqRatchet := pqMsg, addresses := none }, none) := by
    have hpqNotEmpty : pqMsg.isEmpty = false := by cases pqMsg with | nil => exact absurd rfl hpqNz | cons _ _ => rfl
    simp only [wrongReceiverSmNew, SignalMessage.new, CryptoGames.LibsignalSession.serializeContent,
      mac, hcontent_eq, protoMsg, hpqNotEmpty, Bool.false_eq_true, ↓reduceIte]
  rw [hsm_eq]
  have hstk_back : (ptsToU64 (ab 0 + 384#64) .full ctPtr ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (ab 0 + 400#64) .full localIkPtr ∗
      ptsToU64 (ab 0 + 408#64) .full remoteIkPtr ∗
      ptsToU64 (ab 0 + 416#64) .full pqMsgPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 pqMsg.length)) ⊢
      (ptsToU64 sp0 .full ctPtr ∗
       ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
       ptsToU64 (sp0 + 16#64) .full localIkPtr ∗
       ptsToU64 (sp0 + 24#64) .full remoteIkPtr ∗
       ptsToU64 (sp0 + 32#64) .full pqMsgPtr ∗
       ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length)) := by
    rw [hsp0_eq, hsp0_add 8, hsp0_add 16, hsp0_add 24, hsp0_add 32, hsp0_add 40]
    exact Entails.refl _
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ pqTmpPtr)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ pqMsg.length)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ paFin)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ saFin)
  refine pure_sepConj_intro_left ⟨rfl, hpqTmpNe, hpaFin, hsaFin⟩ ?_
  have hab0_rec := wr_reclaim_ab0 ab rkPtr pqMsgPtr ctPtr srkPtr localIkPtr remoteIkPtr macKeyPtr
    serPtr ver counter prevCounter pqMsg.length cap content.length hdr (word64OfBytesLE mac 0)
    hab0_bd rfl rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full rkPtr ∗
     ptsToU64 (ab 0 + 16#64) .full pqMsgPtr ∗ ptsToU64 (ab 0 + 24#64) .full ctPtr ∗
     ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToU32 (ab 0 + 36#64) .full prevCounter ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
     ptsToU64 (ab 0 + 48#64) .full srkPtr ∗ ptsToU64 (ab 0 + 56#64) .full localIkPtr ∗
     ptsToU64 (ab 0 + 64#64) .full remoteIkPtr ∗ ptsToU64 (ab 0 + 72#64) .full macKeyPtr ∗
     ptsToU64 (ab 0 + 80#64) .full 32#64 ∗
     ptsToU32 (ab 0 + 88#64) .full (ver.zeroExtend 32) ∗ ptsToU32 (ab 0 + 92#64) .full counter ∗
     ProtoWireSignalMessageAt (ab 0 + 96#64) .full hdr ∗
     ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (ab 0 + 208#64 + 8#64) .full serPtr ∗
     ptsToU64 (ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
     ptsToU64 (ab 0 + 232#64) .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
     ptsToU64 (ab 0 + 232#64 + 8#64) .full (word64OfBytesLE mac 0) ∗
     ptsToUninit (ab 0 + 232#64 + 16#64) 32 ∗
     ptsToUninit (ab 0 + 280#64) 8) ∗
    ptsTo pqTmpPtr .full pqMsg ∗
    (ptsToU64 (ab 0 + 384#64) .full ctPtr ∗
     ptsToU64 (ab 0 + 392#64) .full (BitVec.ofNat 64 ct.length) ∗
     ptsToU64 (ab 0 + 400#64) .full localIkPtr ∗
     ptsToU64 (ab 0 + 408#64) .full remoteIkPtr ∗
     ptsToU64 (ab 0 + 416#64) .full pqMsgPtr ∗
     ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗ _) ?_
  refine wr_sep_apply_left hab0_rec ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo pqTmpPtr .full pqMsg ∗ _) ?_
  refine wr_sep_apply_left (ptsTo_uninit_of_full pqTmpPtr pqMsg) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 384#64) .full ctPtr ∗
     ptsToU64 (ab 0 + 392#64) .full (BitVec.ofNat 64 ct.length) ∗
     ptsToU64 (ab 0 + 400#64) .full localIkPtr ∗
     ptsToU64 (ab 0 + 408#64) .full remoteIkPtr ∗
     ptsToU64 (ab 0 + 416#64) .full pqMsgPtr ∗
     ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 pqMsg.length)) ∗ _) ?_
  refine wr_sep_apply_left hstk_back ?_
  sep_perm

end BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew
