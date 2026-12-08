/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoFindRecvChainIdxDecomp
import GeneratedLean.VDec.ProtoTripleApplyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2

/-!
# Shared Unmodified-Protocol Ratchet Helpers (`SynRatchet.RatchetProtoHelpers`)

`Protocol.DefsLayout.RatchetStateOwn` hardcodes `senderRatchetKeyPrivate := []` on receiver chains
(`ProtoChainData.ofReceiverChain`), and `DoubleRatchet1.consume_message_key_atom_ok` requires the
panic-location descriptors (`ProtocolRatchetPanicLocRoCtx`). Across the synthetic ratchet mutants
(`Synthetic/Bug03` retaining a 32-byte `sender_ratchet_key_private`, `Synthetic/Bug11` shifting
line numbers in `double_ratchet.rs`), the mutated `try_decrypt_with_state` calls the **unmodified**
`Protocol` atoms `RatchetState::consume_message_key` (on the zero-jump `counter = ck.index` path)
and `TripleRatchet::apply_to_session_state`.

This module defines `RatchetStateOwnProto` / `TripleRatchetOwnProto` parameterized by an explicit
`rcChs : List ProtoChainData` and proves three `0-sorry` contracts directly against the existing
unmodified `Protocol` atoms (with zero edits to `LibsignalBinary/`):
1. `find_receiver_chain_index_proto_ok` over `ProtoFindRecvChainIdxDecomp` (and arbitrary 8-byte
   `cst8_off38` payload via `ProtocolFindRecvChainCtx`),
2. `consume_message_key_zero_jump_proto_ok` for the `0`-iteration (`counter = ck.index`) path
   (requiring zero panic-location `.rodata` atoms),
3. `tr_apply_to_session_state_proto_ok` over `ProtoTripleApplyDecomp` (`senderChain = some _`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow
  emp emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  bupd_intro bupd_mono bupd_frame_r bupd_sepConj pers_dup
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainHmac messageKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet MessageType
)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolSessionCoreCtx ProtocolRatchetPqxdhCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym subtleBlackBoxDalekSym sha256CompressSym
  ro_alias_cst16_off1a0 ro_alias_cst16_off3b0
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolFindRecvChainCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord messageTypeByte PublicKeyAt PrivateKeyAt IdentityKeyAt ChainKeyAt
  OptSenderChainAt RustVecU8Own VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueVecMkSpec dropGlueVecChainSpec
  drop_glue_vec_message_key_atom_ok drop_glue_vec_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec publicKeyEqSym publicKeyDeserializeSym
  publicKeyEqSpec CurvePubKeyResultOwn publicKeyDeserializeSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
  privateKeySerializeSpec private_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Atom hmacSha256Spec hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  hmac_sha256_atom_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenValOwn keyToBytes32_bytesToKey32_of_len32
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_contradict_false reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  ptsToU64_pair_eq alloc_u8_pure ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  memcpy_in_rt SimdCsEq simdCsEq_refl simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed leBytes128_pair_of_len32 dealloc_no_refund_in_runtime_ctx
  slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetConsumeMessageKeyAtom ratchetConsumeMessageKeySym
  ConsumeMessageKeyResultOwn FindIdxRetRegs publicKey_deserialize_serialize
  protoChainSliceOwn_split findIdx_lt_length
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ConsumeSavedRegs consume_epilogue_7b0 protoChainSliceOwn_set
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  simdCsEq_after_call pack_vec32_full merge_post_stack_384 drop_old_opt_ck_590
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2 (
  reach_344_from_288 split_entry_frame_480 split_288_stack merge_96_to_160
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyToSessionStateAtom trApplyToSessionStateSym applyTrProto
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed
  orr_4_of_align16 cst16_off3b0_extract cst16_off3b0_le128 tr_forget_iks tr_forget_rs_tail
  someScBytes someScBytes_len optSenderChain_some_eq
)
open LibsignalBinary.Generated.Protocol (
  cst16_off1a0Atom cst16_off1b0Atom cst8_off38Atom
  cst16_off170Atom cst16_off3b0Atom cst16_off3b0AtomId
)
open GeneratedLean.VDec.ProtoFindRecvChainIdxDecomp (
  protoFindRecvChainIdxMachCFG protoFindRecvChainIdxHints protoFindRecvChainIdxIR
  protoFindRecvChainIdx_decompiled protoFindRecvChainIdx_all64
  protoFindRecvChainIdx_ir_0 protoFindRecvChainIdx_ir_1 protoFindRecvChainIdx_ir_2
  protoFindRecvChainIdx_ir_3 protoFindRecvChainIdx_ir_4 protoFindRecvChainIdx_ir_7
  protoFindRecvChainIdx_ir_8
)
open GeneratedLean.VDec.ProtoTripleApplyDecomp (
  protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
  protoTripleApply_decompiled protoTripleApply_all64
  protoTripleApply_ir_0 protoTripleApply_ir_1 protoTripleApply_ir_2 protoTripleApply_ir_3
  protoTripleApply_ir_4 protoTripleApply_ir_8 protoTripleApply_ir_9 protoTripleApply_ir_10
  protoTripleApply_ir_11 protoTripleApply_ir_12 protoTripleApply_ir_13 protoTripleApply_ir_14
  protoTripleApply_ir_15 protoTripleApply_ir_16 protoTripleApply_ir_17 protoTripleApply_ir_18
  protoTripleApply_ir_19 protoTripleApply_ir_20 protoTripleApply_ir_21 protoTripleApply_ir_25
  protoTripleApply_ir_26 protoTripleApply_ir_27 protoTripleApply_ir_28 protoTripleApply_ir_29
  protoTripleApply_ir_30 protoTripleApply_ir_31
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallPost abiCallSpec abiCallSpecSret abiCallOk_conseq_bupd_ctx
  irFnOkWith_abi2 irFnOkWith_abi3 calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Generalized `RatchetState` / `TripleRatchet` Spatial Layouts -/

/-- `176`-byte `RatchetState` whose `receiver_chains` holds arbitrary `ProtoChainData` entries
(allowing non-empty `senderRatchetKeyPrivate` under `Synthetic/Bug03`). -/
@[expose] def RatchetStateOwnProto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (rs : RatchetState) (rcChs : List ProtoChainData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 176 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    VecProtoChainOwn block ptr dq rcChs ∗
    OptSenderChainAt (ptr + 0x18#64) dq rs.senderChain ∗
    ptsTo (ptr + 0x80#64) dq (keyToBytes32 rs.rootKey) ∗
    ptsToU64 (ptr + 0xa0#64) dq (BitVec.ofNat 64 rs.maxForwardJumps) ∗
    ptsToU32 (ptr + 0xa8#64) dq rs.previousCounter ∗
    ptsTo (ptr + 0xac#64) dq pad

/-- `264`-byte `TripleRatchet` carrying `RatchetStateOwnProto` with arbitrary `rcChs`. -/
@[expose] def TripleRatchetOwnProto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData) : SepProp :=
  ⌜ptr.toNat + 264 ≤ 2 ^ 64⌝ ∗
  RatchetStateOwnProto block ptr dq tr.ratchet rcChs ∗
  RustVecU8Own block (ptr + 0xb0#64) dq tr.pqrState ∗
  IdentityKeyAt (ptr + 0xc8#64) dq tr.localIdentityKey ∗
  IdentityKeyAt (ptr + 0xe8#64) dq tr.remoteIdentityKey

/-- `rcChs` matches `rcs` on `senderRatchetKey` bytes (regardless of `senderRatchetKeyPrivate`). -/
@[expose] def RecvChainsMatchKeys (rcs : List ReceiverChain) (rcChs : List ProtoChainData) : Prop :=
  List.Forall₂ (fun rc ch => ch.senderRatchetKey = rc.senderRatchetKey.serialize) rcs rcChs

theorem recvChainsMatchKeys_length {rcs : List ReceiverChain} {rcChs : List ProtoChainData}
    (h : RecvChainsMatchKeys rcs rcChs) : rcChs.length = rcs.length :=
  h.length_eq.symm

/-! ## 2. `find_receiver_chain_index` Over Arbitrary `rcChs` -/

/-- `RatchetState::find_receiver_chain_index` spec generalized to `ProtoChainData` slices
whose `senderRatchetKey` entries match `rcs`. -/
@[expose] def findReceiverChainIndexProtoSpec (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 rcChs.length ∧ rb.x2 = theirEkPtr ∧
      RecvChainsMatchKeys rcs rcChs ∧
      104 * rcChs.length < 2 ^ 63 ∧
      (rcChs.length = 0 ∨ bufPtr.toNat + 104 * rcChs.length ≤ 2 ^ 64)⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ rb' =>
    ⌜FindIdxRetRegs rb' (rcs.findIdx? (fun c => c.senderRatchetKey == theirEk))⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

#derive_abi_frames findReceiverChainIndexProtoSpec

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem orr1_eq_add1 {p : BitVec 64} (hal : p.toNat % 8 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hlt := p.isLt
  have hadd_tn : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  ext i hi; rw [BitVec.getElem_or]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd_tn, show (1#64 : BitVec 64).toNat = 1 from rfl]
  cases i with
  | zero => simp [show p.toNat % 2 = 0 by omega, show (p.toNat + 1) % 2 = 1 by omega]
  | succ j => simp [Nat.testBit_succ, show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

private theorem mul104_ofNat_eq (n : Nat) :
    BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show 104 % 2 ^ 64 = 104 from rfl, Nat.mul_comm, Nat.mul_mod_mod]

private def findIdxFrom {α : Type} (p : α → Bool) (idx : Nat) : List α → Option Nat
  | [] => none
  | x :: xs => if p x then some idx else findIdxFrom p (idx + 1) xs

private theorem findIdxFrom_eq_go {α : Type} (p : α → Bool) (idx : Nat) (xs : List α) :
    findIdxFrom p idx xs = List.findIdx?.go p xs idx := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    simp only [findIdxFrom, List.findIdx?.go]
    split <;> [rfl; exact ih (idx + 1)]

private theorem findIdxFrom_zero {α : Type} (p : α → Bool) (xs : List α) :
    findIdxFrom p 0 xs = xs.findIdx? p :=
  findIdxFrom_eq_go p 0 xs

private def findIdxCallees (pl : LinkPlacement) (dqRs dqEk : Dfrac)
    (theirEkPtr : BitVec 64) (theirEk : PublicKey) : CalleeEnv :=
  calleeEnvOfList pl protoFindRecvChainIdxMachCFG.symSigs [
    fun s => ∃ sretPtr slicePtr bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqRs bs),
    fun _ => False,
    fun s => ∃ ptrA pkA, s = abiCallSpec 2 1 (publicKeyEqSpec ptrA theirEkPtr .full dqEk pkA theirEk)
  ]

/-- `RatchetState::find_receiver_chain_index` generalized to arbitrary `rcChs : List ProtoChainData`
matching `rcs` on `senderRatchetKey`, and arbitrary 8-byte `cst8Bytes` at `cst8_off38Atom.id`
(allowing shifted source-line constants as in `Synthetic/Bug11`). -/
theorem find_receiver_chain_index_proto_any_cst8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (cst8Bytes : List (BitVec 8)) (hcst8_len : cst8Bytes.length = 8)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl)
    (hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl)
    (h38_pts : ctx ⊢ ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded cst8Bytes)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqRs dqEk rcs rcChs theirEk) := by
  have hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off1a0 hpl))
  have h1a0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes :=
    Entails.trans hro1a0 (roDataAtomLoaded_noRelocs rfl (by decide))
  have h1b0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes :=
    Entails.trans hro1b0 (roDataAtomLoaded_noRelocs rfl (by decide))
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
    ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded cst8Bytes
  have hro_ctx : ctx ⊢ roCtx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono h1a0_pts (Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono h1b0_pts h38_pts)))
  let spec := findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqRs dqEk rcs rcChs theirEk
  let specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => roCtx ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  have hnoVen : ∀ r, r ∈ findRecvChainIdxAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt findRecvChainIdxAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers findRecvChainIdxAtom.id r.offset
  have hcallees : CalleeAbiEnv onExit findRecvChainIdxAtom pl ctx 80
      protoFindRecvChainIdxMachCFG.symSigs (findIdxCallees pl dqRs dqEk theirEkPtr theirEk)
      protoFindRecvChainIdxMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList fun i _ h => ?_
    match i with
    | 0 =>
      cases h
      exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sp, sl, bs, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyDeserializeSpec]; omega,
          public_key_deserialize_sym_ok sp sl dqRs bs hpl hcore hlog hlog_align hlog_bnd⟩
    | 1 => cases h; exact calleeEntryOk_data
    | 2 =>
      cases h
      exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨pA, pkA, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyEqSpec]; omega,
          public_key_eq_sym_ok pA theirEkPtr .full dqEk pkA theirEk hpl hcore hbb⟩
    | _ + 3 => simp at h
  have hsym3 : (findIdxCallees pl dqRs dqEk theirEkPtr theirEk).symAddr 3 = pl.atomAddr cst16_off1a0Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst16_off1a0Atom]
  have hsym4 : (findIdxCallees pl dqRs dqEk theirEkPtr theirEk).symAddr 4 = pl.atomAddr cst16_off1b0Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst16_off1b0Atom]
  have hsym5 : (findIdxCallees pl dqRs dqEk theirEkPtr theirEk).symAddr 5 = pl.atomAddr cst8_off38Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst8_off38Atom]
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hro_ctx) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    findRecvChainIdxAtom protoFindRecvChainIdxMachCFG protoFindRecvChainIdxHints protoFindRecvChainIdxIR
    (findIdxCallees pl dqRs dqEk theirEkPtr theirEk) specC 3 2 80 hcode
    protoFindRecvChainIdx_decompiled protoFindRecvChainIdx_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi3 fun ab a0 a1 a2 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoFindRecvChainIdxIR.allocas 0 =
    ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp from rfl]
  have hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64 := Nat.le_trans (hab.1 0 192 rfl).2 (by decide)
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2 0 0 rfl
  conv => enter [7]; dsimp only [specC, spec, findReceiverChainIndexProtoSpec, roCtx]
  ir_pure_left ⟨hx0, hx1, hx2, hmatchAll, h104, hbufOr⟩
  subst a0 a1 a2
  ir_blk protoFindRecvChainIdx_ir_0
  ir_undef u0
  cases hmatchAll with
  | nil =>
    simp only [List.length_nil]
    ir_branch hz; swap; · exfalso; revert hz; decide
    ir_blk protoFindRecvChainIdx_ir_7
    ir_blk protoFindRecvChainIdx_ir_8
    dsimp only [abiCallPost, specC, spec, findReceiverChainIndexProtoSpec, List.findIdx?_nil, FindIdxRetRegs]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((ProtoChainSliceOwn block bufPtr dqRs [] ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗
        (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)))
      (sepConj_mono_left _ (Entails.trans ?_ (bupd_intro _)))
    exact pure_sepConj_intro_left rfl Entails.rfl
  | @cons rc ch rest rcsRest hhd_key htl_match =>
    have hlen_ne0 : BitVec.ofNat 64 (ch :: rcsRest).length ≠ 0#64 := by
      simp only [List.length_cons] at h104 ⊢; bv_omega
    ir_branch hz; · exfalso; exact hlen_ne0 (by simpa [beq_iff_eq] using hz)
    have hab0_sp1 : ptsToUninit (ab 0) 192 =
        (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 160) := by
      conv_lhs =>
        rw [show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide),
            show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
      simp only [sepConj_assoc]
    ir_sep_rw [hab0_sp1]
    ir_blk protoFindRecvChainIdx_ir_1
    have hf_ab32 : (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE cst16_off1b0Atom.bytes 0)) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE cst16_off1a0Atom.bytes 0)) ∗
        ptsToUninit (ab 0 + 32#64) 160) ⊢ |==> ptsToUninit (ab 0) 192 := by
      sep_rw [ptsTo_to_uninit (p := ab 0) (bs := leBytes128 (word128OfBytesLE cst16_off1b0Atom.bytes 0))
                (n := 16) (AtomSep.Pure.leBytes128_length _),
              ptsTo_to_uninit (p := ab 0 + 16#64) (bs := leBytes128 (word128OfBytesLE cst16_off1a0Atom.bytes 0))
                (n := 16) (AtomSep.Pure.leBytes128_length _)]
      refine Entails.trans ?_ (bupd_intro _)
      rw [hab0_sp1]; sep_cancel
    ir_sep_apply hf_ab32
    have horr : ((ab 0 + BitVec.ofInt 64 40) ||| 1#64) = ab 0 + 41#64 := by
      change ((ab 0 + 40#64) ||| 1#64) = ab 0 + 41#64
      rw [orr1_eq_add1 (by bv_omega)]; bv_omega
    rw [horr, show BitVec.zeroExtend 64 104#32 = 104#64 from rfl,
        show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, mul104_ofNat_eq]
    have hcurBnd : bufPtr.toNat + 104 * (ch :: rcsRest).length ≤ 2 ^ 64 := hbufOr.resolve_left (by simp)
    have hret_post : ∀ (tag idxV : BitVec 64) (res : Option Nat),
        (match res with | some i => tag = 1#64 ∧ idxV = BitVec.ofNat 64 i | none => tag = 0#64) →
        res = (rc :: rest).findIdx? (fun c => c.senderRatchetKey == theirEk) →
        IRReaches protoFindRecvChainIdxIR (findIdxCallees pl dqRs dqEk theirEkPtr theirEk) ab
          (fun rv => abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (ch :: rcsRest).length), .i64 theirEkPtr] 2 rv ∗
            ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)
          8 [.i64 tag, .i64 idxV]
          (ProtoChainSliceOwn block bufPtr dqRs (ch :: rcsRest) ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ roCtx)
          (tailPost := abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (ch :: rcsRest).length), .i64 theirEkPtr] 2) := by
      intro tag idxV res htag hres
      ir_blk protoFindRecvChainIdx_ir_8
      dsimp only [abiCallPost, specC, spec, findReceiverChainIndexProtoSpec, FindIdxRetRegs]
      rw [← hres]
      refine Entails.trans (by sep_cancel : _ ⊢
        ((ProtoChainSliceOwn block bufPtr dqRs (ch :: rcsRest) ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗
          (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp))) (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (bupd_intro _)
      exact pure_sepConj_intro_left (by cases res <;> simpa using htag) Entails.rfl
    have hab0_sp2 : ptsToUninit (ab 0) 192 =
        (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 40 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80) := by
      conv_lhs =>
        rw [show (192 : Nat) = 112 + 80 from rfl, ptsToUninit_add (by decide),
            show (112 : Nat) = 80 + 32 from rfl, ptsToUninit_add (by decide),
            show (80 : Nat) = 40 + 40 from rfl, ptsToUninit_add (by decide)]
      simp only [sepConj_assoc]
    have hloop : ∀ (remR : List ReceiverChain) (remC : List ProtoChainData)
        (hm : RecvChainsMatchKeys remR remC) (idx : Nat) (curPtr : BitVec 64)
        (v6 v7 v8 : BitVec 64) (d8 : BitVec 128) (Frame : SepProp),
        remC ≠ [] →
        104 * (idx + remC.length) < 2 ^ 63 →
        curPtr.toNat + 104 * remC.length ≤ 2 ^ 64 →
        findIdxFrom (fun c => c.senderRatchetKey == theirEk) idx remR =
          (rc :: rest).findIdx? (fun c => c.senderRatchetKey == theirEk) →
        (ProtoChainSliceOwn block curPtr dqRs remC ∗ Frame ⊢
          ProtoChainSliceOwn block bufPtr dqRs (ch :: rcsRest)) →
        IRReaches protoFindRecvChainIdxIR (findIdxCallees pl dqRs dqEk theirEkPtr theirEk) ab
          (fun rv => abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (ch :: rcsRest).length), .i64 theirEkPtr] 2 rv ∗
            ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)
          4 [.i64 (curPtr + 16#64), .i64 (ab 0 + 41#64), .i64 theirEkPtr, .i64 1#64,
             .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 (104 * remC.length)),
             .i64 v6, .i64 v7, .i64 v8, .v128 d8]
          (ProtoChainSliceOwn block curPtr dqRs remC ∗ Frame ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ roCtx)
          (tailPost := abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (ch :: rcsRest).length), .i64 theirEkPtr] 2) := by
      intro remR remC hm
      induction hm with
      | nil => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
      | @cons hdR hdC tlR tlC hkey htl ih =>
        intro idx curPtr v6 v7 v8 d8 Frame _ h104_r hcur_r hfind_eq hframe
        simp only [ProtoChainSliceOwn]
        have hunf_hd : ProtoChainOwn block curPtr dqRs hdC =
            (⌜curPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
              (∃ₛ cap : Nat, ∃ₛ pBuf : BitVec 64,
                ⌜curPtr.toNat + 24 ≤ 2 ^ 64 ∧ hdC.senderRatchetKey.length ≤ cap ∧
                  cap < 2 ^ 63 ∧ pBuf ≠ 0#64 ∧ pBuf.toNat + cap ≤ 2 ^ 64⌝ ∗
                ptsToU64 curPtr dqRs (BitVec.ofNat 64 cap) ∗
                ptsToU64 (curPtr + 8#64) dqRs pBuf ∗
                ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
                if cap = 0 then emp
                else ptsTo pBuf dqRs hdC.senderRatchetKey ∗
                  if dqRs = .full then
                    ptsToUninit (pBuf + BitVec.ofNat 64 hdC.senderRatchetKey.length) (cap - hdC.senderRatchetKey.length) ∗
                    block pBuf cap
                  else emp) ∗
              RustVecU8Own block (curPtr + 24#64) dqRs hdC.senderRatchetKeyPrivate ∗
              VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs hdC.messageKeys ∗
              OptProtoChainKeyOwn block (curPtr + 72#64) dqRs hdC.chainKey) := rfl
        ir_sep_rw [hunf_hd]
        ir_pure_left hcur104
        ir_exists pkCap; ir_exists pkBuf; ir_pure_left ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩
        have hser33 : hdC.senderRatchetKey.length = 33 := by
          rw [hkey]; rcases hdR.senderRatchetKey with ⟨⟨bs, hbs⟩⟩; simp [PublicKey.serialize, hbs]
        have hpkCap_nz : pkCap ≠ 0 := by omega
        simp only [hpkCap_nz, ↓reduceIte]
        have hpack_hd :
            (ptsToU64 curPtr dqRs (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
              ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
              ptsTo pkBuf dqRs hdC.senderRatchetKey ∗
              (if dqRs = .full then ptsToUninit (pkBuf + BitVec.ofNat 64 hdC.senderRatchetKey.length) (pkCap - hdC.senderRatchetKey.length) ∗ block pkBuf pkCap else emp) ∗
              RustVecU8Own block (curPtr + 24#64) dqRs hdC.senderRatchetKeyPrivate ∗
              VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs hdC.messageKeys ∗
              OptProtoChainKeyOwn block (curPtr + 72#64) dqRs hdC.chainKey) ⊢
            ProtoChainOwn block curPtr dqRs hdC := by
          rw [hunf_hd]; refine pure_sepConj_intro_left hcur104 ?_
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkCap))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkBuf))
          simp only [hpkCap_nz, ↓reduceIte]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩ Entails.rfl))
          sep_cancel
        ir_sep_rw [hab0_sp2]
        ir_blk protoFindRecvChainIdx_ir_4
        rw [show (curPtr + 16#64) + 0xfffffffffffffff8#64 = curPtr + 8#64 by bv_omega]
        ir_call (publicKeyDeserializeSpec (ab 0 + 40#64) pkBuf dqRs hdC.senderRatchetKey)
        swap; · exact ⟨rfl, rfl, rfl, by omega, by bv_omega, by omega⟩
        rw [hkey, publicKey_deserialize_serialize]
        rw [hkey] at hpack_hd
        dsimp only [CurvePubKeyResultOwn]
        ir_exists pad7; ir_pure_left ⟨_, hpad7⟩
        ir_steps
        ir_branch hne1; swap; · exfalso; revert hne1; decide
        have hunf_pk : PublicKeyAt (ab 0 + 41#64) .full hdR.senderRatchetKey =
            (⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 41#64) .full hdR.senderRatchetKey.bytes.toList) := rfl
        have h41 : (ab 0 + 40#64) + 1#64 = ab 0 + 41#64 := by bv_omega
        rw [h41]
        ir_sep_rw [hunf_pk]
        ir_pure_left _
        have hpk_sp : ptsTo (ab 0 + 41#64) .full hdR.senderRatchetKey.bytes.toList =
            (ptsTo (ab 0 + 41#64) .full (hdR.senderRatchetKey.bytes.toList.take 16) ∗
             ptsTo (ab 0 + 57#64) .full (hdR.senderRatchetKey.bytes.toList.drop 16)) := by
          have hl := hdR.senderRatchetKey.bytes.toList_length
          have ha := ptsTo_append (addr := ab 0 + 41#64) (dq := .full)
            (bs1 := hdR.senderRatchetKey.bytes.toList.take 16)
            (bs2 := hdR.senderRatchetKey.bytes.toList.drop 16) (by simp [hl])
          simp only [List.take_append_drop, List.length_take, hl, show min 16 32 = 16 from rfl,
            BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
        ir_sep_rw [hpk_sp]
        refine IRReaches.step rfl ?_
        dsimp only [VDec.IR.wpBlock, protoFindRecvChainIdx_ir_2]
        refine VDec.IR.wpOps_step ⟨.full, hdR.senderRatchetKey.bytes.toList.take 16,
          hdR.senderRatchetKey.bytes.toList.drop 16, _,
          by simp [hdR.senderRatchetKey.bytes.toList_length],
          by simp [hdR.senderRatchetKey.bytes.toList_length],
          by
            change _ ⊢ ptsTo (ab 0 + 41#64) .full _ ∗ ptsTo ((ab 0 + 41#64) + 16#64) .full _ ∗ _
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm, ?_⟩
        ir_steps
        have hle32 : (ptsTo (ab 0 + 80#64) .full
              (leBytes128 (word128OfBytesLE (hdR.senderRatchetKey.bytes.toList.take 16) 0)) ∗
            ptsTo (ab 0 + 80#64 + 16#64) .full
              (leBytes128 (word128OfBytesLE (hdR.senderRatchetKey.bytes.toList.drop 16) 0))) =
            ptsTo (ab 0 + 80#64) .full hdR.senderRatchetKey.bytes.toList := by
          have hl := hdR.senderRatchetKey.bytes.toList_length
          have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := hdR.senderRatchetKey.bytes.toList.take 16) (off := 0) (by simp [hl])
          have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := hdR.senderRatchetKey.bytes.toList.drop 16) (off := 0) (by simp [hl])
          have hcat : leBytes128 (word128OfBytesLE (hdR.senderRatchetKey.bytes.toList.take 16) 0) ++
              leBytes128 (word128OfBytesLE (hdR.senderRatchetKey.bytes.toList.drop 16) 0) =
              hdR.senderRatchetKey.bytes.toList := by
            rw [h1, h2]
            simp only [List.drop_zero, List.take_take, Nat.min_self,
              List.take_of_length_le (show (hdR.senderRatchetKey.bytes.toList.drop 16).length ≤ 16 by simp [hl]),
              List.take_append_drop]
          conv => rhs; rw [← hcat, ptsTo_append (by simp)]
          simp only [AtomSep.Pure.leBytes128_length]
        conv => enter [5]; dsimp only [VDec.IR.envGet, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, VDec.IR.Val.as64]
        rw [show (ab 0 + 41#64) + 16#64 = ab 0 + 57#64 by bv_omega]
        ir_sep_rw [hle32]
        have hpack_pk80 : ptsTo (ab 0 + 80#64) .full hdR.senderRatchetKey.bytes.toList ⊢
            PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey :=
          pure_sepConj_intro_left (by bv_omega) Entails.rfl
        ir_sep_apply hpack_pk80
        ir_call (publicKeyEqSpec (ab 0 + 80#64) theirEkPtr .full dqEk hdR.senderRatchetKey theirEk) with eqRet
        swap; · exact ⟨rfl, rfl⟩
        ir_pure_left heqRet; subst eqRet
        ir_steps
        have hf_ab192 : (ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
            ptsTo (ab 0 + 41#64) .full (hdR.senderRatchetKey.bytes.toList.take 16) ∗
            ptsTo (ab 0 + 57#64) .full (hdR.senderRatchetKey.bytes.toList.drop 16) ∗
            ptsTo (ab 0 + (40#64 + 33#64)) .full pad7 ∗ PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey ∗
            ptsToUninit (ab 0 + 112#64) 80) ⊢ |==> ptsToUninit (ab 0) 192 := by
          have h1 : ptsToU8 (ab 0 + 40#64) .full 0#8 ⊢ |==> ptsToUninit (ab 0 + 40#64) 1 :=
            ptsTo_to_uninit (p := ab 0 + 40#64) (bs := [0#8]) (n := 1) rfl
          have h2 : ptsTo (ab 0 + 41#64) .full (hdR.senderRatchetKey.bytes.toList.take 16) ∗
              ptsTo (ab 0 + 57#64) .full (hdR.senderRatchetKey.bytes.toList.drop 16) ⊢
              |==> ptsToUninit (ab 0 + 41#64) 32 := by
            rw [← hpk_sp]; exact ptsTo_to_uninit (p := ab 0 + 41#64) (bs := hdR.senderRatchetKey.bytes.toList) (n := 32) hdR.senderRatchetKey.bytes.toList_length
          have h3 : ptsTo (ab 0 + (40#64 + 33#64)) .full pad7 ⊢ |==> ptsToUninit (ab 0 + 73#64) 7 := by
            rw [show ab 0 + (40#64 + 33#64) = ab 0 + 73#64 by bv_omega]
            exact ptsTo_to_uninit (p := ab 0 + 73#64) (bs := pad7) (n := 7) hpad7
          have h4 : PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey ⊢ |==> ptsToUninit (ab 0 + 80#64) 32 :=
            pure_sepConj_elim_left fun _ =>
              ptsTo_to_uninit (p := ab 0 + 80#64) (bs := hdR.senderRatchetKey.bytes.toList) (n := 32) hdR.senderRatchetKey.bytes.toList_length
          have bp := fun {A B C D : SepProp} (ha : A ⊢ |==> C) (hb : B ⊢ |==> D) =>
            Entails.trans (sepConj_mono ha hb) (bupd_sepConj C D)
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ (bp h1 (bp h2 (bp h3 h4)))) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          rw [hab0_sp2, show (40 : Nat) = 33 + 7 from rfl, ptsToUninit_add (addr := ab 0 + 40#64) (by decide),
              show (33 : Nat) = 1 + 32 from rfl, ptsToUninit_add (addr := ab 0 + 40#64) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        cases hmatch : (hdR.senderRatchetKey == theirEk) with
        | true =>
          simp only [↓reduceIte]
          ir_branch hbit; swap; · exfalso; revert hbit; decide
          ir_sep_apply hf_ab192
          ir_sep_apply hpack_hd
          refine IRReaches.conseq (by
            refine Entails.trans (by sep_cancel : _ ⊢
              (ProtoChainOwn block curPtr dqRs hdC ∗
                ProtoChainSliceOwn block (curPtr + 104#64) dqRs tlC ∗ Frame) ∗ _)
              (sepConj_mono_left _ (Entails.trans (by simp only [ProtoChainSliceOwn]; sep_cancel) hframe)))
            (hret_post 1#64 (BitVec.ofNat 64 idx) (some idx) ⟨rfl, rfl⟩
              (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ir_branch hbit; · exfalso; revert hbit; decide
          ir_sep_apply hf_ab192
          ir_sep_apply hpack_hd
          ir_blk protoFindRecvChainIdx_ir_3
          cases htl with
          | nil =>
            simp only [List.length_cons, List.length_nil]
            ir_branch heq0; swap; · exfalso; revert heq0; decide
            ir_blk protoFindRecvChainIdx_ir_7
            refine IRReaches.conseq (by
              refine Entails.trans (by sep_cancel : _ ⊢
                (ProtoChainOwn block curPtr dqRs hdC ∗
                  ProtoChainSliceOwn block (curPtr + 104#64) dqRs [] ∗ Frame) ∗ _)
                (sepConj_mono_left _ (Entails.trans (by simp only [ProtoChainSliceOwn]; sep_cancel) hframe)))
              (hret_post 0#64 _ none rfl (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
          | @cons hdR2 hdC2 tlR2 tlC2 hkey2 htl2 =>
            ir_branch heq0
            · exfalso
              have hne104 : BitVec.ofNat 64 (104 * (hdC :: hdC2 :: tlC2).length) ≠ 104#64 := by
                intro h0; have ht := congrArg BitVec.toNat h0
                have hlt : 104 * (hdC :: hdC2 :: tlC2).length < 2 ^ 64 := by simp at h104_r ⊢; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (104#64 : BitVec 64).toNat = 104 from rfl] at ht
                simp at ht
              exact hne104 (by simpa [AtomSep.subPState] using heq0)
            have hsub104 : BitVec.ofNat 64 (104 * (hdC :: hdC2 :: tlC2).length) - 104#64 =
                BitVec.ofNat 64 (104 * (hdC2 :: tlC2).length) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by bv_omega
            have hptr104 : (curPtr + 16#64) + 104#64 = (curPtr + 104#64) + 16#64 := by bv_omega
            rw [hsub104, hadd1, hptr104]
            refine IRReaches.conseq ?_
              (ih (idx + 1) (curPtr + 104#64) _ _ _ _ (ProtoChainOwn block curPtr dqRs hdC ∗ Frame)
                (by simp) (by simp at h104_r ⊢; omega) (by simp at hcur_r ⊢; bv_omega)
                (by rw [← hfind_eq]; simp [findIdxFrom, hmatch])
                (Entails.trans (by simp only [ProtoChainSliceOwn]; sep_cancel) hframe))
            sep_cancel
    refine IRReaches.conseq ?_
      (hloop (rc :: rest) (ch :: rcsRest) (.cons hhd_key htl_match) 0 bufPtr _ _ _ _ emp
        (by simp) (by simpa using h104) hcurBnd (findIdxFrom_zero _ _) (by sep_cancel))
    dsimp only [roCtx]; sep_cancel

/-- `RatchetState::find_receiver_chain_index` generalized to arbitrary `rcChs : List ProtoChainData`
matching `rcs` on `senderRatchetKey`. -/
theorem find_receiver_chain_index_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqRs dqEk rcs rcChs theirEk) := by
  intro rb cap hsp hcap
  have h38 : ctx ⊢ LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCst8Ctx pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (Entails.trans
    (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono Entails.rfl h38))) ?_
  dsimp only [LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCst8Ctx]
  sym_open_inv as ⟨bs, hbs⟩
  have hctx_l : (ctx ∗ ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded bs) ⊢ ctx :=
    AtomSep.sepConj_elim_left _ _
  have hcall := find_receiver_chain_index_proto_any_cst8_ok
    (ctx := ctx ∗ ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded bs)
    block bufPtr theirEkPtr dqRs dqEk rcs rcChs theirEk bs hbs hpl
    (Entails.trans hctx_l hcore)
    (Entails.trans hctx_l (Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)))
    (Entails.trans hctx_l (Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)))
    (AtomSep.sepConj_elim_right _ _)
    (Entails.trans hctx_l hro)
    (Entails.trans hctx_l hlog)
    (AbiCallOk.mono_ctx hctx_l hbb) hlog_align hlog_bnd
  exact Reaches.mono_pre (by sep_perm) (hcall rb cap hsp hcap)

/-! ## 3. Zero-Jump `RatchetState::consume_message_key` Over Arbitrary `rcChs` -/

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexProtoSpec_frameX16 findReceiverChainIndexProtoSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem req_32_le_max : 32 ≤ MAX_MALLOC_REQ := by decide

/-- Zero-jump (`counter = ck.index`, `ck.index ≠ 0xffffffff`, `findReceiverChainIndex = some ci`)
spec for `RatchetState::consume_message_key` preserving `senderRatchetKeyPrivate` on all chains. -/
@[expose] def consumeMkZeroJumpProtoSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = ck.index ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      rs.maxForwardJumps < 2 ^ 64 ∧
      ck.index ≠ BitVec.allOnes 32 ∧
      RecvChainsMatchKeys rs.receiverChains rcChs ∧
      rs.findReceiverChainIndex theirEk = some ci ∧
      rcChs[ci]? = some ch0 ∧
      2 * mallocPhysCost 32 ≤ physAvail ∧ 2 * mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwnProto block rsPtr .full rs rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr .full ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
    RatchetStateOwnProto block rsPtr .full rs
      (rcChs.set ci { ch0 with chainKey := some (.ofChainKey (step1 F ck)) }) ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ptsToUninit ckPtr 36 ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap (physAvail - 2 * mallocPhysCost 32) (slotsAvail - 2 * mallocSlotsCost 32)

#derive_abi_frames consumeMkZeroJumpProtoSpec

private theorem vecProtoChain_payload_split_proto (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcCap : Nat) (rcChs : List ProtoChainData)
    (hrcLe : rcChs.length ≤ rcCap) :
    (if rcCap = 0 then emp
      else ProtoChainSliceOwn block rcBuf .full rcChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
        block rcBuf (104 * rcCap)) =
    (ProtoChainSliceOwn block rcBuf .full rcChs ∗
      if rcCap = 0 then emp
      else ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
        block rcBuf (104 * rcCap)) := by
  by_cases hc0 : rcCap = 0
  · subst hc0
    have hnil : rcChs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [ProtoChainSliceOwn]
  · simp [hc0]

private theorem pack_ratchetStateProto_full (block : BitVec 64 → Nat → SepProp)
    (rsPtr : BitVec 64) (rs : RatchetState) (rcChs : List ProtoChainData)
    (padRs : List (BitVec 8)) (rcCap : Nat) (rcBuf : BitVec 64)
    (hrs176 : rsPtr.toNat + 176 ≤ 2 ^ 64) (hpadRs : padRs.length = 4)
    (hrs24 : rsPtr.toNat + 24 ≤ 2 ^ 64) (hrcLe : rcChs.length ≤ rcCap)
    (hrc63 : rcCap < 2 ^ 63) (hrc104 : 104 * rcCap < 2 ^ 63)
    (hrcNz : rcBuf ≠ 0#64) (hrcAl : rcBuf.toNat % 8 = 0)
    (hrcBnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    (ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (rsPtr + 8#64) .full rcBuf ∗
      ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rcChs.length) ∗
      ProtoChainSliceOwn block rcBuf .full rcChs ∗
      (if rcCap = 0 then emp
        else ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
          block rcBuf (104 * rcCap)) ∗
      OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
      ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
    RatchetStateOwnProto block rsPtr .full rs rcChs := by
  unfold RatchetStateOwnProto VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ padRs)
  refine pure_sepConj_intro_left ⟨hrs176, hpadRs⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcBuf))
  refine Entails.trans ?_ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hrs24, hrcLe, hrc63, hrc104, hrcNz, hrcAl, hrcBnd⟩ Entails.rfl))
  simp only [↓reduceIte]
  rw [vecProtoChain_payload_split_proto block rcBuf rcCap rcChs hrcLe]
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem consume_post_5d4_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rb0 r5d4 : MachineRegs) (sretPtr ckPtr : BitVec 64) (ck : ChainKey)
    (pa sa stackRem : Nat) (rsOwn ekOwn R : SepProp)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hhmac : ∀ paH saH outPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
        (hmacSha256Spec F (m.Heap paH saH) outPtr keyPtr dataPtr dqKey dqData key data))
    (hsp_bound : 480 ≤ rb0.sp.toNat)
    (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_hmac : 5120 ≤ stackRem)
    (hstack_alloc : m.mallocStackNeed ≤ stackRem)
    (hpa2 : 2 * mallocPhysCost 32 ≤ pa) (hsa2 : 2 * mallocSlotsCost 32 ≤ sa)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hckBnd : ckPtr.toNat + 36 ≤ 2 ^ 64)
    (hsp : r5d4.sp = rb0.sp - 480#64) (hfp : r5d4.x29 = (rb0.sp - 480#64) + 384#64)
    (hx0 : r5d4.x0 = (rb0.sp - 480#64) + 256#64) (hx1 : r5d4.x1 = ckPtr)
    (hx2 : r5d4.x2 = BitVec.ofNat 64 (keyToBytes32 ck.key).length)
    (hx3 : r5d4.x3 = (rb0.sp - 480#64) + 160#64) (hx4 : r5d4.x4 = 1#64)
    (hx19 : r5d4.x19 = 1#64) (hx21 : r5d4.x21 = ckPtr)
    (hx27 : r5d4.x27 = (rb0.sp - 480#64) + 256#64) (hsimd : SimdCsEq rb0 r5d4) :
    let spF := rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x5d4#64)
      (ctx ∗ regsOwn r5d4 ∗ StackBelow spF stackRem ∗
        ptsToUninit sretPtr 0x58 ∗
        ptsToUninit spF 88 ∗ ptsToU64 (spF + 88#64) .full sretPtr ∗
        ptsToUninit (spF + 96#64) 64 ∗
        ptsTo (spF + 160#64) .full [0x01#8] ∗ ptsToUninit (spF + 161#64) 31 ∗
        ptsToUninit (spF + 192#64) 64 ∗ ptsToUninit (spF + 256#64) 32 ∗
        ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0 ∗
        rsOwn ∗ ekOwn ∗
        ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
        ptsToU32 (ckPtr + 32#64) .full ck.index ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
            rsOwn ∗ ekOwn ∗ ptsToUninit ckPtr 36 ∗
            m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)) := by
  intro spF
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hh2_p1 : (spF + 256#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hh2_p2 : ckPtr.toNat + (keyToBytes32 ck.key).length ≤ 2 ^ 64 := by rw [hkey32]; omega
  have hh2_p3 : (keyToBytes32 ck.key).length < 2 ^ 60 := by rw [hkey32]; decide
  have hh2_p4 : (spF + 160#64).toNat + ([0x01#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  have hh2_p5 : ([0x01#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
  have hsret8_bnd : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hven5d4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5d4
  have hven5dc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5dc
  have hven5e8 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5e8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hr5d4 : r5d4 = { r5d4 with
      sp := spF, x29 := spF + 384#64, x0 := spF + 256#64, x1 := ckPtr,
      x2 := BitVec.ofNat 64 (keyToBytes32 ck.key).length,
      x3 := spF + 160#64, x4 := 1#64, x19 := 1#64, x21 := ckPtr, x27 := spF + 256#64 } := by
    cases r5d4; dsimp only at *; rw [hsp, hfp, hx0, hx1, hx2, hx3, hx4, hx19, hx21, hx27]
  rw [hr5d4]
  sym_call (hhmac (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full (keyToBytes32 ck.key) [0x01#8])
  have hs6 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x5dc
  sym_call hshim
  have hs7 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs6
  sym_steps to 0x5e8
  have hpa_rem : mallocPhysCost 32 ≤ pa - mallocPhysCost 32 := by rw [Nat.two_mul] at hpa2; omega
  have hsa_rem : mallocSlotsCost 32 ≤ sa - mallocSlotsCost 32 := by rw [Nat.two_mul] at hsa2; omega
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa - mallocPhysCost 32)
    (sa := sa - mallocSlotsCost 32) (n := 32) (by decide) req_32_le_max hpa_rem hsa_rem
  sym_call (rust_alloc_in_runtime_ctx m (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) hpl.runtime hrt hm)
  have hs8 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs7
  sym_branch hbr_oom2
  · simp only [beq_iff_eq] at hbr_oom2
    simp only [hbr_oom2, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let retSeedBuf := (‹MachineRegs›).x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := retSeedBuf) (n := 32)
      (by sep_frame; exact Entails.rfl) fun hretNe _ hretBnd => ?_
    have hseed32 : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32 :=
      hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
    rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 84) (by decide),
        ptsToUninit_add (addr := sretPtr + 4#64) (m := 4) (n := 80) (by decide),
        ptsToUninit_add (addr := (sretPtr + 4#64) + 4#64) (m := 16) (n := 64) (by decide),
        ptsToUninit_add (addr := ((sretPtr + 4#64) + 4#64) + 16#64) (m := 8) (n := 56) (by decide),
        ptsToUninit_add (addr := (((sretPtr + 4#64) + 4#64) + 16#64) + 8#64) (m := 4) (n := 52) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (sretPtr + 36#64) 52 (by sep_frame; exact Entails.rfl) fun tail52 htail52 => ?_
    sym_steps to 0x7b0
    rw [leBytes128_pair_of_len32 hseed32,
        Nat.sub_sub pa, ← Nat.two_mul (mallocPhysCost 32),
        Nat.sub_sub sa, ← Nat.two_mul (mallocSlotsCost 32)]
    refine reaches_forget_ptsTo ckPtr 32 (by sep_frame; exact Entails.rfl) hkey32 ?_
    refine reaches_forget_ptsTo (ckPtr + 32#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit ckPtr 32 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 88#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 160#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 256#64) 32 (by sep_frame; exact Entails.rfl) hseed32 ?_
    sep_rw [Entails.of_eq (merge_post_stack_384 spF)]
    have hpack_sret :
        (ptsToU32 sretPtr .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
          ptsTo (sretPtr + 4#64) .full pad4 ∗
          ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ++ leBytes64 retSeedBuf) ∗
          ptsToU64 (sretPtr + 24#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ∗
          ptsToU32 (sretPtr + 32#64) .full ck.index ∗
          ptsTo (sretPtr + 36#64) .full tail52 ∗
          ptsTo retSeedBuf .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
          m.Block retSeedBuf 32) ⊢
        ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) := by
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#32 from rfl,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
      have hv := pack_vec32_full m (sretPtr + 8#64) retSeedBuf
        (hmacWith F (keyToBytes32 ck.key) [0x01#8]) hsret8_bnd hseed32 hretNe hretBnd
      rw [show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]] at hv
      dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, ChainKey.messageKeys, chainHmac, messageKeySeed]
      change _ ⊢ ∃ₛ p4 t52 : List (BitVec 8),
        ⌜sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ p4.length = 4 ∧ t52.length = 52⌝ ∗
        ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full p4 ∗
        RustVecU8Own m.Block (sretPtr + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
        ptsToU32 (sretPtr + 32#64) .full ck.index ∗ ptsTo (sretPtr + 36#64) .full t52
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine Entails.trans ?_ (sepExists_intro _ tail52)
      rw [pure_eq_emp ⟨hsret_al, hsret_bnd, hpad4, htail52⟩, emp_sepConj]
      sep_rw [hv]; sep_frame
    sep_rw [hpack_sret]
    sym_bind_regs rbE
    exact Reaches.mono_pre (by sep_frame)
      (consume_epilogue_7b0 rb0 rbE stackRem
        (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
          rsOwn ∗ ekOwn ∗ ptsToUninit ckPtr 36 ∗
          m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)
        hcode hsp_bound hsp_al rfl (simdCsEq_v8_15 hs8))

set_option maxHeartbeats 600000 in
/-- Zero-jump (`counter = ck.index`) contract for `RatchetState::consume_message_key` preserving
arbitrary `senderRatchetKeyPrivate` on all receiver chains, parameterized by an explicit
`find_receiver_chain_index` contract (allowing shifted `cst8_off38` as in `Synthetic/Bug11`). -/
theorem consume_message_key_zero_jump_proto_of_find_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hfindIdx : ∀ bufPtr dqRs,
      AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexProtoSpec m.Block bufPtr theirEkPtr dqRs dqEk
          rs.receiverChains rcChs theirEk))
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hstack : 480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail stackNeed) := by
  dsimp only [ratchetConsumeMessageKeySym]; rw [hpl.sym_05]
  let stackRem := max 5120 (max m.mallocStackNeed m.freeStackNeed)
  refine AbiCallOk.conseq
    (spec := consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail (480 + stackRem))
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac := fun paH saH outPtr keyPtr dataPtr dqK dqD key data =>
    hmac_sha256_atom_ok F (m.Heap paH saH) outPtr keyPtr dataPtr dqK dqD key data
      hcrypto hpl.no_veneers (hsha paH saH) hmemcpy hmemset
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hst_hmac : 5120 ≤ stackRem := Nat.le_max_left _ _
  have hst_alloc : m.mallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hst_free : m.freeStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hst_find : 384 ≤ stackRem := by omega
  have hven528 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x528
  have hven54c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x54c
  have hven55c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x55c
  have hven568 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x568
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al
  dsimp only [consumeMkZeroJumpProtoSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
    hsret_al, hsret_bnd, _haddr63, _haddrBnd, hmaxJumps, hne_all, hmatchKeys, hci_opt, hch0,
    hpa2, hsa2⟩ => ?_
  have hr0 : rb0 = { rb0 with
      x8 := sretPtr, x0 := rsPtr, x1 := theirEkPtr, x2 := ckPtr,
      x5 := addrStrPtr, x6 := BitVec.ofNat 64 addrStr.length } := by
    cases rb0; dsimp only at *; rw [hx8, hx0, hx1, hx2, hx5, hx6]
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  sym_open_inv as ⟨hckBnd⟩
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  sym_stack_alloc 480
  have hsp_bound : 480 ≤ rb0.sp.toNat := ‹480 ≤ rb0.sp.toNat›
  have hsp_lt := rb0.sp.isLt
  simp only [Nat.add_sub_cancel_left]
  conv in regsOwn rb0 => rw [hr0]
  sym_steps to 0x004
  set spF := rb0.sp - 480#64
  have hsp_tn : spF.toNat = rb0.sp.toNat - 480 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by omega
  have hsp_al : spF.toNat % 16 = 0 := by omega
  sep_rw [Entails.of_eq (split_entry_frame_480 spF)]
  sym_steps to 0x048
  rw [hw3]
  have hpack_saved :
      (ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (spF + 0x1b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spF + 0x1c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0x1d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      ConsumeSavedRegs spF rb0 := Entails.rfl
  sep_rw [hpack_saved]
  sym_branch hhs_ctr; swap
  · exfalso; simp only [decide_eq_false_iff_not] at hhs_ctr; exact hhs_ctr (by bv_omega)
  conv => enter [3]; conv in RatchetStateOwnProto _ _ _ _ _ => unfold RatchetStateOwnProto
  sym_open_inv as ⟨padRs, hrs176, hpadRs⟩
  sym_steps to 0x18c
  have hrepack_rs0 :
      (VecProtoChainOwn m.Block rsPtr .full rcChs ∗
        OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
        ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
        ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
      RatchetStateOwnProto m.Block rsPtr .full rs rcChs := by
    unfold RatchetStateOwnProto
    refine Entails.trans ?_ (sepExists_intro _ padRs)
    rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]; exact Entails.rfl
  sep_rw [hrepack_rs0]
  sym_branch hhs_jmp; swap
  · exfalso
    simp only [decide_eq_false_iff_not, BitVec.le_def, ofNat64_toNat hmaxJumps] at hhs_jmp
    exact hhs_jmp (by simp)
  refine reaches_forget_ptsTo (spF + 128#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 148#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 152#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  sep_rw [Entails.of_eq (split_288_stack spF)]
  sym_bind_regs r288
  have hw20_288 : r288.x20.truncate 32 = ck.index := by dsimp only [r288]; simp
  have hw28_288 : r288.x28.truncate 32 = ck.index := by dsimp only [r288]; simp
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reach_344_from_288 rb0 r288 spF ckPtr hcode hlog rfl rfl rfl (simdCsEq_refl rb0)) ?_
  sym_open_inv as ⟨r344, h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, h3_27, h3_20, h3_28, hs344⟩
  have hx27_3 : r344.x27 = spF + 256#64 := by rw [h3_27]; dsimp only [r288]; bv_omega
  have hw20_3 : r344.x20.truncate 32 = ck.index := by rw [h3_20]; exact hw20_288
  have hw28_3 : r344.x28.truncate 32 = ck.index := by rw [h3_28]; exact hw28_288
  have hr3 : r344 = { r344 with
      sp := spF, x29 := spF + 384#64, x21 := ckPtr,
      x22 := sretPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases r344; dsimp only at *; rw [h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, hx27_3]
  rw [hr3]
  sym_steps to 0x34c
  sym_branch hhs_eq; swap
  · exfalso; rw [hw28_3, hw20_3] at hhs_eq; simp at hhs_eq
  refine reaches_forget_ptsTo (spF + 124#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  sep_rw [Entails.of_eq (merge_96_to_160 spF)]
  have hsp160 : ptsToUninit (spF + 160#64) 32 =
      (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)
  sep_rw [Entails.of_eq hsp160]
  have hfp_sub : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  sym_steps to 0x528
  rw [hfp_sub,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 0x02#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ck.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  have hh1_p1 : (spF + 256#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hh1_p2 : ckPtr.toNat + (keyToBytes32 ck.key).length ≤ 2 ^ 64 := by rw [hkey32]; omega
  have hh1_p3 : (keyToBytes32 ck.key).length < 2 ^ 60 := by rw [hkey32]; decide
  have hh1_p4 : (spF + 160#64).toNat + ([0x02#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  have hh1_p5 : ([0x02#8] : List (BitVec 8)).length < 2 ^ 59 := by decide
  sym_call (hhmac physAvail slotsAvail (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full
    (keyToBytes32 ck.key) [0x02#8])
  have hs1 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› (simdCsEq_v8_15 hs344)
  refine reaches_forget_ptsTo (spF + 160#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
  sep_rw [Entails.of_eq hsp160.symm]
  sym_steps to 0x530; sym_branch hovf
  · exfalso; rw [hw28_3] at hovf; simp only [beq_iff_eq] at hovf
    exact hne_all (by change ck.index = 0xffffffff#32; bv_omega)
  conv => enter [3]; conv in RatchetStateOwnProto _ _ _ _ _ => unfold RatchetStateOwnProto VecProtoChainOwn
  sym_open_inv as ⟨padRs2, rcCap, rcBuf, hrs176_2, hpadRs2, hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩
  simp only [↓reduceIte]
  sep_rw [Entails.of_eq (vecProtoChain_payload_split_proto m.Block rcBuf rcCap rcChs hrcLe),
    Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rcChs.length))]
  have hbs2_32 : (hmacWith F (keyToBytes32 ck.key) [0x02#8]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [0x02#8]
  sym_steps to 0x54c
  rw [leBytes128_pair_of_len32 hbs2_32]
  have hf_p1 : 104 * rcChs.length < 2 ^ 63 := by omega
  have hf_p2 : rcChs.length = 0 ∨ rcBuf.toNat + 104 * rcChs.length ≤ 2 ^ 64 := by
    by_cases h0 : rcCap = 0
    · left; omega
    · right; omega
  sym_call (hfindIdx rcBuf Dfrac.full)
  have hs2 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs1
  sym_open_inv as ⟨hret_find⟩
  have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
      rs.findReceiverChainIndex theirEk := rfl
  rw [hfind_eq, hci_opt] at hret_find
  obtain ⟨hx0_1, hx1_ci⟩ := hret_find
  have hlen_eq : rcChs.length = rs.receiverChains.length := recvChainsMatchKeys_length hmatchKeys
  have hci_lt_rs : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
  have hci_lt : ci < rcChs.length := by omega
  have hrcCap_ne0 : ¬ rcCap = 0 := by omega
  simp only [hrcCap_ne0, ↓reduceIte]
  sym_steps to 0x554; sym_branch hne1
  · exfalso; rw [hx0_1] at hne1; simp at hne1
  sym_steps to 0x55c; sym_call hshim
  have hs3 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs2
  sym_steps to 0x568
  have hpa_1 : mallocPhysCost 32 ≤ physAvail := by rw [Nat.two_mul] at hpa2; omega
  have hsa_1 : mallocSlotsCost 32 ≤ slotsAvail := by rw [Nat.two_mul] at hsa2; omega
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := physAvail) (sa := slotsAvail)
    (n := 32) (by decide) req_32_le_max hpa_1 hsa_1
  sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  have hs4 := simdCsEq_after_call ‹CalleeSavedPreserved _ _› hs3
  sym_branch hbr_oom1
  · simp only [beq_iff_eq] at hbr_oom1
    simp only [hbr_oom1, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  let newCkBuf := (‹MachineRegs›).x0
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
  refine reaches_strip_alloc_pure (o := newCkBuf) (n := 32)
    (by sep_frame; exact Entails.rfl) fun hnewCkNe _ hnewCkBnd => ?_
  sym_steps to 0x580; sym_branch hhs_ci
  · exfalso; rw [hx1_ci] at hhs_ci
    have hlen_lt : rcChs.length < 2 ^ 63 := by omega
    simp only [decide_eq_true_eq] at hhs_ci; bv_omega
  rw [leBytes128_pair_of_len32 hbs2_32]
  sep_rw [Entails.of_eq (protoChainSliceOwn_split m.Block Dfrac.full rcChs rcBuf ci ch0 hch0)]
  dsimp only [ProtoChainOwn]
  sym_open_inv as ⟨helem104⟩
  set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  change elemPtr.toNat + 104 ≤ 2 ^ 64 at helem104
  have helemAl : elemPtr.toNat % 8 = 0 := by
    have hci104 : 104 * ci < 2 ^ 63 := by omega
    clear * - hrcAl hci104; dsimp only [elemPtr]; bv_omega
  have helem72_24 : (elemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 := by clear * - helem104; bv_omega
  have helem72_32 : (elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64 := by clear * - helem104; bv_omega
  sym_steps to 0x590; sym_bind_regs r590
  have hx19_590 : r590.x19 = elemPtr := by
    dsimp only [r590, elemPtr]; rw [hx1_ci]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    change (ci % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ci) % 2 ^ 64; omega
  have hw20_590 : r590.x20.truncate 32 = (step1 F ck).index := by
    dsimp only [r590, step1]; rw [hw28_3]; simp
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (drop_old_opt_ck_590 m rb0 r590 spF elemPtr ch0.chainKey
      (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) stackRem
      hpl hcode hrt hm hsp_al hst_free helemAl helem104
      rfl rfl hx19_590 (simdCsEq_v8_15 hs4)) ?_
  sym_open_inv as ⟨r5a8, h5_sp, h5_fp, h5_19, h5_20, h5_21, h5_22, h5_27, hs5⟩
  have hx21_5 : r5a8.x21 = ckPtr := h5_21
  have hx22_5 : r5a8.x22 = newCkBuf := h5_22
  have hx27_5 : r5a8.x27 = spF + 256#64 := h5_27
  have hw20_5 : r5a8.x20.truncate 32 = (step1 F ck).index := by rw [h5_20]; exact hw20_590
  clear h5_20 h5_21 h5_22 h5_27 hx19_590 hw20_590 r590
  refine reaches_forget_ptsTo (spF + 160#64) 32 (by sep_frame; exact Entails.rfl) hbs2_32 ?_
  refine reaches_forget_ptsTo (spF + 256#64) 32 (by sep_frame; exact Entails.rfl) hbs2_32 ?_
  sep_rw [Entails.of_eq hsp160]
  rw [ptsToUninit_add (addr := elemPtr + 72#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := (elemPtr + 72#64) + 16#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := ((elemPtr + 72#64) + 16#64) + 8#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (elemPtr + 100#64) 4 (by sep_frame; exact Entails.rfl) fun padCk hpadCk => ?_
  have hr5 : r5a8 = { r5a8 with
      sp := spF, x29 := spF + 384#64, x19 := elemPtr,
      x21 := ckPtr, x22 := newCkBuf, x27 := spF + 256#64 } := by
    cases r5a8; dsimp only at *; rw [h5_sp, h5_fp, h5_19, hx21_5, hx22_5, hx27_5]
  rw [hr5]
  sym_steps to 0x5d4
  have hpack_optCk :
      (ptsTo (elemPtr + 72#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ++ leBytes64 newCkBuf) ∗
        ptsToU64 (elemPtr + 88#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)) ∗
        ptsToU32 (elemPtr + 96#64) .full (r5a8.x20.truncate 32) ∗
        ptsTo (elemPtr + 100#64) .full padCk ∗
        ptsTo newCkBuf .full (hmacWith F (keyToBytes32 ck.key) [0x02#8]) ∗
        m.Block newCkBuf 32) ⊢
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey (step1 F ck))) := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl, hw20_5]
    have hkey_step : keyToBytes32 (step1 F ck).key = hmacWith F (keyToBytes32 ck.key) [0x02#8] := by
      dsimp only [step1, chainHmac]; exact keyToBytes32_bytesToKey32_of_len32 hbs2_32
    have hv := pack_vec32_full m (elemPtr + 72#64) newCkBuf
      (keyToBytes32 (step1 F ck).key) helem72_24 (by simp [keyToBytes32]) hnewCkNe hnewCkBnd
    rw [hkey_step, show (elemPtr + 72#64) + 16#64 = elemPtr + 88#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]] at hv
    dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey]
    refine Entails.trans ?_ (sepExists_intro _ padCk)
    rw [pure_eq_emp ⟨helem72_32, hpadCk⟩, emp_sepConj, hkey_step,
        show (elemPtr + 72#64) + 24#64 = elemPtr + 96#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
        show (elemPtr + 72#64) + 28#64 = elemPtr + 100#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    sep_rw [hv]; sep_frame
  sep_rw [hpack_optCk]
  set chUpd : ProtoChainData := { ch0 with chainKey := some (.ofChainKey (step1 F ck)) }
  have hpack_elem :
      (RustVecU8Own m.Block elemPtr .full ch0.senderRatchetKey ∗
        RustVecU8Own m.Block (elemPtr + 24#64) .full ch0.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full ch0.messageKeys ∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey (step1 F ck)))) ⊢
      ProtoChainOwn m.Block elemPtr .full chUpd :=
    pure_sepConj_intro_left helem104 Entails.rfl
  sep_rw [hpack_elem]
  have hset_slice := protoChainSliceOwn_set m.Block Dfrac.full rcChs rcBuf ci chUpd hci_lt
  sep_rw [Entails.of_eq hset_slice,
    Entails.of_eq (ptsToU64_pair_eq (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rcChs.length)).symm]
  have hpack_rs := pack_ratchetStateProto_full m.Block rsPtr rs (rcChs.set ci chUpd) padRs2 rcCap rcBuf
    hrs176_2 hpadRs2 hrs24 (by rw [List.length_set]; exact hrcLe) hrc63 hrc104_63 hrcNz hrcAl hrcBnd
  rw [List.length_set] at hpack_rs
  simp only [hrcCap_ne0, ↓reduceIte] at hpack_rs
  sep_rw [hpack_rs]
  rw [hfp_sub,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 0x01#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ck.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  sym_bind_regs r5d4
  have hpost := consume_post_5d4_proto m F rb0 r5d4 sretPtr ckPtr ck physAvail slotsAvail stackRem
    (RatchetStateOwnProto m.Block rsPtr .full rs (rcChs.set ci chUpd))
    (PublicKeyAt theirEkPtr dqEk theirEk)
    (ptsTo addrStrPtr dqAddr addrStr)
    hpl hcode hrt hm hhmac hsp_bound hsp_al hst_hmac hst_alloc
    hpa2 hsa2 hsret_al hsret_bnd hckBnd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs5
  exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm)) hpost)

/-- Zero-jump (`counter = ck.index`) contract for `RatchetState::consume_message_key` preserving
arbitrary `senderRatchetKeyPrivate` on all receiver chains. -/
theorem consume_message_key_zero_jump_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hstack : 480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail stackNeed) :=
  consume_message_key_zero_jump_proto_of_find_ok m F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
    dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail stackNeed
    hpl hcrypto (Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel))
    (fun bufPtr dqRs => find_receiver_chain_index_proto_ok m.Block bufPtr theirEkPtr dqRs dqEk
      rs.receiverChains rcChs theirEk hpl hcore hfind hro hlog hbb hlog_align hlog_bnd)
    hlog hrt hm hsha hmemset hstack

/-! ## 4. `TripleRatchet::apply_to_session_state` Over Arbitrary `rcChs` -/

/-- `TripleRatchet::apply_to_session_state` spec for `tr.ratchet.senderChain = some sc` and
arbitrary `rcChs : List ProtoChainData`, moving `rcChs` untouched into `sd.receiverChains`. -/
@[expose] def trApplyToSessionStateProtoSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = trPtr ∧ rb.x1 = statePtr ∧
      tr.ratchet.senderChain = some sc ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    TripleRatchetOwnProto block trPtr .full tr rcChs ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗
      SessionStructureOwn block statePtr .full { applyTrProto tr sd with receiverChains := rcChs } ∗
      heap pa sa

#derive_abi_frames trApplyToSessionStateProtoSpec

section ApplyProto

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn IdentityKeyAt

private def TrSessionFrame (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private def TrMidFrameProto (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  ptsToUninit ab0 128 ∗
  VecProtoChainOwn block trPtr .full rcChs ∗
  ptsToUninit (trPtr + 0x18#64) 152 ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗
  ptsToUninit (trPtr + 0xc8#64) 64 ∗
  TrSessionFrame block statePtr sd ∗
  RustVecU8Own block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
  ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter

private def ScWords (statePtr w21 w22 w23 w24 w25 : BitVec 64) (w28 : BitVec 32)
    (ckPad : List (BitVec 8)) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w21 ∗ ptsToU64 (statePtr + 0x98#64) .full w22 ∗
  ptsToU64 (statePtr + 0xa0#64) .full w21 ∗ ptsToU64 (statePtr + 0xa8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xb0#64) .full w24 ∗ ptsToU64 (statePtr + 0xb8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
  ptsToU64 (statePtr + 0xd0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗
  ptsToU64 (statePtr + 0xe0#64) .full w25 ∗ ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗
  ptsToU32 (statePtr + 0xf0#64) .full w28 ∗ ptsTo (statePtr + 0xf4#64) .full ckPad

private theorem ofNat64_ne_zero {n : Nat} (h64 : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro hz; exact hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem vecBuf_clear (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptr .full v ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      |==> ptsToUninit ptr cap := by
  have hm : (ptsToUninit ptr v.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      ptsToUninit ptr cap := by
    have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
    rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono hm))

private theorem ptsToU64_to_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsTo_to_uninit (AtomSep.Pure.leBytes64_length v)

private theorem forget_hdr24 (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hcat]; exact ptsTo_to_uninit (by simp)

private theorem forget_ck32 (p : BitVec 64) (w0 w1 w2 : BitVec 64) (w3 : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit p 32 := by
  unfold ptsToU64 ptsToU32
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes32 w3) ∗
      ptsTo (p + 28#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes32 w3 ++ pad)))) := by
    repeat rw [ptsTo_append (by simp [hpad])]
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hcat]; exact ptsTo_to_uninit (by simp [hpad])

private theorem ptsToUninit_merge2 {p q : BitVec 64} {m n : Nat} (hq : q = p + BitVec.ofNat 64 m)
    (hb : m + n ≤ 2 ^ 64) : (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p (m + n) := by
  subst hq; exact Entails.of_eq (ptsToUninit_add hb).symm

private theorem pack_rustVecU8 {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : v.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      (if cap = 0 then emp else ptsTo buf .full v ∗
        ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap)) ⊢
      RustVecU8Own block hdrPtr .full v := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hbnd⟩ ?_
  simp only [↓reduceIte]; sep_cancel

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : v.length < 2 ^ 63) (hnz : v.length ≠ 0)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + v.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 v.length) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo buf .full v ∗ block buf v.length) ⊢
      RustVecU8Own block hdrPtr .full v := by
  refine Entails.trans ?_ (pack_rustVecU8 hhdr (Nat.le_refl _) h63 hne hbnd)
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

private theorem pack_some_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr pubBuf privBuf ckBuf : BitVec 64} {sc : SenderChain} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4)
    (hpubNe : pubBuf ≠ 0#64) (hpubBd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hprivNe : privBuf ≠ 0#64) (hprivBd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hckNe : ckBuf ≠ 0#64) (hckBd : ckBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo pubBuf .full sc.ratchetKey.publicKey.serialize ∗ block pubBuf 33 ∗
      ptsTo privBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ block privBuf 32 ∗
      ptsTo ckBuf .full (keyToBytes32 sc.chainKey.key) ∗ block ckBuf 32 ∗
      ScWords statePtr 33#64 pubBuf 32#64 privBuf ckBuf sc.chainKey.index ckPad) ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full (some (.ofSenderChain sc)) := by
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen : sc.ratchetKey.privateKey.bytes.toList.length = 32 :=
    sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hp1 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x90#64) (buf := pubBuf)
    (v := sc.ratchetKey.publicKey.serialize) (by bv_omega) (by omega) (by omega) hpubNe (by omega)
  have hp2 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xa8#64) (buf := privBuf)
    (v := sc.ratchetKey.privateKey.bytes.toList) (by bv_omega) (by omega) (by omega) hprivNe (by omega)
  have hp3 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xd8#64) (buf := ckBuf)
    (v := keyToBytes32 sc.chainKey.key) (by bv_omega) (by omega) (by omega) hckNe (by omega)
  have hmk : (ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (statePtr + 0xd0#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [↓reduceIte, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  unfold OptProtoChainOwn ProtoChainOwn OptProtoChainKeyOwn ScWords
  dsimp only [ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey]
  refine pure_sepConj_intro_left (by bv_omega) ?_
  rw [hpubLen] at hp1; rw [hprivLen] at hp2; rw [hckLen] at hp3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hmk ⊢
  refine Entails.trans ?_ (sepConj_mono_left _ hp1)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hp2))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hmk)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ ckPad))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by bv_omega, hckPad⟩ (sepConj_mono_left _ hp3)))))
  sep_cancel

private theorem pack_vecChain {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {chs : List ProtoChainData}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : chs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (h104 : 104 * cap < 2 ^ 63) (hne : buf ≠ 0#64) (hal : buf.toNat % 8 = 0)
    (hbnd : buf.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (if cap = 0 then emp else ProtoChainSliceOwn block buf .full chs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
        block buf (104 * cap))) ⊢
      VecProtoChainOwn block hdrPtr .full chs := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, h104, hne, hal, hbnd⟩ ?_
  simp only [↓reduceIte]; sep_cancel

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
        PrivateKeyAt (p + 36#64) .full sc.ratchetKey.privateKey ∗
        ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (p + 100#64) .full sc.chainKey.index) := by
  have hp1 : (p + 4#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp2 : (p + 68#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  have hp3 : (p + 4#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp4 : (p + 36#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [← optSenderChain_some_eq sc hp]
  dsimp only [OptSenderChainAt, LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt,
    ChainKeyAt, PublicKeyAt, PrivateKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
    pure_eq_emp hp, pure_eq_emp hp1, pure_eq_emp hp2, pure_eq_emp hp3, pure_eq_emp hp4, emp_sepConj]

private theorem loadPairQ_32 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hcat : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    rw [List.drop_zero]; have h1 := (List.take_append_drop 16 bs).symm
    rwa [show bs.drop 16 = (bs.drop 16).take 16 by rw [List.take_of_length_le (by simp [h32])]] at h1
  conv_lhs => rw [hcat]
  rw [ptsTo_append (by simp [h32]), show ((bs.drop 0).take 16).length = 16 by simp [h32]]

private theorem split_ptsTo_104 {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  have step16 : ∀ (q : BitVec 64) (l : List (BitVec 8)), 16 ≤ l.length → l.length ≤ 2 ^ 64 →
      ptsTo q .full l = (ptsTo q .full (l.take 16) ∗ ptsTo (q + 16#64) .full (l.drop 16)) := by
    intro q l hl hl2; conv_lhs => rw [← List.take_append_drop 16 l]
    rw [ptsTo_append (by simp [hl]; omega), List.length_take_of_le hl]
  have h1 := step16 p bs (by omega) (by omega)
  have h2 := step16 (p + 16#64) (bs.drop 16) (by simp [h104]) (by simp [h104])
  have h3 := step16 (p + 32#64) (bs.drop 32) (by simp [h104]) (by simp [h104])
  have h4 := step16 (p + 48#64) (bs.drop 48) (by simp [h104]) (by simp [h104])
  have h5 := step16 (p + 64#64) (bs.drop 64) (by simp [h104]) (by simp [h104])
  have h6 := step16 (p + 80#64) (bs.drop 80) (by simp [h104]) (by simp [h104])
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd] at h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, List.drop_zero,
      show (bs.drop 96).take 8 = bs.drop 96 by rw [List.take_of_length_le (by simp [h104])]]

private theorem rustVec_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : List (BitVec 8)) :
    RustVecU8Own block p .full v ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        (if cap = 0 then emp else ptsTo buf .full v ∗
          ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap) := by
  unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl

private theorem vecChain_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else ProtoChainSliceOwn block buf .full chs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block buf (104 * cap)) := by
  unfold VecProtoChainOwn; simp only [↓reduceIte]; exact Entails.rfl

private def trApplyCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoTripleApplyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr cap pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dqPk pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun s => ∃ sretPtr skPtr dqSk sk pa sa, s = abiCallSpecSret 1 0 (privateKeySerializeSpec m sretPtr skPtr dqSk sk pa sa),
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ hdrPtr chs pa sa, s = abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed),
    fun s => ∃ hdrPtr mks pa sa, s = abiCallSpec 1 0 (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks pa sa m.freeStackNeed),
    fun _ => False
  ]

private theorem trApplyCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (subStack : Nat)
    (hstack : max (32 + m.mallocStackNeed) (96 + m.freeStackNeed) ≤ subStack)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CalleeAbiEnv onExit trApplyToSessionStateAtom pl ctx subStack
      protoTripleApplyMachCFG.symSigs (trApplyCallees m) protoTripleApplyMachCFG.sretSyms := by
  have hnoVen : ∀ r, r ∈ trApplyToSessionStateAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt trApplyToSessionStateAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers trApplyToSessionStateAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec]; omega,
        rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨ptr, cap, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec]; omega,
        dealloc_no_refund_in_runtime_ctx m ptr cap pa sa hpl hrt hm⟩
  | 2 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ hs =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec]; omega,
        rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨pkPtr, dqPk, pk, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec]; omega,
        public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl rt hcore hrt hm⟩
  | 4 => cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sretPtr, skPtr, dqSk, sk, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [privateKeySerializeSpec]; omega,
        private_key_serialize_sym_ok m sretPtr skPtr dqSk sk pa sa hpl rt hcore hrt hm⟩
  | 5 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega,
        memcpy_in_rt dq bs hpl hrt⟩
  | 6 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨hdrPtr, chs, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueVecChainSpec]; omega,
        drop_glue_vec_chain_atom_ok m hdrPtr chs pa sa hpl hdrop hrt hm⟩
  | 7 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨hdrPtr, mks, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueVecMkSpec]; omega,
        drop_glue_vec_message_key_atom_ok m hdrPtr mks pa sa hpl hdrop hrt hm⟩
  | 8 => cases h; exact calleeEntryOk_data
  | _ + 9 => simp at h

private def trApplyPostGoalProto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp
  | [] =>
    (|==> ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗
      SessionStructureOwn m.Block statePtr .full { applyTrProto tr sd with receiverChains := rcChs } ∗
      m.Heap pa sa) ∗
    ptsToUninit (ab 0) 128 ∗ emp
  | _ => ⌜False⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp

private theorem hb16_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 16
      [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
      (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
        ptsToUninit (statePtr + 0x90#64) 104 ∗ WandRes ∗ m.Heap pa sa) (tailPost := tailGoal) := by
  have hsym8 : (trApplyCallees m).symAddr 8 = pl.atomAddr cst16_off3b0AtomId := by
    simp [trApplyCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoTripleApplyMachCFG]
  have hsplit104 : ptsToUninit (statePtr + 0x90#64) 104 =
      (ptsToUninit (statePtr + 0x90#64) 100 ∗ ptsToUninit (statePtr + 0xf4#64) 4) := by
    rw [ptsToUninit_add (m := 100) (n := 4) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [TrMidFrameProto]
  ir_sep_rw [hsplit104]
  ir_blk protoTripleApply_ir_16
  rw [hsym8, cst16_off3b0_le128, show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
      ← ptsToU64_pair_eq (statePtr + 208#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_materialize_uninit (statePtr + 0xf4#64), ckPad, hckPad
  have hsc := hwand ckPad hckPad
  dsimp only [ScWords] at hsc; ir_sep_apply hsc
  ir_call (dropGlueVecChainSpec m.Heap m.Block (statePtr + 0x48#64) sd.receiverChains pa sa m.freeStackNeed)
  ir_open_inv (vecChain_open m.Block trPtr rcChs) as [rcCap, rcBuf, _, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd]
  ir_open_inv (rustVec_open m.Block (statePtr + 0x78#64) sd.pqRatchetState)
    as [oldPqCap, oldPqBuf, hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd]
  ir_steps
  have hpack_rc := pack_vecChain (block := m.Block) (hdrPtr := statePtr + 0x48#64) (buf := rcBuf)
    (cap := rcCap) (chs := rcChs) (by bv_omega) hrcLe hrc63 hrc104 hrcNe hrcAl hrcBnd
  have hrc_pair : ptsTo (statePtr + 0x48#64) .full (leBytes128 (rcBuf ++ BitVec.ofNat 64 rcCap)) =
      (ptsToU64 (statePtr + 0x48#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (statePtr + 0x50#64) .full rcBuf) := by
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (statePtr + 0x48#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hb18 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 18
      [.i64 trPtr, .i64 (statePtr + 0x78#64)]
      (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
        ptsToUninit (ab 0) 128 ∗ ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
        TrSessionFrame m.Block statePtr sd ∗
        RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full rcChs ∗
        ptsToUninit (statePtr + 0x78#64) 24 ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
        ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗ m.Heap pa sa)
      (tailPost := tailGoal) := by
    ir_open_inv (rustVec_open m.Block (trPtr + 0xb0#64) tr.pqrState)
      as [pqCap, pqBuf, _, hpqLe, hpq63, hpqNe, hpqBnd]
    ir_blk protoTripleApply_ir_18
    have hpq_pair : ptsTo (statePtr + 0x78#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) =
        (ptsToU64 (statePtr + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (statePtr + 0x80#64) .full pqBuf) := by
      rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (statePtr + 0x78#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack_pq := pack_rustVecU8 (block := m.Block) (hdrPtr := statePtr + 0x78#64) (buf := pqBuf)
      (cap := pqCap) (v := tr.pqrState) hpqState24 hpqLe hpq63 hpqNe hpqBnd
    have hf_tr_pq := forget_hdr24 (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf (BitVec.ofNat 64 tr.pqrState.length)
    have hmerge_tr : (ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        ptsToUninit (trPtr + 0xb0#64) 24 ∗ ptsToUninit (trPtr + 0xc8#64) 64) ⊢ ptsToUninit trPtr 264 := by
      have h1 := ptsToUninit_add (addr := trPtr) (m := 24) (n := 152) (by decide)
      have h2 := ptsToUninit_add (addr := trPtr) (m := 176) (n := 24) (by decide)
      have h3 := ptsToUninit_add (addr := trPtr) (m := 200) (n := 64) (by decide)
      rw [show (264 : Nat) = 200 + 64 from rfl, h3, show (200 : Nat) = 176 + 24 from rfl, h2,
          show (176 : Nat) = 24 + 152 from rfl, h1]; sep_cancel
    dsimp only [trApplyPostGoalProto]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_pq hf_tr_pq ⊢
    sep_rw [hpq_pair, hpack_pq]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((TrSessionFrame m.Block statePtr sd ∗
        RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗
        ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        ptsToUninit (trPtr + 0xc8#64) 64 ∗
        ptsToU64 (trPtr + 0xb0#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (trPtr + 0xb8#64) .full pqBuf ∗
        ptsToU64 (trPtr + 0xc0#64) .full (BitVec.ofNat 64 tr.pqrState.length) ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full rcChs ∗
        RustVecU8Own m.Block (statePtr + 0x78#64) .full tr.pqrState ∗
        m.Heap pa sa ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain)) ∗
        (ptsToUninit (ab 0) 128 ∗ emp))) (sepConj_mono_left _ ?_)
    sep_rw [hf_tr_pq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    unfold SessionStructureOwn TrSessionFrame applyTrProto
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hst344 Entails.rfl)))
    sep_rw [hmerge_tr]; sep_cancel
  have hf_pq := forget_hdr24 (statePtr + 0x78#64) (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 sd.pqRatchetState.length)
  have hf_tr_rc := forget_hdr24 trPtr (BitVec.ofNat 64 rcCap) rcBuf (BitVec.ofNat 64 rcChs.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc hf_pq
  by_cases hpq0 : oldPqCap = 0
  · subst hpq0; simp only [↓reduceIte]
    ir_branch hb; swap; · exfalso; simp at hb
    simp only [BitVec.add_assoc]
    ir_sep_rw [hrc_pair]; ir_sep_apply hpack_rc; ir_sep_apply hf_tr_rc; ir_sep_apply hf_pq
    exact IRReaches.conseq (by sep_cancel) hb18
  · simp only [hpq0, ↓reduceIte]
    have hnz := ofNat64_ne_zero (by omega) hpq0
    ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
    simp only [BitVec.add_assoc]
    ir_sep_rw [hrc_pair]; ir_sep_apply hpack_rc; ir_sep_apply hf_tr_rc
    ir_blk protoTripleApply_ir_17
    ir_sep_apply (vecBuf_clear oldPqBuf oldPqCap sd.pqRatchetState holdPqLe holdPqBnd)
    ir_call (freeBlockNoRefundSpec m.Heap m.Block oldPqBuf oldPqCap pa sa m.freeStackNeed)
    ir_steps; ir_sep_apply hf_pq
    exact IRReaches.conseq (by sep_cancel) hb18

private theorem hb8_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 8
      [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
      (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ WandRes ∗ m.Heap pa sa)
      (tailPost := tailGoal) := by
  cases hosc : sd.senderChain with
  | none =>
    dsimp only [OptProtoChainOwn]; ir_exists tail96; ir_pure_left ⟨_hb90, htail96⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_blk protoTripleApply_ir_8
    ir_branch hb; swap; · exfalso; simp [vecNoneNicheWord] at hb
    ir_sep_apply (ptsToU64_to_uninit (statePtr + 0x90#64) vecNoneNicheWord)
    ir_sep_apply (ptsTo_to_uninit (p := statePtr + 0x98#64) (n := 96) htail96)
    exact IRReaches.conseq (by
      sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0x98#64) (m := 8) (n := 96) (by bv_omega) (by decide)]
      sep_cancel)
      (hb16_proto_ok m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed hst344
        w21 w22 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
  | some oldCh =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left _hb90
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_open_inv (rustVec_open m.Block (statePtr + 0x90#64) oldCh.senderRatchetKey)
      as [pCap, pBuf, _, hpLe, hp63, hpNe, hpBd]
    ir_open_inv (rustVec_open m.Block (statePtr + 0xa8#64) oldCh.senderRatchetKeyPrivate)
      as [sCap, sBuf, _, hsLe, hs63, hsNe, hsBd]
    ir_blk protoTripleApply_ir_8
    ir_branch hb
    · exfalso; rw [AtomSep.addPState_z, ofNat64_add_one_ne_zero hp63] at hb; cases hb
    have hb15 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 15
        [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
        (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
          ptsToUninit (statePtr + 0x90#64) 48 ∗
          VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          ptsToUninit (statePtr + 0xd8#64) 32 ∗ WandRes ∗ m.Heap pa sa) (tailPost := tailGoal) := by
      ir_blk protoTripleApply_ir_15
      ir_call (dropGlueVecMkSpec m.Heap m.Block (statePtr + 0xc0#64) oldCh.messageKeys pa sa m.freeStackNeed)
      ir_steps
      have hm104 : (ptsToUninit (statePtr + 0x90#64) 48 ∗ ptsToUninit (statePtr + 0xc0#64) 24 ∗
          ptsToUninit (statePtr + 0xd8#64) 32) ⊢ ptsToUninit (statePtr + 0x90#64) 104 := by
        have h1 := ptsToUninit_add (addr := statePtr + 0x90#64) (m := 48) (n := 24) (by decide)
        have h2 := ptsToUninit_add (addr := statePtr + 0x90#64) (m := 72) (n := 32) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
        rw [show (104 : Nat) = 72 + 32 from rfl, h2, show (72 : Nat) = 48 + 24 from rfl, h1]; sep_cancel
      exact IRReaches.conseq (by sep_rw [hm104]; sep_cancel)
        (hb16_proto_ok m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed hst344
          w21 w22 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
    have hb13 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 13
        [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
        (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
          ptsToUninit (statePtr + 0x90#64) 48 ∗
          VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ WandRes ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
      cases hck : oldCh.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists t24; ir_pure_left ⟨_hbd8, ht24⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_blk protoTripleApply_ir_13
        ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
        ir_sep_apply (ptsToU64_to_uninit (statePtr + 0xd8#64) vecNoneNicheWord)
        ir_sep_apply (ptsTo_to_uninit (p := statePtr + 0xe0#64) (n := 24) ht24)
        exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0xd8#64) (q := statePtr + 0xe0#64) (m := 8) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb15
      | some oldCk =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists ckP; ir_pure_left ⟨_hbd8, hckP⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_open_inv (rustVec_open m.Block (statePtr + 0xd8#64) oldCk.key)
          as [cCap, cBuf, _, hcLe, hc63, hcNe, hcBd]
        ir_blk protoTripleApply_ir_13
        have hf_ck := forget_ck32 (statePtr + 0xd8#64) (BitVec.ofNat 64 cCap) cBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index ckP hckP
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_ck
        by_cases hc0 : cCap = 0
        · subst hc0; simp only [↓reduceIte]
          ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
          simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by sep_cancel) hb15
        · simp only [hc0, ↓reduceIte]
          ir_branch hb
          · exfalso
            have hcond := AtomSep.conditionHolds_LT_subPState (BitVec.ofNat 64 cCap) 1#64
            have hlt : BitVec.slt (BitVec.ofNat 64 cCap) 1#64 = true := by
              rw [← hcond]; simpa [Arm64.ConditionHolds, AtomSep.subPState_n] using hb
            exact hc0 ((slt_one_eq_true_iff hc63).mp hlt)
          ir_blk protoTripleApply_ir_14
          ir_sep_apply (vecBuf_clear cBuf cCap oldCk.key hcLe hcBd)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block cBuf cCap pa sa m.freeStackNeed)
          ir_steps; simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by sep_cancel) hb15
    have hb11 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 11
        [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
        (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
          ptsToUninit (statePtr + 0x90#64) 24 ∗
          ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (statePtr + 0xb0#64) .full sBuf ∗
          ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length) ∗
          (if sCap = 0 then emp else ptsTo sBuf .full oldCh.senderRatchetKeyPrivate ∗
            ptsToUninit (sBuf + BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
              (sCap - oldCh.senderRatchetKeyPrivate.length) ∗ m.Block sBuf sCap) ∗
          VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ WandRes ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
      ir_blk protoTripleApply_ir_11
      have hf_s := forget_hdr24 (statePtr + 0xa8#64) (BitVec.ofNat 64 sCap) sBuf (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_s
      by_cases hs0 : sCap = 0
      · subst hs0; simp only [↓reduceIte]
        ir_branch hb; swap; · exfalso; simp at hb
        ir_sep_apply hf_s
        exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0xa8#64) (m := 24) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb13
      · simp only [hs0, ↓reduceIte]
        have hnz := ofNat64_ne_zero (by omega) hs0
        ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
        ir_blk protoTripleApply_ir_12
        ir_sep_apply (vecBuf_clear sBuf sCap oldCh.senderRatchetKeyPrivate hsLe hsBd)
        ir_call (freeBlockNoRefundSpec m.Heap m.Block sBuf sCap pa sa m.freeStackNeed)
        ir_steps; ir_sep_apply hf_s
        exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0xa8#64) (m := 24) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb13
    ir_blk protoTripleApply_ir_9
    have hf_p := forget_hdr24 (statePtr + 0x90#64) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 oldCh.senderRatchetKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_p
    by_cases hp0 : pCap = 0
    · subst hp0; simp only [↓reduceIte]
      ir_branch hb; swap; · exfalso; simp at hb
      simp only [BitVec.add_assoc]; ir_sep_apply hf_p
      exact IRReaches.conseq (by sep_cancel) hb11
    · simp only [hp0, ↓reduceIte]
      have hnz := ofNat64_ne_zero (by omega) hp0
      ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
      ir_blk protoTripleApply_ir_10
      ir_sep_apply (vecBuf_clear pBuf pCap oldCh.senderRatchetKey hpLe hpBd)
      ir_call (freeBlockNoRefundSpec m.Heap m.Block pBuf pCap pa sa m.freeStackNeed)
      ir_steps; simp only [BitVec.add_assoc]; ir_sep_apply hf_p
      exact IRReaches.conseq (by sep_cancel) hb11

set_option maxHeartbeats 400000 in
/-- `TripleRatchet::apply_to_session_state` (`P119`) generalized to arbitrary `rcChs`
(`senderChain = some sc`). -/
theorem tr_apply_to_session_state_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  dsimp only [trApplyToSessionStateSym]; rw [hpl.sym_39]
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
    Entails.trans (Entails.trans hro170 (ro_alias_cst16_off3b0 hpl)) (cst16_off3b0_extract pl)
  set spec := trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
    physAvail slotsAvail physNeed slotsNeed stackNeed
  set specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  set subStack := stackNeed - 224
  have hsub_pos : 0 < subStack := by dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hcst3b0) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    trApplyToSessionStateAtom protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
    (trApplyCallees m) specC 2 0 subStack
    hcode protoTripleApply_decompiled protoTripleApply_all64 rfl rfl rfl
    (by dsimp only [specC, spec, trApplyToSessionStateProtoSpec, subStack, protoTripleApplyHints, trApplyStackNeed] at hstack ⊢; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (trApplyCallees_ok m subStack (by dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega)
      hpl rt hcore hdrop hrt hm) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi2 fun ab a0 a1 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoTripleApplyIR.allocas 0 = ptsToUninit (ab 0) 128 ∗ emp from rfl]
  have hpost_eq : ∀ x0 x1, (fun rv => abiCallPost specC [.i64 x0, .i64 x1] 0 rv ∗
      (ptsToUninit (ab 0) 128 ∗ emp)) =
      trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed := fun _ _ => by
    funext rv; cases rv <;> rfl
  rw [hpost_eq]
  dsimp only [specC, spec, trApplyToSessionStateProtoSpec]
  ir_pure_left ⟨hv0, hv1, hsc_eq, hpa_need, hsa_need⟩
  subst a0 a1
  have hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64 := by
    have h := (hab.1 0 128 (by simp [protoTripleApplyIR])).2; dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_mod16 : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  dsimp only [TripleRatchetOwnProto, RatchetStateOwnProto, SessionStructureOwn]
  ir_exists padRs
  ir_pure_left ⟨_htr176, hpadRs4⟩
  ir_pure_left htr264
  ir_pure_left hst344
  ir_sep_apply (tr_forget_iks tr htr264)
  rw [hsc_eq]
  have htr_some := optSenderChain_some_eq (p := trPtr + 0x18#64) sc (by bv_omega)
  ir_sep_rw [htr_some]
  have hsplit_tr := split_ptsTo_104 (p := trPtr + 0x18#64) (someScBytes_len sc)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit_tr
  ir_sep_rw [hsplit_tr]
  ir_alloca_split (ab 0), [32, 32, 32, 8, 24]
  ir_blk protoTripleApply_ir_0
  ir_call rustNoAllocShimSpec; ir_steps
  have hrk_phys : mallocPhysCost 32 ≤ physAvail := by dsimp only [trApplyPhysNeed] at hphys; omega
  have hrk_slots : mallocSlotsCost 32 ≤ slotsAvail := by dsimp only [trApplySlotsNeed] at hslots; omega
  ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with newRkBuf
  swap; · exact ⟨by decide, by decide, by decide, by decide, hrk_phys, hrk_slots⟩
  ir_pure_left ⟨hnewRkNe, _, _, hnewRkBd⟩
  rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hnewRkBd ⊢
  ir_steps; ir_branch hoom; · exfalso; simp [hnewRkNe] at hoom
  ir_sep_apply (tr_forget_rs_tail tr.ratchet padRs htr264 hpadRs4)
  have hq_idem : ∀ w : BitVec 128, leBytes128 (word128OfBytesLE (leBytes128 w) 0) = leBytes128 w := fun w => by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
  simp only [hq_idem, BitVec.add_assoc]
  ir_sep_rw [← hsplit_tr]
  ir_sep_rw [(split_ptsTo_104 (p := ab 0) (someScBytes_len sc)).symm]
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  ir_sep_rw [loadPairQ_32 (p := trPtr + 0x80#64) hrk32]
  ir_open_inv (rustVec_open m.Block (statePtr + 0x30#64) sd.rootKey)
    as [oldRkCap, oldRkBuf, hrkState24, holdRkLe, holdRk63, holdRkNe, holdRkBd]
  ir_blk protoTripleApply_ir_1
  have htr80_48 : (ptsTo (trPtr + 0x80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0)) ∗
      ptsTo (trPtr + 0x90#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16)) ∗
      ptsToUninit (trPtr + 0xa0#64) 16) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 48 := by
    have hcat : (ptsTo (trPtr + 0x80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0)) ∗
        ptsTo (trPtr + 0x90#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16))) =
        ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (loadPairQ_32 (p := trPtr + 0x80#64) hrk32).symm
    rw [← sepConj_assoc, hcat]
    refine Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit (p := trPtr + 0x80#64) (n := 32) hrk32))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact ptsToUninit_merge2 (p := trPtr + 0x80#64) (q := trPtr + 0xa0#64) (m := 32) (n := 16) (by bv_omega) (by decide)
  set pa1 := physAvail - mallocPhysCost 32; set sa1 := slotsAvail - mallocSlotsCost 32
  have hb3 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoalProto m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed) 3
      [.i64 statePtr, .i64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter), .i64 newRkBuf, .i64 trPtr]
      (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
        ptsTo (ab 0) .full (someScBytes sc) ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
        VecProtoChainOwn m.Block trPtr .full rcChs ∗
        ptsTo (trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
        RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
        TrSessionFrame m.Block statePtr sd ∗
        ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
        ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
        ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ m.Block newRkBuf 32 ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
        ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ m.Heap pa1 sa1)
      (tailPost := abiCallPost specC [.i64 trPtr, .i64 statePtr] 0) := by
    ir_sep_rw [split_someScBytes (p := ab 0) sc (by bv_omega)]
    ir_blk protoTripleApply_ir_3
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 tr.ratchet.previousCounter) = tr.ratchet.previousCounter by bv_omega,
        show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
    ir_branch hb; · exfalso; exact absurd hb (by decide)
    have hpack_rk := pack_rustVecU8_exact (block := m.Block) (hdrPtr := statePtr + 0x30#64)
      (buf := newRkBuf) (v := keyToBytes32 tr.ratchet.rootKey) hrkState24 (by omega) (by omega) hnewRkNe (by omega)
    rw [hrk32] at hpack_rk; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rk ⊢
    ir_sep_apply hpack_rk
    ir_blk protoTripleApply_ir_4
    rw [orr_4_of_align16 hab0_mod16]
    have hp2_p : mallocPhysCost 33 ≤ pa1 := by dsimp only [pa1, trApplyPhysNeed] at hphys ⊢; omega
    have hp2_s : mallocSlotsCost 33 ≤ sa1 := by dsimp only [sa1, trApplySlotsNeed] at hslots ⊢; omega
    ir_call (publicKeySerializeSpec m (ab 0 + 4#64) .full sc.ratchetKey.publicKey pa1 sa1) with boxPubPtr boxPubLen
    dsimp only [BoxSliceRegsOwn]
    have hpubLen33 : sc.ratchetKey.publicKey.serialize.length = 33 := by
      simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
    ir_pure_left ⟨_, hboxPubNe, hboxPubBd, hboxPubLen⟩
    rw [hpubLen33] at hboxPubLen hboxPubBd ⊢
    simp only [show (33 = 0) = False from by decide, ↓reduceIte]; subst boxPubLen
    ir_steps; ir_branch hb4; swap; · exfalso; simp at hb4
    ir_blk protoTripleApply_ir_19; ir_branch hb19; · exfalso; simp at hb19
    ir_blk protoTripleApply_ir_20; ir_call rustNoAllocShimSpec; ir_steps
    set pa2 := pa1 - mallocPhysCost 33; set sa2 := sa1 - mallocSlotsCost 33
    have hp3_p : mallocPhysCost 33 ≤ pa2 := by dsimp only [pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
    have hp3_s : mallocSlotsCost 33 ≤ sa2 := by dsimp only [sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
    ir_call (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed) with newPubBuf
    swap; · exact ⟨by decide, by decide, by decide, by decide, hp3_p, hp3_s⟩
    ir_pure_left ⟨hnewPubNe, _, _, hnewPubBd⟩; ir_steps
    ir_branch hoom2; · exfalso; simp [hnewPubNe] at hoom2
    ir_blk protoTripleApply_ir_21
    ir_call (memcpyUninitSpec .full sc.ratchetKey.publicKey.serialize) with _mc1
    ir_steps
    set pa3 := pa2 - mallocPhysCost 33; set sa3 := sa2 - mallocSlotsCost 33
    have hp4_p : mallocPhysCost 32 ≤ pa3 := by dsimp only [pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
    have hp4_s : mallocSlotsCost 32 ≤ sa3 := by dsimp only [sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
    ir_call (privateKeySerializeSpec m (ab 0 + 104#64) (ab 0 + 36#64) .full sc.ratchetKey.privateKey pa3 sa3)
    swap; · exact ⟨rfl, rfl, by bv_omega, hp4_p, hp4_s⟩
    ir_open_inv (rustVec_open m.Block (ab 0 + 104#64) sc.ratchetKey.privateKey.bytes.toList)
      as [privCap, privBuf, _, hprivLe, hpriv63, hprivNe, hprivBd]
    have hprivLen32 : sc.ratchetKey.privateKey.bytes.toList.length = 32 :=
      sc.ratchetKey.privateKey.bytes.toList_length
    rw [hprivLen32] at hprivLe ⊢
    have hprivCapNz : privCap ≠ 0 := by omega
    simp only [hprivCapNz, ↓reduceIte]; ir_steps
    ir_branch hb21; swap; · exfalso; simp at hb21
    ir_blk protoTripleApply_ir_25; ir_branch hb25; · exfalso; simp at hb25
    ir_blk protoTripleApply_ir_26; ir_call rustNoAllocShimSpec; ir_steps
    set pa4 := pa3 - mallocPhysCost 32; set sa4 := sa3 - mallocSlotsCost 32
    have hp5_p : mallocPhysCost 32 ≤ pa4 := by dsimp only [pa4, pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
    have hp5_s : mallocSlotsCost 32 ≤ sa4 := by dsimp only [sa4, sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
    ir_call (rdlAllocSpec m.Heap m.Block pa4 sa4 m.mallocStackNeed) with newPrivBuf
    swap; · exact ⟨by decide, by decide, by decide, by decide, hp5_p, hp5_s⟩
    ir_pure_left ⟨hnewPrivNe, _, _, hnewPrivBd⟩; ir_steps
    ir_branch hoom3; · exfalso; simp [hnewPrivNe] at hoom3
    ir_blk protoTripleApply_ir_27
    ir_call (memcpyUninitSpec .full sc.ratchetKey.privateKey.bytes.toList) with _mc2
    swap; · exact ⟨by rw [hprivLen32]; rfl, hnewPrivBd, by rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩
    ir_steps; ir_call rustNoAllocShimSpec; ir_steps
    set pa5 := pa4 - mallocPhysCost 32; set sa5 := sa4 - mallocSlotsCost 32
    have hp6_p : mallocPhysCost 32 ≤ pa5 := by dsimp only [pa5, pa4, pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
    have hp6_s : mallocSlotsCost 32 ≤ sa5 := by dsimp only [sa5, sa4, sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
    ir_call (rdlAllocSpec m.Heap m.Block pa5 sa5 m.mallocStackNeed) with newCkBuf
    swap; · exact ⟨by decide, by decide, by decide, by decide, hp6_p, hp6_s⟩
    ir_pure_left ⟨hnewCkNe, _, _, hnewCkBd⟩
    rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hnewCkBd ⊢
    ir_steps; ir_branch hoom4; · exfalso; simp [hnewCkNe] at hoom4
    have hck32 : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
    have htr_sc_split := split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr_sc_split
    ir_sep_rw [htr_sc_split]
    have htr_ck_split := loadPairQ_32 (p := trPtr + 0x5c#64) hck32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr_ck_split
    ir_sep_rw [htr_ck_split]
    ir_blk protoTripleApply_ir_28
    have hprivNz := ofNat64_ne_zero (by omega) hprivCapNz
    ir_branch hb28; · exfalso; rw [hprivNz] at hb28; cases hb28
    simp only [hq_idem]; ir_sep_rw [(loadPairQ_32 (p := newCkBuf) hck32).symm]
    ir_blk protoTripleApply_ir_29
    have hprivClr := vecBuf_clear privBuf privCap sc.ratchetKey.privateKey.bytes.toList (by omega) hprivBd
    rw [hprivLen32] at hprivClr
    ir_sep_apply hprivClr
    ir_call (freeBlockNoRefundSpec m.Heap m.Block privBuf privCap (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) m.freeStackNeed)
    ir_steps
    ir_blk protoTripleApply_ir_30; ir_branch hb30; · exfalso; simp at hb30
    ir_blk protoTripleApply_ir_31
    ir_sep_apply (ptsTo_to_uninit (p := boxPubPtr) (n := 33) hpubLen33)
    ir_call (freeBlockNoRefundSpec m.Heap m.Block boxPubPtr 33 (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) m.freeStackNeed)
    ir_steps
    ir_sep_rw [← htr_ck_split, ← htr_sc_split]
    ir_sep_apply (ptsTo_to_uninit (p := trPtr + 0x18#64) (n := 104) (someScBytes_len sc))
    ir_sep_rw [← split_someScBytes (p := ab 0) sc (by bv_omega)]
    ir_sep_apply (ptsTo_to_uninit (p := ab 0) (n := 104) (someScBytes_len sc))
    ir_sep_apply (forget_hdr24 (ab 0 + 104#64) (BitVec.ofNat 64 privCap) privBuf 32#64)
    have hm128 := ptsToUninit_merge2 (p := ab 0) (q := ab 0 + 104#64) (m := 104) (n := 24) (by bv_omega) (by decide)
    have hm152 := ptsToUninit_merge2 (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (m := 104) (n := 48) (by bv_omega) (by decide)
    let WandRes : SepProp :=
      ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33 ∗
      ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32 ∗
      ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32
    exact IRReaches.conseq (by dsimp only [TrMidFrameProto, WandRes]; sep_rw [hm128, hm152]; sep_cancel)
      (hb8_proto_ok m ab trPtr statePtr tr rcChs sd physAvail slotsAvail physNeed slotsNeed hst344
        33#64 newPubBuf 32#64 newPrivBuf newCkBuf (BitVec.zeroExtend 64 sc.chainKey.index)
        (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) WandRes
        (by dsimp only [pa5, pa4, pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega)
        (by dsimp only [sa5, sa4, sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega)
        fun ckPad hckPad => by
          rw [hsc_eq, show BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index) = sc.chainKey.index by bv_omega]
          dsimp only [WandRes, Option.map]
          exact Entails.trans (by sep_perm) (pack_some_sc (block := m.Block) (sc := sc) hst344 hckPad
            hnewPubNe (by rw [show (33#64 : BitVec 64).toNat = 33 from rfl] at hnewPubBd; omega)
            hnewPrivNe (by rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hnewPrivBd; omega)
            hnewCkNe (by omega)))
  by_cases hrk0 : oldRkCap = 0
  · subst hrk0; simp only [↓reduceIte]
    ir_branch hb; swap; · exfalso; simp at hb
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_rw [(loadPairQ_32 (p := newRkBuf) hrk32).symm]
    ir_sep_apply htr80_48
    exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_cancel) hb3
  · simp only [hrk0, ↓reduceIte]
    have hnz := ofNat64_ne_zero (by omega) hrk0
    ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_rw [(loadPairQ_32 (p := newRkBuf) hrk32).symm]
    ir_sep_apply htr80_48
    ir_blk protoTripleApply_ir_2
    ir_sep_apply (vecBuf_clear oldRkBuf oldRkCap sd.rootKey holdRkLe holdRkBd)
    ir_call (freeBlockNoRefundSpec m.Heap m.Block oldRkBuf oldRkCap pa1 sa1 m.freeStackNeed)
    ir_steps; exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_cancel) hb3

end ApplyProto

end BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers
