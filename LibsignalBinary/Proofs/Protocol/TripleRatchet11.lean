/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common
import GeneratedLean.VDec.ProtoV5TripleRatchetFromSessDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `TripleRatchet::from_session_state` ProofLib V5 Proof (`Protocol.TripleRatchet11`, `P117`)

Verifies `P117` (`TripleRatchet::from_session_state`, `hpl.sym_38`) on its lifted ProofLib V5
decompile certificate (`GeneratedLean.VDec.ProtoV5TripleRatchetFromSessDecomp`) via Tier-0
`MidProg` (`ProofLib.Arm64.V5`), exposing `tr_from_session_state_of_exact_remote_ik_atom_ok`,
`tr_from_session_state_atom_ok`, `tr_from_session_state_sym_ok`, and
`tr_from_session_state_of_remote_ik_spec_sym_ok`, and re-exporting the pure models, soundness
lemmas, and canonical `AbiSpec` from `TripleRatchet10a` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails Dfrac
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append sepExists_intro emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  PublicKey SenderChain ReceiverChain InvalidSessionReason SignalProtocolError
)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own ProtoChainData ProtoChainKeyData
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt ChainKeyAt OptSenderChainAt RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey sessionStateRemoteIkSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec public_key_deserialize_sym_ok public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecChainSpec drop_glue_vec_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym le16_w16 le32_w32 le64_w64 dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom trFromSessionStateSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  protoSenderChainDecode protoChainKeyDecode protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec cst16_off120_le128 keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoReceiverChainDecode? ProtoReceiverChainsWf map_ofReceiverChain_filterMap
  protoOptSenderChainDecode trMaxForwardJumps trExtract trSessionAfter
  trFromPhysNeed trFromSlotsNeed trFromStackNeed trFromSessionStateSpec
  cst16_off3a0_ptsTo pack_tr_err20 pack_empty_vec_u8 pack_empty_vec_chain
)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (
  b7 w16 w32 w64 len_le32 len_le64 ab0_off_bound_of bv64_eq_of_le
  extractLsb_lo64 extractLsb_hi64
  pack_loc7_14 le16_pack_loc45 trunc8_lsr48_loc6
  trunc16_lsr40_w64 trunc8_lsr16_lsr40_w64 trunc32_w64_eq trunc8_lsr32_w64
  trunc32_or1_shl32 trunc32_or1_shl32_hi trunc8_zext32 trunc16_zext32
  list_eq_ofFn_32 clampScalarBytes_ofFn
  ptsTo_cons_eq ptsTo_split_n ptsTo_join_step ptsTo_join_off
  ptsTo_eq_u16 ptsTo_eq_u32 ptsTo_eq_u64
  ptsToU64_split_u32 ptsToU128_eq_pair64 ptsTo_split_u64_b8
  ptsTo_split_7b_lo ptsTo_split_7b_hi ptsTo_split_7b_uninit_lo ptsTo_split_11q
  ptsTo_split_rk ptsTo_split_loc_in ptsTo_split_loc_out ptsTo_split_rem
  ptsTo_split_sr_in ptsTo_split_sr_out ptsTo_split_sk_io ptsTo_split_ck_out
  ptsTo_reslice_ck11 ptsTo_reslice_b24
  ptsTo_join_u64_tail ptsTo_join_u64_3 ptsTo_join_pair64_pad24 ptsTo_join_b36_pl40 ptsTo_join_spe40
  PqVecOk PqTail open_vec_at vec_slice_open vec_slice_close vec_open_close pack_empty_vec_u8 sessionStructureOwn_remIk_len_lt
  pack_opt_sc_none pack_opt_sc_some pack_opt_ck_none pack_opt_ck_some
  pq_vec_forget_bupd curvePubKeyResultOwn_forget_err
  abiCallOk_absorb_pers remote_ik_spec_lift_exact
)
open LibsignalBinary.Generated.Protocol (
  cst16_off120Atom cst16_off3a0AtomId cst16_off6f0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_146AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_273AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_311AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_360AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_361AtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainEEB1fAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId
)
open ProofLib.V4 (AllocaId SymId CallConvId Val wpBlockTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_sret_first
  mkV4SretSpec aapcs64GprVals
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_sret
)
open GeneratedLean.VDec.ProtoV5TripleRatchetFromSessDecomp (
  tripleRatchetFromSess_cc tripleRatchetFromSess_ccTable
  tripleRatchetFromSess_hints tripleRatchetFromSess_l2 tripleRatchetFromSess_lowerSoundWith
)

-- Re-export `TripleRatchet10a` pure models, soundness lemmas, budgets, & canonical `AbiSpec`
public section

export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoMessageKeyDecode? protoMessageKeyDecode_ofGenerator
  protoReceiverChainDecode? protoReceiverChainDecode_ofReceiverChain
  filterMap_protoReceiverChainDecode_ofReceiverChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  ProtoReceiverChainsWf map_ofReceiverChain_filterMap protoReceiverChainsWf_ofSession
  protoOptSenderChainDecode protoOptSenderChainDecode_ofSenderChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trMaxForwardJumps trExtract trSessionAfter tr_session_after_eq trExtract_ofSession
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trSessionAfter_ofSession trExtract_maxForwardJumps trExtract_chainsOk
  trFromPhysNeed trFromSlotsNeed
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trFromStackNeed trFromSessionStateSpec
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
)

@[simp] theorem protoReceiverChainsWf_nil : ProtoReceiverChainsWf [] := ⟨[], rfl⟩

@[simp] theorem protoReceiverChainsWf_map_ofReceiverChain (rcs : List ReceiverChain) :
    ProtoReceiverChainsWf (rcs.map .ofReceiverChain) := ⟨rcs, rfl⟩

end

/-! ## 1. `CalleeEnv`, `VecProtoChainHeap`, & TR-Specific Framing Helpers -/

private def VecProtoChainHeap (block : BitVec 64 → Nat → SepProp)
    (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData) : SepProp :=
  ⌜chs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
    rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧ rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
  (if rcCap = 0 then emp
   else ProtoChainSliceOwn block rcBuf .full chs ∗
     ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
     block rcBuf (104 * rcCap))

private theorem vecProtoChainOwn_of_words (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (hdrPtr + 8#64) .full rcBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  refine Entails.trans (by sep_perm : _ ⊢ VecProtoChainHeap block rcCap rcBuf chs ∗
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (hdrPtr + 8#64) .full rcBuf ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length))) ?_
  dsimp only [VecProtoChainOwn, VecProtoChainHeap]; simp only [↓reduceIte]
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ rcCap); refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  exact AtomSep.pure_sepConj_intro_left ⟨hhdr, hp⟩ (by sep_perm)

private theorem vecProtoChainOwn_of_bytes (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 chs.length)) ∗ VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  rw [← ptsTo_join_u64_3 hdrPtr (BitVec.ofNat 64 rcCap) rcBuf (BitVec.ofNat 64 chs.length)]
  exact Entails.trans (by sep_perm) (vecProtoChainOwn_of_words block hdrPtr rcCap rcBuf chs hhdr)

private def trEntrySym : SymId := 100

private def trSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize"
  | 1 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_361AtomId
  | 2 => pl.atomAddr cst16_off6f0AtomId
  | 3 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainEEB1fAtomId
  | 4 => pl.atomAddr cst16_off3a0AtomId
  | 5 => pl.symAddr "_RNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
  | 6 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_360AtomId
  | 7 => pl.symAddr sessionStateRemoteIkSym
  | 8 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_146AtomId
  | 9 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId
  | 10 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_311AtomId
  | 11 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_273AtomId
  | 12 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId
  | 13 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 100 => pl.atomAddr trFromSessionStateAtom.id
  | _ => 0#64

private def trStackOf (mcs : Nat) : SymId → Nat
  | 100 => 496 + mcs
  | _ => mcs

private def trDeserPre (x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8))
    (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [slP, lenV] =>
    ⌜sret = x.1 ∧ slP = x.2.1 ∧ lenV = BitVec.ofNat 64 x.2.2.2.length ∧
      x.2.2.2.length < 2 ^ 63 ∧ x.1.toNat + 40 ≤ 2 ^ 64 ∧ x.2.1.toNat + x.2.2.2.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit x.1 40 ∗ ptsTo x.2.1 x.2.2.1 x.2.2.2
  | _ => ⌜False⌝

private def trDeserPost (x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8))
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  CurvePubKeyResultOwn x.1 .full (PublicKey.deserialize x.2.2.2) ∗ ptsTo x.2.1 x.2.2.1 x.2.2.2

private def trRemIkPre (block : BitVec 64 → Nat → SepProp)
    (statePtr : BitVec 64) (sdAfter : ProtoSessionData) (remSret : BitVec 64)
    (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [selfP] =>
    ⌜sret = remSret ∧ selfP = statePtr ∧ remSret.toNat % 8 = 0 ∧
      remSret.toNat + 56 ≤ 2 ^ 64 ∧ sdAfter.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit remSret 56 ∗ SessionStructureOwn block statePtr .full sdAfter
  | _ => ⌜False⌝

private def trRemIkPost {pl : LinkPlacement} (block : BitVec 64 → Nat → SepProp)
    (statePtr : BitVec 64) (sdAfter : ProtoSessionData) (remSret : BitVec 64)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  RemoteIkExactResultOwn pl remSret .full (protoRemoteIkDecode sdAfter.remoteIdentityPublic) ∗
    SessionStructureOwn block statePtr .full sdAfter

private def trDropVcPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (x : BitVec 64 × List ProtoChainData × Nat × Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [hdrP] =>
    ⌜hdrP = x.1⌝ ∗ VecProtoChainOwn block x.1 .full x.2.1 ∗ heap x.2.2.1 x.2.2.2
  | _ => ⌜False⌝

private def trDropVcPost (heap : Nat → Nat → SepProp)
    (x : BitVec 64 × List ProtoChainData × Nat × Nat) (_ _ : List (BitVec 64)) : SepProp :=
  ptsToUninit x.1 24 ∗ heap x.2.2.1 x.2.2.2

private def trDropSpePre (x : BitVec 64 × Nat × List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [selfP] =>
    ⌜selfP = x.1 ∧ x.1.toNat + 48 ≤ 2 ^ 64 ∧ x.2.1 ≤ 27 ∧
      isSpeCopyTag x.2.1 = true ∧ x.2.2.length = 40⌝ ∗
    ptsToU64 x.1 .full (speTagBaseWord + BitVec.ofNat 64 x.2.1) ∗ ptsTo (x.1 + 8#64) .full x.2.2
  | _ => ⌜False⌝

private def trDropSpePost (x : BitVec 64 × Nat × List (BitVec 8)) (_ _ : List (BitVec 64)) : SepProp :=
  ptsToUninit x.1 48

private def trDeallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (x : BitVec 64 × Nat × Nat × Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [p, sz, al] =>
    ⌜p = x.1 ∧ sz = BitVec.ofNat 64 x.2.1 ∧ al = 1#64 ∧ x.1 ≠ 0#64⌝ ∗
    ptsToUninit x.1 x.2.1 ∗ block x.1 x.2.1 ∗ heap x.2.2.1 x.2.2.2
  | _ => ⌜False⌝

private def trDeallocPost (heap : Nat → Nat → SepProp)
    (x : BitVec 64 × Nat × Nat × Nat) (_ _ : List (BitVec 64)) : SepProp :=
  heap x.2.2.1 x.2.2.2

private def trBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := trSymAddr pl
    callConvs := tripleRatchetFromSess_ccTable
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False }

private def trExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : Arm64EnvCtx :=
  ((((((trBaseEnv pl)
    |>.withCallFam 0 1 (fun x => mkV4SretSpec 1 2 (trDeserPre x) (trDeserPost x)))
    |>.withCallFam 5 1 (fun x => mkV4SretSpec 1 2 (trDeserPre x) (trDeserPost x)))
    |>.withCallFam 7 3 (fun remSret => mkV4SretSpec 3 1
        (trRemIkPre m.Block statePtr (trSessionAfter sd) remSret)
        (trRemIkPost (pl := pl) m.Block statePtr (trSessionAfter sd) remSret)))
    |>.withCallFam 3 2 (fun x => mkV4GprSpec 2 1 0 (trDropVcPre m.Heap m.Block x) (trDropVcPost m.Heap x)))
    |>.withCallFam 9 4 (fun x => mkV4GprSpec 4 1 1 (trDropSpePre x) (trDropSpePost x)))
    |>.withCallFam 13 5 (fun x => mkV4GprSpec 5 3 0 (trDeallocPre m.Heap m.Block x) (trDeallocPost m.Heap x))

private theorem trExt_symAddr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) (s : SymId) :
    (trExt m statePtr sd).symAddr s = trSymAddr pl s := rfl

private theorem trExt_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData)
    (x : BitVec 64 × Nat × Nat × Nat) :
    (trExt m statePtr sd).calls 13 5 (mkV4GprSpec 5 3 0 (trDeallocPre m.Heap m.Block x) (trDeallocPost m.Heap x)) :=
  Arm64EnvCtx.withCallFam_self ..

private theorem trExt_call_drop_spe {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData)
    (x : BitVec 64 × Nat × List (BitVec 8)) :
    (trExt m statePtr sd).calls 9 4 (mkV4GprSpec 4 1 1 (trDropSpePre x) (trDropSpePost x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..)

private theorem trExt_call_drop_vc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData)
    (x : BitVec 64 × List ProtoChainData × Nat × Nat) :
    (trExt m statePtr sd).calls 3 2 (mkV4GprSpec 2 1 0 (trDropVcPre m.Heap m.Block x) (trDropVcPost m.Heap x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..))

private theorem trExt_call_remik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) (remSret : BitVec 64) :
    (trExt m statePtr sd).calls 7 3 (mkV4SretSpec 3 1
      (trRemIkPre m.Block statePtr (trSessionAfter sd) remSret)
      (trRemIkPost (pl := pl) m.Block statePtr (trSessionAfter sd) remSret)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self ..)))

private theorem trExt_call_tryFrom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData)
    (x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8)) :
    (trExt m statePtr sd).calls 5 1 (mkV4SretSpec 1 2 (trDeserPre x) (trDeserPost x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..))))

private theorem trExt_call_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData)
    (x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8)) :
    (trExt m statePtr sd).calls 0 1 (mkV4SretSpec 1 2 (trDeserPre x) (trDeserPost x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ..)))))

private def trAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout tripleRatchetFromSess_hints.frameSize tripleRatchetFromSess_hints.chunks

private def trProg : MidProg :=
  MidProg.add MidProg.empty trEntrySym
    { fn := tripleRatchetFromSess_l2, cc := 0, abPred := trAbPred }

private abbrev TrHab (ab : AllocaId → BitVec 64) : Prop :=
  trAbPred ab ∧ (ab 0).toNat + 400 ≤ 2 ^ 64

private theorem tr_ab0_off_bound {ab : AllocaId → BitVec 64} (hab : TrHab ab) {off len : Nat}
    (hle : off + len ≤ 400) : (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  ab0_off_bound_of hab.2 hle

private theorem tr_ab0_336_align8 {ab : AllocaId → BitVec 64} (hab : TrHab ab) :
    (ab 0 + 336#64).toNat % 8 = 0 := by
  obtain ⟨sp0, hsp0, hab_eq⟩ := hab.1
  have hab0 : ab 0 = sp0 + BitVec.ofInt 64 (-496) := by
    rw [hab_eq]; rfl
  have hmod16 : (ab 0).toNat % 16 = 0 := by
    rw [hab0, BitVec.toNat_add, BitVec.toNat_ofInt]; omega
  have h400 := hab.2
  rw [BitVec.toNat_add, show (336#64 : BitVec 64).toNat = 336 from rfl,
      Nat.mod_eq_of_lt (a := (ab 0).toNat + 336) (by omega)]
  omega

private theorem tr_select_maxForwardJumps (selfSessWord : BitVec 64) (selfSession : Bool)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession) :
    (if (BitVec.truncate 32 selfSessWord == 0#32) = true then 25000#64
     else 18446744073709551615#64) = BitVec.ofNat 64 (trMaxForwardJumps selfSession) := by
  cases selfSession with
  | false =>
    rw [show BitVec.truncate 32 selfSessWord = 0#32 by simpa [bne_iff_ne] using hself]; decide
  | true =>
    rw [beq_eq_false_iff_ne.mpr (show BitVec.truncate 32 selfSessWord ≠ 0#32 by simpa [bne_iff_ne] using hself)]
    decide

private theorem cst16_off120_u128_eq (p : BitVec 64) :
    AtomSep.ptsToU128 p .full (word128OfBytesLE cst16_off120Atom.bytes 0) =
    ptsTo p .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) := by
  dsimp only [AtomSep.ptsToU128]
  rw [show leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0) = cst16_off120Atom.bytes by decide,
    show cst16_off120Atom.bytes = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) by
      rw [← cst16_off120_le128]; decide]

private theorem ptsTo_encodeLE_w8 (p : BitVec 64) (v : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 p .full v := rfl

private theorem ptsTo_encodeLE_w16 (p : BitVec 64) (v : BitVec 16) :
    ptsTo p .full (Val.encodeLE .w16 (.int .w16 v)) = AtomSep.ptsToU16 p .full v := rfl

private theorem ptsTo_encodeLE_w32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 p .full v := rfl

private theorem ptsTo_encodeLE_w64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsTo p .full (leBytes128 v) := rfl

private theorem tr_pq_empty_pack {block : BitVec 64 → Nat → SepProp}
    (statePtr : BitVec 64) (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) :
    (ptsToU64 (statePtr + 120#64) .full 0#64 ∗ ptsToU64 (statePtr + 120#64 + 8#64) .full (BitVec.zeroExtend 64 1#32) ∗
      ptsToU64 (statePtr + 136#64) .full 0#64) ⊢ RustVecU8Own block (statePtr + 0x78#64) .full [] := by
  have h := TripleRatchetV1Common.pack_empty_vec_u8 (block := block) (statePtr + 0x78#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  rw [show BitVec.zeroExtend 64 1#32 = 1#64 by decide]; exact h

private def TrSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗ RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗ RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem tr_sess_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ TrSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, TrSessRest]; sep_perm

private theorem tr_sess_close_empty_rc (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗ VecProtoChainOwn block (ptr + 0x48#64) .full [] ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗ TrSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with receiverChains := [] } := by
  dsimp only [SessionStructureOwn, TrSessRest]; rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm

private def TrB9Rest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full [] ∗ RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem tr_b9_sess_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full { sd with receiverChains := [] } ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr .full sd.localIdentityPublic ∗
      RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ TrB9Rest block ptr sd := by
  dsimp only [SessionStructureOwn, TrB9Rest]; sep_perm

private theorem tr_b9_sess_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block ptr .full sd.localIdentityPublic ∗ RustVecU8Own block (ptr + 0x78#64) .full [] ∗
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ TrB9Rest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with receiverChains := [], pqRatchetState := [] } := by
  dsimp only [SessionStructureOwn, TrB9Rest]; rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm

private theorem tr_hrs_split (p : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64)
    (nChs : Nat) (rsTail152 : List (BitVec 8)) (h152 : rsTail152.length = 152) :
    ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 nChs) ++ rsTail152) =
      (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 nChs)) ∗
       ptsTo (p + 24#64) .full rsTail152) :=
  (ptsTo_join_step (by simp) (by simp [h152])).symm

private theorem tr_b9_pack_rs (block : BitVec 64 → Nat → SepProp)
    (p rcBuf : BitVec 64) (rcCap : Nat) (sd : ProtoSessionData) (selfSession : Bool)
    (optSc : Option SenderChain) (scBytes104 pad4 : List (BitVec 8))
    (hp176 : p.toNat + 176 ≤ 2 ^ 64) (hsc104 : scBytes104.length = 104) (hpad4 : pad4.length = 4)
    (hwf : ProtoReceiverChainsWf sd.receiverChains)
    (hopt : ptsTo (p + 24#64) .full scBytes104 ⊢ OptSenderChainAt (p + 24#64) .full optSc) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++
        (scBytes104 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
          leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4)) ∗
      VecProtoChainHeap block rcCap rcBuf sd.receiverChains) ⊢
    RatchetStateOwn block p .full
      ⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
       sd.previousCounter, trMaxForwardJumps selfSession⟩ := by
  have hsplit : ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++
        (scBytes104 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
          leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4)) =
      (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
       ptsTo (p + 24#64) .full scBytes104 ∗ ptsTo (p + 128#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
       ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
       ptsToU32 (p + 168#64) .full sd.previousCounter ∗ ptsTo (p + 172#64) .full pad4) := by
    dsimp only [ptsToU32, ptsToU64]; simp only [← AtomSep.sepConj_assoc]
    repeat' (rw [ptsTo_join_step (by simp [hsc104]) (by simp [hsc104, hpad4])]; simp only [List.append_assoc])
  rw [hsplit]; dsimp only [RatchetStateOwn]; rw [map_ofReceiverChain_filterMap hwf]
  refine Entails.trans ?_ (sepExists_intro _ pad4); rw [pure_eq_emp ⟨hp176, hpad4⟩, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_left _ (vecProtoChainOwn_of_bytes block p rcCap rcBuf sd.receiverChains (by bv_omega)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hopt))
  simp only [BitVec.ofNat, OfNat.ofNat]; sep_perm

private theorem tr_opt_sc_none (p : BitVec 64) (tail100 : List (BitVec 8))
    (hp : p.toNat + 104 ≤ 2 ^ 64) (ht100 : tail100.length = 100) :
    ptsTo p .full (leBytes32 0#32 ++ tail100) ⊢ OptSenderChainAt p .full none := by
  dsimp only [OptSenderChainAt]; rw [ptsTo_append (by simp [ht100]), len_le32]
  refine Entails.trans ?_ (sepExists_intro _ tail100)
  rw [pure_eq_emp ⟨hp, ht100⟩, emp_sepConj]; dsimp only [ptsToU32]; sep_perm

private theorem tr_opt_sc_some (p : BitVec 64) (ch : ProtoChainData) (srPk : PublicKey)
    (ckData : ProtoChainKeyData) (hp : p.toNat + 104 ≤ 2 ^ 64) (hsk32 : ch.senderRatchetKeyPrivate.length = 32) :
    ptsTo p .full (leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index) ⊢
    OptSenderChainAt p .full
      (some ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
             ⟨bytesToKey32 ckData.key, ckData.index⟩⟩) := by
  have hcl32 : (clampScalarBytes ch.senderRatchetKeyPrivate).length = 32 := by simp [clampScalarBytes, hsk32]
  have hsp : ptsTo p .full (leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index) =
      (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full srPk.bytes.toList ∗
       ptsTo (p + 36#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
       ptsTo (p + 68#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key)) ∗
       ptsToU32 (p + 100#64) .full ckData.index) := by
    dsimp only [ptsToU32]; simp only [← AtomSep.sepConj_assoc]
    repeat' (rw [ptsTo_join_step (by simp [hcl32]) (by simp [hcl32])]; simp only [List.append_assoc])
  rw [hsp]; dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
  rw [pure_eq_emp hp, pure_eq_emp (show (p + 4#64).toNat + 64 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (p + 4#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (p + 4#64 + 32#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (p + 0x44#64).toNat + 36 ≤ 2 ^ 64 by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd, List.Vector.toList]; sep_perm

private abbrev cst3a0 (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes

private abbrev trPqUninit (block : BitVec 64 → Nat → SepProp) (pqCap : Nat) (pqBuf : BitVec 64) : SepProp :=
  if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ block pqBuf pqCap

private abbrev rs176Bytes (sd : ProtoSessionData) (rcCap : Nat) (rcBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
  leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152

private abbrev TrRsPack (block : BitVec 64 → Nat → SepProp) (sd : ProtoSessionData) (selfSession : Bool)
    (rcCap : Nat) (rcBuf : BitVec 64) (rsTail152 : List (BitVec 8)) (optSc : Option SenderChain) : Prop :=
  ∀ p : BitVec 64, p.toNat + 176 ≤ 2 ^ 64 → ProtoReceiverChainsWf sd.receiverChains →
    (ptsTo p .full (rs176Bytes sd rcCap rcBuf rsTail152) ∗ VecProtoChainHeap block rcCap rcBuf sd.receiverChains) ⊢
    RatchetStateOwn block p .full
      ⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
       sd.previousCounter, trMaxForwardJumps selfSession⟩

private abbrev trPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln : Nat) : List Val → SepProp := fun rets =>
  |==> (midAllocaRes arm64V4Arch.logic tripleRatchetFromSess_l2.allocas ab ∗
        matchGprList 0 rets fun _ =>
          ∃ₛ pa', ∃ₛ sa', ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
            TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
            SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ m.Heap pa' sa')

private abbrev trCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln : Nat) : MidBlockCtx arm64V4Arch .erased :=
  { prog := trProg
    ext := trExt m statePtr sd
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := tripleRatchetFromSess_l2
    ab := ab
    post := trPost m ab sretPtr statePtr sd selfSession pa sa pn sln }

private abbrev trErrCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (pa sa pqCap : Nat) (pqBuf : BitVec 64) : SepProp :=
  ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
  VecProtoChainOwn m.Block (ab 0 + 40#64) .full sd.receiverChains ∗
  trPqUninit m.Block pqCap pqBuf ∗ m.Heap pa sa ∗ cst3a0 pl

private abbrev trLiveCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (pa sa rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) : SepProp :=
  ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
  ptsTo (ab 0 + 40#64) .full (rs176Bytes sd rcCap rcBuf rsTail152) ∗
  VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
  PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst3a0 pl

/-! ## 2. Factored ProofLib V5 Tier-0 Stage Proofs -/

section TrProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
  {sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64}
  {sd : ProtoSessionData} {selfSession : Bool} {pa sa pn sln : Nat}

local notation "TR" => MidBlockCtx.wpBlk (trCtx m ab sretPtr statePtr sd selfSession pa sa pn sln)
local notation "TEC" => trErrCore m ab sretPtr statePtr sd pa sa
local notation "TLC" => trLiveCore m ab sretPtr statePtr sd pa sa

private theorem ofNat64_eq_32_ne {n cap : Nat} (hle : n ≤ cap) (h63 : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 n != 32#64) = false) : n = 32 := by
  have heq : BitVec.ofNat 64 n = 32#64 := bne_eq_false_iff_eq.mp h
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this

private theorem tr_pack_err20_pair64 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (b24 b208 : List (BitVec 8)) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hb24 : b24.length = 24) (hb208 : b208.length = 208) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0)) ∗
      ptsToU64 (sretPtr + 16#64) .full w1 ∗ ptsToU64 (sretPtr + 16#64 + 8#64) .full w2 ∗
      ptsTo (sretPtr + 32#64) .full b24 ∗ ptsTo (sretPtr + 56#64) .full b208) ⊢
      TripleRatchetResultOwn m.Block sretPtr .full (.error (.invalidSessionStructure r)) := by
  have h40 := ptsTo_join_pair64_pad24 (sretPtr + 16#64) w1 w2 b24 hb24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
  refine Entails.trans ?_ (pack_tr_err20 (block := m.Block) (sretPtr := sretPtr)
    (payload40 := leBytes64 w1 ++ leBytes64 w2 ++ b24) (tail208 := b208) r hsret264 (by simp [hb24]) hb208)
  rw [← cst16_off120_le128, show sretPtr + 0x10#64 = sretPtr + 16#64 from rfl, ← h40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem tr_progArch_symAddr (s : SymId) :
    (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (trExt m statePtr sd) s = trSymAddr pl s := rfl

private theorem tr_nil_br {bid tgt : Nat} {argVars : List ProofLib.V4.VarId}
    {env args : List Val} {P : SepProp}
    (hArgs : ProofLib.V4.envGetList env argVars = args) (hNext : P ⊢ TR tgt args) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          [] env (fun env' => wpTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (trExt m statePtr sd) bid TR
            (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
            (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (.br tgt argVars) env') :=
  ProofLib.V4.Tactics.wpOps_nil_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o))
    (ProofLib.V4.Tactics.wpTerm_br_erased_eq
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o))
      hArgs hNext)

private theorem tr_elim_bupd {bid : Nat} {args : List Val} {P : SepProp}
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd tripleRatchetFromSess_l2 20 bid true = true)
    (hNext : P ⊢ TR bid args) : (|==> P) ⊢ TR bid args := by
  refine Entails.trans (AtomSep.bupd_mono hNext) ?_
  dsimp only [MidBlockCtx.wpBlk, trCtx]
  exact ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (P := trProg) (fuel := 20)
    (postBupd := true) (fun _ _ => by
      change (|==> |==> _) ⊢ (|==> _)
      rw [AtomSep.bupd_trans]; exact Entails.rfl) hAbs

private theorem bupd_u_u8 (a : BitVec 64) (v : BitVec 8) :
    ptsToU8 a .full v ⊢ |==> ptsToUninit a 1 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len rfl

private theorem bupd_u_u16 (a : BitVec 64) (v : BitVec 16) :
    AtomSep.ptsToU16 a .full v ⊢ |==> ptsToUninit a 2 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len rfl

private theorem bupd_u_u32 (a : BitVec 64) (v : BitVec 32) :
    ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len rfl

private theorem bupd_u_u64 (a : BitVec 64) (v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len rfl

private theorem bupd_u_uninit (a : BitVec 64) (n : Nat) :
    ptsToUninit a n ⊢ |==> ptsToUninit a n :=
  AtomSep.bupd_intro _

private theorem bupd_u_merge {P Q : SepProp} {a b : BitVec 64} {n m k : Nat}
    (h1 : P ⊢ |==> ptsToUninit a n) (h2 : Q ⊢ |==> ptsToUninit b m)
    (hAddr : a + BitVec.ofNat 64 n = b) (hSum : n + m = k) (h64 : k ≤ 2 ^ 64) :
    (P ∗ Q) ⊢ |==> ptsToUninit a k := by
  refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) ?_
  rw [AtomSep.bupd_trans]
  refine AtomSep.bupd_mono ?_
  subst hSum
  rw [TripleRatchetV1Common.uninit_join_eq hAddr.symm h64]; exact Entails.rfl

private theorem bupd_u_b7 (a : BitVec 64) (f : Fin 32 → BitVec 8) :
    ptsTo a .full (b7 f) ⊢ |==> ptsToUninit a 7 := AtomSep.stackFrame_ptsTo_to_uninit_len rfl

private theorem bupd_u_len3 (a : BitVec 64) (b0 b1 b2 : BitVec 8) :
    ptsTo a .full [b0, b1, b2] ⊢ |==> ptsToUninit a 3 := AtomSep.stackFrame_ptsTo_to_uninit_len rfl

private theorem bupd_u_len5 (a : BitVec 64) (b0 b1 b2 b3 b4 : BitVec 8) :
    ptsTo a .full [b0, b1, b2, b3, b4] ⊢ |==> ptsToUninit a 5 := AtomSep.stackFrame_ptsTo_to_uninit_len rfl

local syntax "tr_reclaim_leaf" : tactic
local macro_rules
  | `(tactic| tr_reclaim_leaf) =>
    `(tactic| (
      first
      | exact bupd_u_uninit _ _
      | exact bupd_u_u8 _ _
      | exact bupd_u_u16 _ _
      | exact bupd_u_u32 _ _
      | exact bupd_u_u64 _ _
      | exact bupd_u_b7 _ _
      | exact bupd_u_len3 _ _ _ _
      | exact bupd_u_len5 _ _ _ _ _ _
      | (apply AtomSep.stackFrame_ptsTo_to_uninit_len; assumption)))

local syntax "tr_reclaim_chain" : tactic
local macro_rules
  | `(tactic| tr_reclaim_chain) =>
    `(tactic| (
      repeat (
        apply bupd_u_merge
        · tr_reclaim_leaf)
      tr_reclaim_leaf
      all_goals (first | (rw [BitVec.add_assoc]; simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]) | simp only [BitVec.ofNat_eq_ofNat] | rfl | omega)))

private theorem tr_join_u8_u8_u32_u16 (p : BitVec 64) (b0 b1 : BitVec 8) (v32 : BitVec 32) (v16 : BitVec 16) :
    (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1 ∗ ptsToU32 (p + 2#64) .full v32 ∗
      AtomSep.ptsToU16 (p + 6#64) .full v16) =
    ptsTo p .full ([b0, b1] ++ leBytes32 v32 ++ leBytes16 v16) := by
  dsimp only [ptsToU8, ptsToU32, AtomSep.ptsToU16]
  rw [ptsTo_split_n p .full 6 ([b0, b1] ++ leBytes32 v32 ++ leBytes16 v16) (by simp) (by simp)]
  rw [List.take_left' (by simp), List.drop_left' (by simp)]
  rw [ptsTo_split_n p .full 2 ([b0, b1] ++ leBytes32 v32) (by simp) (by simp)]
  rw [List.take_left' (by simp), List.drop_left' (by simp)]
  rw [ptsTo_split_n p .full 1 [b0, b1] (by simp) (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, AtomSep.sepConj_assoc]

private theorem tr_reslice_7b_write (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (tail3 : List (BitVec 8))
    (h3 : tail3.length = 3) :
    (ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗ ptsTo (p + 4#64) .full tail3) =
    (ptsTo p .full [b0, b1, b2] ∗ ptsTo (p + 3#64) .full (b3 :: tail3)) := by
  dsimp only [ptsToU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]
  rw [show List.take 4 (List.drop 0 [b0, b1, b2, b3]) = [b0, b1, b2, b3] from rfl]
  rw [ptsTo_split_n p .full 3 [b0, b1, b2, b3] (by simp) (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [show p + 4#64 = p + 3#64 + 1#64 by bv_solve,
      AtomSep.sepConj_assoc, ← AtomSep.IPM.EnvsEntails.ptsTo_cons_eq (p + 3#64) .full b3 tail3 (by omega)]

private theorem tr_u64_split_4_2_2 (p v : BitVec 64) :
    ptsToU64 p .full v =
      (ptsTo p .full ((leBytes64 v).take 4) ∗ ptsTo (p + 4#64) .full (((leBytes64 v).drop 4).take 2) ∗
       ptsTo (p + 6#64) .full ((leBytes64 v).drop 6)) := by
  dsimp only [ptsToU64]
  rw [ptsTo_split_n p .full 4 (leBytes64 v) (by simp) (by simp),
      ptsTo_split_n (p + 4#64) .full 2 ((leBytes64 v).drop 4) (by simp) (by simp)]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem tr_ex_elim {α : Sort _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem tr_apply_left {P Q A R G : SepProp} (h : P ⊢ Q)
    (hperm : A ⊢ P ∗ R) (hnext : (Q ∗ R) ⊢ G) : A ⊢ G :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left _ h) hnext)

private theorem tr_rw_left {P Q A R G : SepProp} (heq : P = Q)
    (hperm : A ⊢ P ∗ R) (hnext : (Q ∗ R) ⊢ G) : A ⊢ G :=
  Entails.trans hperm (by rw [heq]; exact hnext)

private theorem tr_bupd_left {P Q A R G : SepProp} (h : P ⊢ |==> Q)
    (hperm : A ⊢ P ∗ R) (hnext : (|==> (Q ∗ R)) ⊢ G) : A ⊢ G :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left _ h) (Entails.trans (bupd_frame_r _ _) hnext))

private def opsIsPureLoad : List ProofLib.V4.Op → Bool
  | .pure _ _ :: .load _ _ :: _ => true
  | _ => false

private def opsIsPurePureLoad : List ProofLib.V4.Op → Bool
  | .pure _ _ :: .pure _ _ :: .load _ _ :: _ => true
  | _ => false

private theorem tr_b34_bupd {args : List Val} {P : SepProp}
    (hNext : P ⊢ TR 34 args) : (|==> P) ⊢ TR 34 args := by
  let A := ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)
  have heq : TR 34 args = ProofLib.V4.wpBlockStep A .erased (trExt m statePtr sd) { tlsBase := 0#64 }
      tripleRatchetFromSess_l2 ab (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
      (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (fun o _ => onExit o) TR 34 args :=
    ProofLib.V4.wpBlockTerm_eq_step A .erased (trExt m statePtr sd) { tlsBase := 0#64 }
      tripleRatchetFromSess_l2 ab (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
      (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (fun o _ => onExit o) 34 args
  refine Entails.trans (AtomSep.bupd_mono hNext) ?_
  rw [heq]
  have hblk : tripleRatchetFromSess_l2.blocks[34]? = some (tripleRatchetFromSess_l2.blocks[34]'(by decide +kernel)) := by
    simp
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hblk]
  have hemp : A.emitLeak .erased (.blockEntry 34) = emp := rfl
  rw [hemp]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
  rw [emp_sepConj]
  have hchk : opsIsPureLoad (tripleRatchetFromSess_l2.blocks[34]'(by decide +kernel)).ops = true := by decide +kernel
  cases hops : (tripleRatchetFromSess_l2.blocks[34]'(by decide +kernel)).ops with
  | nil => rw [hops] at hchk; cases hchk
  | cons o1 t1 =>
    cases o1 with
    | pure op1 a1 =>
      cases t1 with
      | nil => rw [hops] at hchk; cases hchk
      | cons o2 rest =>
        cases o2 with
        | load w v =>
          exact (@ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure trProg (trExt m statePtr sd) { tlsBase := 0#64 } ab
            (fun o _ => onExit o) op1 a1 (.load w v :: rest) _ _
            (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad _ _ _ _ _ _ _ _ _ _)).elim_bupd
        | _ => rw [hops] at hchk; cases hchk
    | _ => rw [hops] at hchk; cases hchk

private theorem tr_wpOps_call_bupd {sym : SymId} {cc : ProofLib.V4.CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hNext : Q ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k :=
  Entails.trans hUpd (Entails.trans (AtomSep.bupd_mono hNext)
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall trProg (trExt m statePtr sd) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) sym cc argVars rest env k).elim_bupd)

private theorem tr_wpOps_pure_load_bupd {op : ProofLib.V4.CorePureOp} {args : List ProofLib.V4.VarId}
    {w : ProofLib.V4.MemW} {v : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hNext : P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.pure op args :: .load w v :: rest) env k) :
    (|==> P) ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.pure op args :: .load w v :: rest) env k :=
  Entails.trans (AtomSep.bupd_mono hNext)
    (@ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure trProg (trExt m statePtr sd) { tlsBase := 0#64 } ab
      (fun o _ => onExit o) op args (.load w v :: rest) env k
      (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad _ _ _ _ _ _ _ _ _ _)).elim_bupd

private theorem tr_ret_7 (hab : TrHab ab) (P : SepProp)
    (hP : P ⊢ TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0) 400) : P ⊢ TR 7 [] := by
  refine Entails.trans hP ?_
  prog_enter
  prog_steps_block
  dsimp only [trPost, matchGprList]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [show midAllocaRes arm64V4Arch.logic tripleRatchetFromSess_l2.allocas ab =
        (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp) from rfl]
  rw [pure_eq_emp hab.2, emp_sepConj, sepConj_emp]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro (fun pa' => ∃ₛ sa', _) pa))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
  rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]
  sep_perm

private theorem tr_err_b6 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
      m.Heap pa sa ∗ cst3a0 pl ∗ ptsToUninit (ab 0) 400) ⊢
    TR 6 [.int .w64 sretPtr, .int .w64 w1, .int .w64 w2] := by
  dsimp only [cst3a0]
  prog_enter
  prog_alloca_split sretPtr into [16, 8, 8, 24, 208]
  prog_steps_block
  prog_materialize (sretPtr + 32#64); intro b24 hb24
  prog_materialize (sretPtr + 56#64); intro b208 hb208
  rw [tr_progArch_symAddr, show trSymAddr pl 4 = pl.atomAddr cst16_off3a0AtomId from rfl]
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  exact tr_ret_7 hab _ (by
    rw [hextr]
    have hpack := tr_pack_err20_pair64 (m := m) r w1 w2 b24 b208 hsret264 hb24 hb208
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack ⊢
    sep_rw [hpack]; sep_cancel)

private theorem tr_err_b5 (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
      VecProtoChainOwn m.Block (ab 0 + 336#64) .full sd.receiverChains ∗
      m.Heap pa sa ∗ cst3a0 pl ∗ ptsToUninit (ab 0) 336 ∗ ptsToUninit (ab 0 + 360#64) 40) ⊢
    TR 5 [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 w1, .int .w64 w2] := by
  prog_enter
  prog_steps_block
  prog_ext_call! (trExt_call_drop_vc m statePtr sd (ab 0 + 336#64, sd.receiverChains, pa, sa)) => _
  dsimp only []
  refine tr_nil_br rfl ?_
  have hu400 : (ptsToUninit (ab 0) 336 ∗ ptsToUninit (ab 0 + 336#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 40) =
      ptsToUninit (ab 0) 400 := by
    rw [← AtomSep.sepConj_assoc,
        TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega),
        TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega)]
  exact Entails.trans (by rw [← hu400]; sep_perm) (tr_err_b6 r w1 w2 hab hsret264 hextr)

private theorem tr_err_b32 (hab : TrHab ab) :
    (TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
      VecProtoChainOwn m.Block (ab 0 + 40#64) .full sd.receiverChains ∗ m.Heap pa sa ∗
      cst3a0 pl ∗ ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 64#64) 336) ⊢
    TR 32 [] := by
  prog_enter
  prog_steps_block
  prog_ext_call! (trExt_call_drop_vc m statePtr sd (ab 0 + 40#64, sd.receiverChains, pa, sa)) => _
  dsimp only []
  refine tr_nil_br rfl ?_
  have hu400 : (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 24 ∗ ptsToUninit (ab 0 + 64#64) 336) =
      ptsToUninit (ab 0) 400 := by
    rw [← AtomSep.sepConj_assoc,
        TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega),
        TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega)]
  exact tr_ret_7 hab _ (by rw [← hu400]; sep_cancel)

private theorem tr_err_b31 (hab : TrHab ab) (pqCap : Nat) (pqBuf : BitVec 64) (hpqBuf : pqBuf ≠ 0#64) :
    (TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
      VecProtoChainOwn m.Block (ab 0 + 40#64) .full sd.receiverChains ∗
      ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap ∗ m.Heap pa sa ∗
      cst3a0 pl ∗ ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 64#64) 336) ⊢
    TR 31 [.int .w64 (BitVec.ofNat 64 pqCap), .int .w64 pqBuf] := by
  prog_enter
  prog_steps_block
  prog_ext_call! (trExt_call_dealloc m statePtr sd (pqBuf, pqCap, pa, sa)) => _
  dsimp only []
  refine tr_nil_br rfl ?_
  exact Entails.trans (by sep_perm) (tr_err_b32 hab)

private theorem tr_err_b34 (r : InvalidSessionReason) (pqCap : Nat) (pqBuf : BitVec 64)
    (payload40 : List (BitVec 8)) (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpl40 : payload40.length = 40) (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full payload40 ∗ ptsToUninit (sretPtr + 56#64) 208 ∗
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
      VecProtoChainOwn m.Block (ab 0 + 40#64) .full sd.receiverChains ∗
      trPqUninit m.Block pqCap pqBuf ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full pqBuf ∗ ptsToUninit (ab 0 + 64#64) 336) ⊢
    TR 34 [.int .w64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0), .int .w64 (BitVec.ofNat 64 pqCap)] := by
  prog_enter
  prog_pure_n 1
  prog_materialize (sretPtr + 56#64); intro b208 hb208
  prog_steps_block
  simp only [ptsTo_encodeLE_w128]
  have hpack : (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0)) ∗
      ptsTo (sretPtr + 16#64) .full payload40 ∗ ptsTo (sretPtr + 56#64) .full b208) ⊢
      TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) := by
    rw [hextr]; refine Entails.trans ?_ (pack_tr_err20 r hsret264 hpl40 hb208)
    rw [← cst16_off120_u128_eq]; sep_perm
  have hu40 : (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full pqBuf) ⊢ |==> ptsToUninit (ab 0) 40 := by
    refine Entails.trans (sepConj_mono_right _ (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    rw [TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega)]; exact Entails.rfl
  prog_branch
  · rename_i hnz
    have hpq_ne : pqCap ≠ 0 := fun h0 => by subst h0; simp at hnz
    dsimp only [trPqUninit]; simp only [hpq_ne, ↓reduceIte]
    sep_rw [hpack]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full pqBuf) ∗ _) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left _ hu40) (bupd_frame_r _ _)) ?_
    exact tr_elim_bupd (by decide +kernel) (Entails.trans (by sep_perm) (tr_err_b31 hab pqCap pqBuf hpqBuf))
  · rename_i hnz
    have hpq_z : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_iff_ne] using hnz)
    subst hpq_z; dsimp only [trPqUninit]; simp only [↓reduceIte, emp_sepConj]
    prog_enter; refine tr_nil_br rfl ?_
    sep_rw [hpack]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full pqBuf) ∗ _) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left _ hu40) (bupd_frame_r _ _)) ?_
    exact tr_elim_bupd (by decide +kernel) (Entails.trans (by sep_perm) (tr_err_b32 hab))

private theorem tr_err_b30 (r : InvalidSessionReason) (pqCap : Nat) (pqBuf w0 w1 w2 : BitVec 64) (tag : Nat)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (htag : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) (hw2_tag : w2 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    (TEC pqCap pqBuf ∗ ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 64#64) 336) ⊢
    TR 30 [.int .w64 w1, .int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 w2,
           .int .w64 (BitVec.ofNat 64 pqCap), .int .w64 pqBuf, .int .w64 w0] := by
  dsimp only [trErrCore, cst3a0]
  prog_enter
  prog_alloca_split (ab 0 + 64#64) into [272, 8, 8, 32, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_materialize (ab 0 + 352#64); intro pad32 hpad32
  simp only [ptsTo_encodeLE_w64]
  have h40 := ptsTo_join_u64_tail (ab 0 + 344#64) (w1 ||| (w0 &&& 255#64)) pad32 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40 ⊢
  sep_rw [h40]; rw [hw2_tag]
  rw [show ab 0 + 344#64 = ab 0 + 336#64 + 8#64 by bv_solve]
  prog_ext_call! (trExt_call_drop_spe m statePtr sd
      (ab 0 + 336#64, tag, leBytes64 (w1 ||| (w0 &&& 255#64)) ++ pad32)) => _r0
  · exact ⟨by bv_solve, tr_ab0_off_bound hab (off := 336) (len := 48) (by omega), htag, hcopy, by simp [hpad32]⟩
  dsimp only []
  prog_alloca_split sretPtr into [16, 8, 8, 24, 208]
  prog_steps_block
  prog_materialize (sretPtr + 32#64); intro b24 hb24
  prog_materialize (sretPtr + 56#64); intro b208 hb208
  rw [tr_progArch_symAddr, show trSymAddr pl 4 = pl.atomAddr cst16_off3a0AtomId from rfl]
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  have hu336 : (ptsToUninit (ab 0 + 64#64) 272 ∗ ptsToUninit (ab 0 + 336#64) 48 ∗ ptsToUninit (ab 0 + 384#64) 16) =
      ptsToUninit (ab 0 + 64#64) 336 := by
    rw [← AtomSep.sepConj_assoc,
        TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega),
        TripleRatchetV1Common.uninit_join_eq (by bv_solve) (by omega)]
  have hpack_err := tr_pack_err20_pair64 (m := m) r (trSymAddr pl 12)
    (BitVec.zeroExtend 64 26#32) b24 b208 hsret264 hb24 hb208
  rw [← hextr] at hpack_err
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_err ⊢
  prog_branch
  · rename_i hz
    have hpq_z : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hpq_z; dsimp only [trPqUninit]; simp only [↓reduceIte, emp_sepConj]
    exact Entails.trans (by sep_rw [hpack_err]; rw [← hu336]; sep_perm) (tr_err_b32 hab)
  · rename_i hz
    have hpq_ne : pqCap ≠ 0 := fun h0 => by subst h0; simp at hz
    dsimp only [trPqUninit]; simp only [hpq_ne, ↓reduceIte]
    exact Entails.trans (by sep_rw [hpack_err]; rw [← hu336]; sep_perm) (tr_err_b31 hab pqCap pqBuf hpqBuf)

private theorem tr_b25_ok (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 pad22r : List (BitVec 8)) (optSc : Option SenderChain)
    (locPk : PublicKey) (remIk : CryptoGames.LibsignalSession.IdentityKey) (lk rk : Fin 32 → BitVec 8)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpad22r : pad22r.length = 22) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hlk_eq : locPk.bytes.toList = List.ofFn lk) (hrk_rem_eq : remIk.publicKey.bytes.toList = List.ofFn rk)
    (hextr : trExtract sd selfSession =
      .ok ⟨⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
            sd.previousCounter, trMaxForwardJumps selfSession⟩, sd.pqRatchetState, ⟨locPk⟩, remIk⟩)
    (hrcWf : ProtoReceiverChainsWf sd.receiverChains)
    (hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc) :
    (TLC rcCap pqCap rcBuf pqBuf rsTail152 ∗
      ptsToUninit (ab 0) 12 ∗
      ptsToU32 (ab 0 + 12#64) .full (BitVec.zeroExtend 32 (lk 6)) ∗
      ptsToU64 (ab 0 + 16#64) .full (w64 lk 15) ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      ptsToU64 (ab 0 + 32#64) .full pqBuf ∗
      ptsToU64 (ab 0 + 216#64) .full (w64 lk 23) ∗
      ptsToU8 (ab 0 + 224#64) .full (lk 31) ∗
      ptsToUninit (ab 0 + 225#64) 7 ∗
      ptsToU32 (ab 0 + 232#64) .full (w32 rk 0) ∗
      AtomSep.ptsToU16 (ab 0 + 236#64) .full (w16 rk 4) ∗
      ptsToUninit (ab 0 + 238#64) 74 ∗
      ptsToU64 (ab 0 + 312#64) .full (w64 rk 22) ∗
      AtomSep.ptsToU16 (ab 0 + 320#64) .full (w16 rk 30) ∗
      ptsToUninit (ab 0 + 322#64) 14 ∗
      ptsToU64 (ab 0 + 336#64) .full (speTagBaseWord + 20#64) ∗
      ptsToU64 (ab 0 + 344#64) .full (trSymAddr pl 8) ∗
      ptsToU64 (ab 0 + 352#64) .full 27#64 ∗
      ptsToU64 (ab 0 + 360#64) .full (w64 rk 22) ∗
      AtomSep.ptsToU16 (ab 0 + 368#64) .full (w16 rk 30) ∗
      ptsTo (ab 0 + 370#64) .full pad22r ∗ ptsToUninit (ab 0 + 392#64) 8) ⊢
    TR 25
      [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64),
       .int .w64 (BitVec.zeroExtend 64 (w16 lk 13)),
       .int .w64 (BitVec.zeroExtend 64 (w32 lk 0)),
       .int .w64 (w64 rk 6), .int .w64 (w64 rk 14),
       .int .w64 (BitVec.ofNat 64 pqCap),
       .int .w64 (BitVec.zeroExtend 64 (lk 7)),
       .int .w64 (BitVec.zeroExtend 64 (lk 8)),
       .int .w64 (BitVec.zeroExtend 64 (w16 lk 4)),
       .int .w64 (BitVec.zeroExtend 64 (w32 lk 9))] := by
  dsimp only [trLiveCore, rs176Bytes]
  prog_enter
  prog_steps_block
  sep_rw [ptsTo_split_n (ab 0 + 370#64) .full 14 pad22r (by omega) (by omega)]
  have hspe := ptsTo_join_spe40 (ab 0 + 344#64) (trSymAddr pl 8) 27#64 (w64 rk 22) (w16 rk 30)
    (pad22r.take 14) (by simp [hpad22r])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspe ⊢
  sep_rw [hspe]
  rw [show ab 0 + 344#64 = ab 0 + 336#64 + 8#64 by bv_solve,
      show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl]
  prog_ext_call! (trExt_call_drop_spe m statePtr sd
      (ab 0 + 336#64, 20, leBytes64 (trSymAddr pl 8) ++ leBytes64 27#64 ++
       leBytes64 (w64 rk 22) ++ leBytes16 (w16 rk 30) ++ pad22r.take 14)) => _r0
  · dsimp only []
    exact ⟨by bv_solve, tr_ab0_off_bound hab (off := 336) (len := 48) (by omega), by omega, by decide, by simp [hpad22r]⟩
  dsimp only []
  prog_alloca_split (ab 0 + 336#64) into [8, 2, 38]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  set rs176 := rs176Bytes sd rcCap rcBuf rsTail152
  have hrs176_len : rs176.length = 176 := by simp [rs176, hrsTail152]
  sep_rw [ptsTo_split_11q (ab 0 + 40#64) .full rs176 hrs176_len]
  prog_alloca_split sretPtr into [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 4, 2, 1, 8, 8, 8, 1, 4, 2, 8, 8, 8, 2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w16, ptsTo_encodeLE_w64]
  have h11q_ab := ptsTo_split_11q (ab 0 + 40#64) .full rs176 hrs176_len
  have h11q_sr := ptsTo_split_11q sretPtr .full rs176 hrs176_len
  simp only [AtomSep.ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] at h11q_ab h11q_sr
  sep_rw [← h11q_ab]; sep_rw [← h11q_sr]
  have hloc7_14 : (BitVec.zeroExtend 64 (lk 7) ||| BitVec.zeroExtend 64 (lk 8) <<< 8 |||
      (BitVec.zeroExtend 64 (w32 lk 9) <<< 16 ||| BitVec.zeroExtend 64 (w16 lk 13) <<< 48)) = w64 lk 7 := by
    dsimp only [w64, w32, w16, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hloc03 : BitVec.truncate 32 (BitVec.zeroExtend 64 (w32 lk 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (w16 lk 4)) |||
        BitVec.zeroExtend 32 (lk 6) <<< 16) <<< 32) = w32 lk 0 := by
    bv_solve
  have hloc45 : BitVec.truncate 16 ((BitVec.zeroExtend 64 (w32 lk 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (w16 lk 4)) |||
        BitVec.zeroExtend 32 (lk 6) <<< 16) <<< 32) >>> 32) = w16 lk 4 := by
    bv_solve
  have hloc6 : BitVec.truncate 8 ((BitVec.zeroExtend 64 (w32 lk 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (w16 lk 4)) |||
        BitVec.zeroExtend 32 (lk 6) <<< 16) <<< 32) >>> 48) = lk 6 := by
    bv_solve
  rw [hloc7_14, hloc03, hloc45, hloc6]
  have hloc_out := ptsTo_split_loc_out (sretPtr + 200#64) .full lk
  have hrem_out := ptsTo_split_rem (sretPtr + 232#64) .full rk
  simp only [AtomSep.ptsToU64, AtomSep.ptsToU32, AtomSep.ptsToU16, AtomSep.ptsToU8,
    BitVec.add_assoc, BitVec.reduceAdd] at hloc_out hrem_out ⊢
  sep_rw [← hloc_out]; sep_rw [← hrem_out]
  rw [← hlk_eq, ← hrk_rem_eq]
  have hpack_res : (ptsTo sretPtr .full rs176 ∗ VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
      ptsTo (sretPtr + 176#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗
      ptsTo (sretPtr + 184#64) .full (leBytes64 pqBuf) ∗
      ptsTo (sretPtr + 192#64) .full (leBytes64 (BitVec.ofNat 64 sd.pqRatchetState.length)) ∗
      PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
      ptsTo (sretPtr + 200#64) .full locPk.bytes.toList ∗
      ptsTo (sretPtr + 232#64) .full remIk.publicKey.bytes.toList) ⊢
      TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) := by
    rw [hextr]; dsimp only [TripleRatchetResultOwn, TripleRatchetOwn, IdentityKeyAt, PublicKeyAt]
    have hpq_pack := vec_open_close (block := m.Block) (sretPtr + 0xb0#64) pqCap pqBuf sd.pqRatchetState ⟨by bv_omega, hpq⟩
    simp only [AtomSep.ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hpq_pack
    rw [pure_eq_emp hsret264, pure_eq_emp (show (sretPtr + 0xc8#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
      pure_eq_emp (show (sretPtr + 0xe8#64).toNat + 32 ≤ 2 ^ 64 by bv_omega), emp_sepConj, emp_sepConj, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (hrsPack sretPtr (by bv_omega) hrcWf))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hpq_pack))
    simp only [BitVec.ofNat, OfNat.ofNat]; sep_perm
  sep_rw [hpack_res]
  prog_enter
  prog_steps_block
  dsimp only [trPost, matchGprList]
  have hab400 := hab.2
  have hdrop14 : (List.drop 14 pad22r).length = 8 := by simp [hpad22r]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', _) pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]
  sep_cancel

private theorem tr_b20_ok (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 pad7 : List (BitVec 8)) (optSc : Option SenderChain) (locPk : PublicKey) (lk : Fin 32 → BitVec 8)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpad7 : pad7.length = 7) (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hrk32 : sd.rootKey.length = 32)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hloc : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩) (hlk_eq : locPk.bytes.toList = List.ofFn lk)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    (TLC rcCap pqCap rcBuf pqBuf rsTail152 ∗ ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 216#64) 120 ∗
      ptsToU8 (ab 0 + 336#64) .full 0#8 ∗ ptsTo (ab 0 + 337#64) .full (List.ofFn lk) ∗
      ptsTo (ab 0 + 369#64) .full pad7 ∗ ptsToUninit (ab 0 + 376#64) 24) ⊢
    TR 20
      [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 312#64),
       .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length), .int .w64 (BitVec.ofNat 64 pqCap),
       .int .w64 pqBuf, .int .w64 statePtr, .int .w64 (BitVec.zeroExtend 64 (lk 8))] := by
  have ⟨hpqLenLe, hpqCap63, hpqBuf, hpqBufBnd⟩ := hpq
  dsimp only [trLiveCore, rs176Bytes]
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have hrem_field : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by rw [hsessAfter]
  sep_rw [sessionStructureOwn_remIk_len_lt (block := m.Block) (statePtr := statePtr) (sd := trSessionAfter sd)]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(trSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun hrem63 => ?_
  prog_enter
  sep_rw [ptsTo_split_loc_in (ab 0 + 337#64) .full lk]
  prog_alloca_split (ab 0) into [12, 4, 8, 8, 8]
  prog_alloca_split (ab 0 + 216#64) into [8, 1, 111]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64]
  have hloc_back := ptsTo_split_loc_in (ab 0 + 337#64) .full lk
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hloc_back
  sep_rw [← hloc_back]
  have hrec64 : (ptsToU8 (ab 0 + 336#64) .full 0#8 ∗ ptsTo (ab 0 + 337#64) .full (List.ofFn lk) ∗
      ptsTo (ab 0 + 369#64) .full pad7 ∗ ptsToUninit (ab 0 + 376#64) 24) ⊢
      |==> ptsToUninit (ab 0 + 336#64) 64 := by
    have hlk32 : (List.ofFn lk).length = 32 := by simp
    tr_reclaim_chain
  refine tr_wpOps_call_bupd (Entails.trans (by sep_perm : _ ⊢
      (ptsToU8 (ab 0 + 336#64) .full 0#8 ∗ ptsTo (ab 0 + 337#64) .full (List.ofFn lk) ∗
       ptsTo (ab 0 + 369#64) .full pad7 ∗ ptsToUninit (ab 0 + 376#64) 24) ∗ _)
      (Entails.trans (sepConj_mono_left _ hrec64) (bupd_frame_r _ _))) ?_
  prog_alloca_split (ab 0 + 336#64) into [56, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_ext_call! (trExt_call_remik m statePtr sd (ab 0 + 336#64)) => _
  · exact ⟨by bv_solve, rfl, tr_ab0_336_align8 hab, tr_ab0_off_bound hab (off := 336) (len := 56) (by omega), hrem63⟩
  rw [hrem_field]
  have hrs_split := tr_hrs_split (ab 0 + 40#64) rcCap rcBuf sd.receiverChains.length rsTail152 hrsTail152
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrs_split
  have herr_rem : ∀ (pl40 : List (BitVec 8)), pl40.length = 40 →
      trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) →
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full pl40 ∗ ptsToUninit (sretPtr + 56#64) 208 ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
        PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst3a0 pl ∗
        ptsToUninit (ab 0) 32 ∗ ptsToU64 (ab 0 + 32#64) .full pqBuf ∗ ptsToUninit (ab 0 + 64#64) 336) ⊢
      TR 34 [.int .w64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0), .int .w64 (BitVec.ofNat 64 pqCap)] :=
    fun pl40 hpl40 hextr => by
      refine Entails.trans (by sep_perm : _ ⊢ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ _) ?_
      refine Entails.trans (Entails.trans (sepConj_mono_left _
        (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd)) (bupd_frame_r _ _)) ?_
      refine tr_b34_bupd ?_
      sep_rw [vecProtoChainOwn_of_bytes m.Block (ab 0 + 40#64) rcCap rcBuf sd.receiverChains
        (tr_ab0_off_bound hab (off := 40) (len := 24) (by omega))]
      exact Entails.trans (by dsimp only [trPqUninit]; sep_perm)
        (tr_err_b34 .missingRemoteIdentity pqCap pqBuf pl40 hab hsret264 hpl40 hpqCap63 hpqBuf hextr)
  cases hrem_dec : protoRemoteIkDecode sd.remoteIdentityPublic with
  | error eRem =>
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) := by
      unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
    dsimp only [RemoteIkExactResultOwn, cst3a0]
    rw [AtomSep.sepConj_assoc]
    refine tr_ex_elim fun pad7r => tr_ex_elim fun tail32r => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7r, htail32r⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    prog_enter
    prog_alloca_split sretPtr into [16, 8, 8, 24, 208]
    prog_steps_block
    prog_materialize (sretPtr + 32#64); intro b24 hb24
    rw [tr_progArch_symAddr, show trSymAddr pl 4 = pl.atomAddr cst16_off3a0AtomId from rfl]
    prog_steps_block
    simp only [ptsTo_encodeLE_w64]
    sep_rw [hrs_split]
    have h40o := ptsTo_join_pair64_pad24 (sretPtr + 16#64)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) 27#64 b24 hb24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40o
    sep_rw [h40o]
    have hrec_lo : (ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full (BitVec.zeroExtend 32 (lk 6)) ∗
        ptsToU64 (ab 0 + 16#64) .full (w64 lk 15) ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) ⊢
        |==> ptsToUninit (ab 0) 32 := by
      tr_reclaim_chain
    have hrec_hi : (ptsTo (ab 0 + 64#64) .full rsTail152 ∗ ptsToU64 (ab 0 + 216#64) .full (w64 lk 23) ∗
        ptsToU8 (ab 0 + 224#64) .full (lk 31) ∗ ptsToUninit (ab 0 + 225#64) 111 ∗
        ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 337#64) .full pad7r ∗
        ptsToU64 (ab 0 + 344#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
        ptsToU64 (ab 0 + 352#64) .full 27#64 ∗ ptsTo (ab 0 + 360#64) .full tail32r ∗
        ptsToUninit (ab 0 + 392#64) 8) ⊢ |==> ptsToUninit (ab 0 + 64#64) 336 := by
      tr_reclaim_chain
    refine tr_bupd_left hrec_lo (by sep_perm) (tr_b34_bupd ?_)
    refine tr_bupd_left hrec_hi (by sep_perm) (tr_b34_bupd ?_)
    exact Entails.trans (by dsimp only [cst3a0]; sep_perm)
      (herr_rem (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64 ++ b24)
        (by simp [hb24]) hextr)
  | ok optRem =>
    cases optRem with
    | none =>
      have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) := by
        unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
      dsimp only [RemoteIkExactResultOwn, cst3a0]
      rw [AtomSep.sepConj_assoc]
      refine tr_ex_elim fun pad54 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad54⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      prog_enter
      rcases list_eq_ofFn_32 (show (pad54.take 32).length = 32 by simp [hpad54]) with ⟨t32, ht32⟩
      sep_rw [show ptsTo (ab 0 + 338#64) .full pad54 =
        (ptsTo (ab 0 + 338#64) .full (List.ofFn t32) ∗ ptsTo (ab 0 + 370#64) .full (pad54.drop 32)) by
        rw [ptsTo_split_n _ .full 32 pad54 (by omega) (by omega), ht32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      sep_rw [ptsTo_split_rem (ab 0 + 338#64) .full t32]
      prog_alloca_split (ab 0 + 225#64) into [7, 4, 2, 26, 4, 2, 18, 4, 20, 8, 2, 14]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      have h336 := tr_join_u8_u8_u32_u16 (ab 0 + 336#64) 0#8 0#8 (w32 t32 0) (w16 t32 4)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h336
      sep_rw [h336]
      rw [tr_progArch_symAddr]
      prog_steps_block
      simp only [ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64]
      rw [show (9223372036854775816#64 : BitVec 64) + 12#64 = speTagBaseWord + 20#64 by decide]
      prog_enter
      set b24_src := leBytes64 (trSymAddr pl 8) ++ leBytes64 27#64 ++ leBytes64 (w64 t32 22)
      have h344 := ptsTo_join_u64_3 (ab 0 + 344#64) (trSymAddr pl 8) 27#64 (w64 t32 22)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h344 ⊢
      sep_rw [h344]
      sep_rw [ptsTo_reslice_b24 (ab 0 + 344#64) b24_src (by simp [b24_src])]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_alloca_split sretPtr into [16, 4, 2, 8, 8, 18, 208]
      prog_steps_block
      prog_materialize (sretPtr + 38#64); intro b18 hb18
      rw [tr_progArch_symAddr, show trSymAddr pl 4 = pl.atomAddr cst16_off3a0AtomId from rfl]
      prog_steps_block
      simp only [ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64]
      sep_rw [hrs_split]
      let pl40 := leBytes32 (word32OfBytesLE (b24_src.take 4) 0) ++
        leBytes16 (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ++
        leBytes64 (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ++
        leBytes64 (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ++ b18
      have hpl40 := ptsTo_join_b36_pl40 (sretPtr + 16#64)
        (word32OfBytesLE (b24_src.take 4) 0) (word16OfBytesLE ((b24_src.drop 4).take 2) 0)
        (word64OfBytesLE ((b24_src.drop 6).take 8) 0) (word64OfBytesLE ((b24_src.drop 14).take 8) 0) b18 hb18
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpl40
      sep_rw [hpl40]
      have hdrop32_len : (pad54.drop 32).length = 22 := by simp [hpad54]
      have hb24_drop22 : (b24_src.drop 22).length = 2 := by simp [b24_src]
      have hrec_lo : (ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full (BitVec.zeroExtend 32 (lk 6)) ∗
          ptsToU64 (ab 0 + 16#64) .full (w64 lk 15) ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) ⊢
          |==> ptsToUninit (ab 0) 32 := by
        tr_reclaim_chain
      have hrec_hi : (ptsTo (ab 0 + 64#64) .full rsTail152 ∗ ptsToU64 (ab 0 + 216#64) .full (w64 lk 23) ∗
          ptsToU8 (ab 0 + 224#64) .full (lk 31) ∗ ptsToUninit (ab 0 + 225#64) 7 ∗
          ptsToU32 (ab 0 + 232#64) .full (w32 t32 0) ∗ AtomSep.ptsToU16 (ab 0 + 236#64) .full (w16 t32 4) ∗
          ptsToUninit (ab 0 + 238#64) 26 ∗ ptsToU32 (ab 0 + 264#64) .full (word32OfBytesLE (b24_src.take 4) 0) ∗
          AtomSep.ptsToU16 (ab 0 + 268#64) .full (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ∗
          ptsToUninit (ab 0 + 270#64) 18 ∗ ptsToU32 (ab 0 + 288#64) .full (word32OfBytesLE (b24_src.take 4) 0) ∗
          ptsToUninit (ab 0 + 292#64) 20 ∗ ptsToU64 (ab 0 + 312#64) .full (w64 t32 22) ∗
          AtomSep.ptsToU16 (ab 0 + 320#64) .full (w16 t32 30) ∗ ptsToUninit (ab 0 + 322#64) 14 ∗
          ptsToU64 (ab 0 + 336#64) .full (speTagBaseWord + 20#64) ∗
          ptsToU32 (ab 0 + 344#64) .full (word32OfBytesLE (b24_src.take 4) 0) ∗
          AtomSep.ptsToU16 (ab 0 + 348#64) .full (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ∗
          ptsToU64 (ab 0 + 350#64) .full (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ∗
          ptsToU64 (ab 0 + 358#64) .full (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ∗
          ptsTo (ab 0 + 366#64) .full (b24_src.drop 22) ∗ AtomSep.ptsToU16 (ab 0 + 368#64) .full (w16 t32 30) ∗
          ptsTo (ab 0 + 370#64) .full (pad54.drop 32) ∗ ptsToUninit (ab 0 + 392#64) 8) ⊢
          |==> ptsToUninit (ab 0 + 64#64) 336 := by
        tr_reclaim_chain
      refine tr_bupd_left hrec_lo (by sep_perm) (tr_b34_bupd ?_)
      refine tr_bupd_left hrec_hi (by sep_perm) (tr_b34_bupd ?_)
      exact Entails.trans (by dsimp only [cst3a0]; sep_perm)
        (herr_rem pl40 (by simp [pl40, hb18]) hextr)
    | some remIk =>
      have hextr : trExtract sd selfSession =
          .ok ⟨⟨bytesToKey32 sd.rootKey, optSc, sd.receiverChains.filterMap protoReceiverChainDecode?,
                sd.previousCounter, trMaxForwardJumps selfSession⟩, sd.pqRatchetState, ⟨locPk⟩, remIk⟩ := by
        unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
      have hrcWf : ProtoReceiverChainsWf sd.receiverChains := hrcs ⟨_, hextr⟩
      rcases list_eq_ofFn_32 (show remIk.publicKey.bytes.toList.length = 32 by simp) with ⟨rk, hrk_rem_eq⟩
      dsimp only [RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
      rw [AtomSep.sepConj_assoc]
      refine tr_ex_elim fun pad22r => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad22r⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜(ab 0 + 336#64 + 2#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 336#64 + 2#64) .full remIk.publicKey.bytes.toList) ∗ _) ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      prog_enter
      sep_rw [show ptsTo (ab 0 + 338#64) .full remIk.publicKey.bytes.toList =
        ptsTo (ab 0 + 338#64) .full (List.ofFn rk) by rw [hrk_rem_eq]]
      sep_rw [ptsTo_split_rem (ab 0 + 338#64) .full rk]
      prog_alloca_split (ab 0 + 225#64) into [7, 4, 2, 74, 8, 2, 14]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      have h336 := tr_join_u8_u8_u32_u16 (ab 0 + 336#64) 0#8 1#8 (w32 rk 0) (w16 rk 4)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h336
      sep_rw [h336]
      rw [tr_progArch_symAddr]
      prog_steps_block
      simp only [ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64]
      rw [show (9223372036854775816#64 : BitVec 64) + 12#64 = speTagBaseWord + 20#64 by decide]
      exact Entails.trans (by dsimp only [trLiveCore, rs176Bytes]; sep_cancel)
        (tr_b25_ok rcCap pqCap rcBuf pqBuf rsTail152 pad22r optSc locPk remIk lk rk hab hsret264 hrsTail152
          hpad22r hpq hlk_eq hrk_rem_eq hextr hrcWf hrsPack)

private theorem tr_b11_ok (rcCap pqCap : Nat) (rcBuf pqBuf locBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) (optSc : Option SenderChain) (R_sess : SepProp)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState) (hrk32 : sd.rootKey.length = 32)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains)
    (hloc_len63 : sd.localIdentityPublic.length < 2 ^ 63) (hloc_bnd : locBuf.toNat + sd.localIdentityPublic.length ≤ 2 ^ 64)
    (hclose_sess : (ptsTo locBuf .full sd.localIdentityPublic ∗ R_sess) ⊢
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd)) :
    (ptsToUninit sretPtr 264 ∗ ptsTo locBuf .full sd.localIdentityPublic ∗ R_sess ∗
      ptsTo (ab 0 + 40#64) .full (rs176Bytes sd rcCap rcBuf rsTail152) ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
      PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 216#64) 184) ⊢
    TR 11
      [.int .w64 (ab 0 + 336#64), .int .w64 locBuf, .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
       .int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 312#64),
       .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length), .int .w64 (BitVec.ofNat 64 pqCap),
       .int .w64 pqBuf, .int .w64 statePtr] := by
  have ⟨hpqLenLe, hpqCap63, hpqBuf, hpqBufBnd⟩ := hpq
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  prog_enter
  prog_alloca_split (ab 0 + 216#64) into [120, 40, 24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_ext_call! (trExt_call_tryFrom m statePtr sd (ab 0 + 336#64, locBuf, .full, sd.localIdentityPublic)) => _
  · dsimp only []
    exact ⟨rfl, rfl, rfl, hloc_len63, tr_ab0_off_bound hab (off := 336) (len := 40) (by omega), hloc_bnd⟩
  dsimp only []
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo locBuf .full sd.localIdentityPublic ∗ R_sess) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hclose_sess) ?_
  have hrs_split := tr_hrs_split (ab 0 + 40#64) rcCap rcBuf sd.receiverChains.length rsTail152 hrsTail152
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrs_split
  have herr30 : ∀ (w0 w1 w2 : BitVec 64) (tag : Nat),
      tag ≤ 27 → isSpeCopyTag tag = true → w2 = speTagBaseWord + BitVec.ofNat 64 tag →
      trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) →
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
        PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ m.Heap pa sa ∗ cst3a0 pl ∗
        ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 64#64) 336) ⊢
      TR 30 [.int .w64 w1, .int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 w2,
             .int .w64 (BitVec.ofNat 64 pqCap), .int .w64 pqBuf, .int .w64 w0] :=
    fun w0 w1 w2 tag htag hcopy hw2 hextr => by
      refine Entails.trans (by sep_perm : _ ⊢ PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗ _) ?_
      refine Entails.trans (Entails.trans (sepConj_mono_left _
        (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd)) (bupd_frame_r _ _)) ?_
      refine tr_elim_bupd (by decide +kernel) ?_
      sep_rw [vecProtoChainOwn_of_bytes m.Block (ab 0 + 40#64) rcCap rcBuf sd.receiverChains
        (tr_ab0_off_bound hab (off := 40) (len := 24) (by omega))]
      exact Entails.trans (by dsimp only [trErrCore, trPqUninit]; sep_perm)
        (tr_err_b30 .missingSenderChain pqCap pqBuf w0 w1 w2 tag hab hsret264 hpqCap63 hpqBuf htag hcopy hw2 hextr)
  cases hloc_dec : PublicKey.deserialize sd.localIdentityPublic with
  | ok locPk =>
    have hloc : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩ := by
      unfold decodeIdentityKey; rw [hloc_dec]; rfl
    rcases list_eq_ofFn_32 (show locPk.bytes.toList.length = 32 by simp) with ⟨lk, hlk_eq⟩
    dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ pad7 : List (BitVec 8), ⌜(ab 0 + 336#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        ptsToU8 (ab 0 + 336#64) .full 0#8 ∗
        (⌜(ab 0 + 336#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 336#64 + 1#64) .full locPk.bytes.toList) ∗
        ptsTo (ab 0 + 336#64 + 33#64) .full pad7) ∗ _) ?_
    refine tr_ex_elim fun pad7 => ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0 + 336#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 336#64 + 1#64) .full locPk.bytes.toList) ∗ _) ?_
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [show ptsTo (ab 0 + 337#64) .full locPk.bytes.toList = ptsTo (ab 0 + 337#64) .full (List.ofFn lk) by
      rw [hlk_eq]]
    sep_rw [ptsTo_split_loc_in (ab 0 + 337#64) .full lk]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    have hloc_back := ptsTo_split_loc_in (ab 0 + 337#64) .full lk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hloc_back
    sep_rw [← hloc_back]
    exact Entails.trans (by dsimp only [trLiveCore]; sep_perm)
      (tr_b20_ok rcCap pqCap rcBuf pqBuf rsTail152 pad7 optSc locPk lk hab hsret264 hrsTail152 hpad7
        hpq hrk32 hoptSc hloc hlk_eq hsessAfter hrsPack hrcs)
  | error eLoc =>
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error eLoc := by
        unfold decodeIdentityKey; rw [hloc_dec]; rfl
      unfold trExtract; simp [hrk_beq, hoptSc, hloc_err]
    cases eLoc with
    | noKeyTypeIdentifier =>
      dsimp only [CurvePubKeyResultOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pad7 : List (BitVec 8), ∃ₛ tail24 : List (BitVec 8),
          ⌜(ab 0 + 336#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
          ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 336#64 + 1#64) .full pad7 ∗
          ptsToU64 (ab 0 + 336#64 + 8#64) .full 0#64 ∗ ptsTo (ab 0 + 336#64 + 16#64) .full tail24) ∗ _) ?_
      refine tr_ex_elim fun pad7 => tr_ex_elim fun tail24 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7, htail24⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h0_split : ptsToU64 (ab 0 + 344#64) .full 0#64 =
          (ptsToU8 (ab 0 + 344#64) .full 0#8 ∗ ptsToU8 (ab 0 + 345#64) .full 0#8 ∗
            ptsTo (ab 0 + 346#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        change ptsTo (ab 0 + 344#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] = _
        rw [ptsTo_cons_eq _ _ _ _ (by decide), ptsTo_cons_eq _ _ _ _ (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [h0_split]
      prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
      sep_rw [hrs_split]
      have h6len : ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 6 := rfl
      have hrec : (ptsTo (ab 0 + 64#64) .full rsTail152 ∗ ptsToUninit (ab 0 + 216#64) 120 ∗
          ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 337#64) .full pad7 ∗
          ptsToU8 (ab 0 + 344#64) .full 0#8 ∗ ptsToU8 (ab 0 + 345#64) .full 0#8 ∗
          ptsTo (ab 0 + 346#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (ab 0 + 352#64) .full tail24 ∗ ptsToUninit (ab 0 + 376#64) 24) ⊢
          |==> ptsToUninit (ab 0 + 64#64) 336 := by
        tr_reclaim_chain
      refine tr_bupd_left hrec (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
      exact Entails.trans (by sep_perm)
        (herr30 0#64 0#64 (0#64 ||| 9223372036854775815#64) 7 (by omega) (by decide) (by decide) hextr)
    | badKeyType bt =>
      dsimp only [CurvePubKeyResultOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pad7 : List (BitVec 8), ∃ₛ tail30 : List (BitVec 8),
          ⌜(ab 0 + 336#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
          ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 336#64 + 1#64) .full pad7 ∗
          ptsTo (ab 0 + 336#64 + 8#64) .full [1#8, bt] ∗ ptsTo (ab 0 + 336#64 + 10#64) .full tail30) ∗ _) ?_
      refine tr_ex_elim fun pad7 => tr_ex_elim fun tail30 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7, htail30⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [ptsTo_cons_eq (ab 0 + 344#64) .full 1#8 [bt] (by simp)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hbt_u8 : ptsTo (ab 0 + 345#64) .full [bt] = ptsToU8 (ab 0 + 345#64) .full bt := rfl
      sep_rw [hbt_u8]
      prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
      sep_rw [hrs_split]
      have hrec : (ptsTo (ab 0 + 64#64) .full rsTail152 ∗ ptsToUninit (ab 0 + 216#64) 120 ∗
          ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 337#64) .full pad7 ∗
          ptsToU8 (ab 0 + 344#64) .full 1#8 ∗ ptsToU8 (ab 0 + 345#64) .full bt ∗
          ptsTo (ab 0 + 346#64) .full tail30 ∗ ptsToUninit (ab 0 + 376#64) 24) ⊢
          |==> ptsToUninit (ab 0 + 64#64) 336 := by
        tr_reclaim_chain
      refine tr_bupd_left hrec (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
      exact Entails.trans (by sep_perm)
        (herr30 (BitVec.zeroExtend 64 bt) 0#64 9223372036854775816#64 8 (by omega) (by decide) (by decide) hextr)
    | badKeyLength n =>
      dsimp only [CurvePubKeyResultOwn]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pad7 : List (BitVec 8), ∃ₛ tail16 : List (BitVec 8),
          ⌜(ab 0 + 336#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
          ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 336#64 + 1#64) .full pad7 ∗
          ptsToU64 (ab 0 + 336#64 + 8#64) .full 2#64 ∗ ptsToU64 (ab 0 + 336#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (ab 0 + 336#64 + 24#64) .full tail16) ∗ _) ?_
      refine tr_ex_elim fun pad7 => tr_ex_elim fun tail16 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7, htail16⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h2_split : ptsToU64 (ab 0 + 344#64) .full 2#64 =
          (ptsToU8 (ab 0 + 344#64) .full 2#8 ∗ ptsToU8 (ab 0 + 345#64) .full 0#8 ∗
            ptsTo (ab 0 + 346#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
        change ptsTo (ab 0 + 344#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] = _
        rw [ptsTo_cons_eq _ _ _ _ (by decide), ptsTo_cons_eq _ _ _ _ (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [h2_split]
      prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
      sep_rw [hrs_split]
      have h6len : ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 6 := rfl
      have hrec : (ptsTo (ab 0 + 64#64) .full rsTail152 ∗ ptsToUninit (ab 0 + 216#64) 120 ∗
          ptsToU8 (ab 0 + 336#64) .full 1#8 ∗ ptsTo (ab 0 + 337#64) .full pad7 ∗
          ptsToU8 (ab 0 + 344#64) .full 2#8 ∗ ptsToU8 (ab 0 + 345#64) .full 0#8 ∗
          ptsTo (ab 0 + 346#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (ab 0 + 360#64) .full tail16 ∗ ptsToUninit (ab 0 + 376#64) 24) ⊢
          |==> ptsToUninit (ab 0 + 64#64) 336 := by
        tr_reclaim_chain
      refine tr_bupd_left hrec (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
      exact Entails.trans (by sep_perm)
        (herr30 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n &&& 18446744073709551360#64)
          9223372036854775817#64 9 (by omega) (by decide) (by decide) hextr)
    | _ =>
      dsimp only [CurvePubKeyResultOwn]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (AtomSep.pure_sepConj_elim_left False.elim)

private abbrev trScBytes104 (v0 scFlag v4 v5 : BitVec 64) (v9 : BitVec 128)
    (v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 : BitVec 64)
    (u296 : BitVec 8) (u304 : BitVec 32) (u308 : BitVec 16) : List (BitVec 8) :=
  leBytes64 scFlag ++ leBytes64 v4 ++ leBytes64 v5 ++ leBytes64 u4 ++ leBytes32 (v0.truncate 32) ++
  [u5.truncate 8] ++ leBytes32 u304 ++ leBytes16 u308 ++ leBytes64 v10 ++ leBytes128 v9 ++
  [v13.truncate 8] ++ leBytes32 (u2.truncate 32) ++ leBytes64 u3 ++ leBytes16 (u1.truncate 16) ++
  [(u1.truncate 32 >>> 16#32).truncate 8] ++ leBytes32 (v12.truncate 32) ++
  [(v12 >>> 32#64).truncate 8] ++ leBytes16 (u0.truncate 16) ++
  [(u0.truncate 32 >>> 16#32).truncate 8] ++ leBytes64 u288 ++ [u296] ++
  leBytes32 (v11.truncate 32)

private theorem tr_join_sc104 (p : BitVec 64) (v0 scFlag v4 v5 : BitVec 64) (v9 : BitVec 128)
    (v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 : BitVec 64)
    (u296 : BitVec 8) (u304 : BitVec 32) (u308 : BitVec 16) :
    (ptsToU64 p .full scFlag ∗ ptsToU64 (p + 8#64) .full v4 ∗ ptsToU64 (p + 16#64) .full v5 ∗
      ptsToU64 (p + 24#64) .full u4 ∗ ptsToU32 (p + 32#64) .full (v0.truncate 32) ∗
      ptsToU8 (p + 36#64) .full (u5.truncate 8) ∗ ptsToU32 (p + 37#64) .full u304 ∗
      AtomSep.ptsToU16 (p + 41#64) .full u308 ∗ ptsToU64 (p + 43#64) .full v10 ∗
      ptsTo (p + 51#64) .full (leBytes128 v9) ∗ ptsToU8 (p + 67#64) .full (v13.truncate 8) ∗
      ptsToU32 (p + 68#64) .full (u2.truncate 32) ∗ ptsToU64 (p + 72#64) .full u3 ∗
      AtomSep.ptsToU16 (p + 80#64) .full (u1.truncate 16) ∗
      ptsToU8 (p + 82#64) .full ((u1.truncate 32 >>> 16#32).truncate 8) ∗
      ptsToU32 (p + 83#64) .full (v12.truncate 32) ∗
      ptsToU8 (p + 87#64) .full ((v12 >>> 32#64).truncate 8) ∗
      AtomSep.ptsToU16 (p + 88#64) .full (u0.truncate 16) ∗
      ptsToU8 (p + 90#64) .full ((u0.truncate 32 >>> 16#32).truncate 8) ∗
      ptsToU64 (p + 91#64) .full u288 ∗ ptsToU8 (p + 99#64) .full u296 ∗
      ptsToU32 (p + 100#64) .full (v11.truncate 32)) =
    ptsTo p .full (trScBytes104 v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308) := by
  dsimp only [trScBytes104, ptsToU8, AtomSep.ptsToU16, ptsToU32, ptsToU64]
  simp only [← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)]; simp only [List.append_assoc])

private theorem tr_b10_ok (rcCap pqCap locCap : Nat) (rcBuf pqBuf locBuf : BitVec 64)
    (rk : Fin 32 → BitVec 8)
    (v0 scFlag v4 v5 : BitVec 64) (v9 : BitVec 128) (v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 : BitVec 64)
    (u288 : BitVec 64) (u296 : BitVec 8) (u304 : BitVec 32) (u308 : BitVec 16)
    (optSc : Option SenderChain)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hpq : PqVecOk pqCap pqBuf sd.pqRatchetState)
    (hlocHdr : statePtr.toNat + 24 ≤ 2 ^ 64) (hloc : PqVecOk locCap locBuf sd.localIdentityPublic)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains)
    (hScPack : ∀ p : BitVec 64, p.toNat + 104 ≤ 2 ^ 64 →
      ptsTo p .full (trScBytes104 v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308) ⊢
        OptSenderChainAt p .full optSc) :
    (ptsToUninit sretPtr 264 ∗ ptsTo locBuf .full sd.localIdentityPublic ∗
      (if locCap = 0 then emp else
        ptsToUninit (locBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (locCap - sd.localIdentityPublic.length) ∗
        m.Block locBuf locCap) ∗
      ptsToU64 statePtr .full (BitVec.ofNat 64 locCap) ∗ ptsToU64 (statePtr + 8#64) .full locBuf ∗
      ptsToU64 (statePtr + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      ptsToU64 (statePtr + 120#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (statePtr + 128#64) .full pqBuf ∗
      ptsToU64 (statePtr + 136#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      PqTail m.Block pqCap pqBuf sd.pqRatchetState ∗
      ptsToU32 (statePtr + 332#64) .full sd.previousCounter ∗ TrB9Rest m.Block statePtr sd ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 200 ∗
      ptsToU64 (ab 0 + 240#64) .full (w64 rk 23) ∗ ptsToU8 (ab 0 + 248#64) .full (rk 31) ∗
      ptsToUninit (ab 0 + 249#64) 7 ∗
      ptsTo (ab 0 + 256#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗ ptsToUninit (ab 0 + 263#64) 1 ∗
      ptsToU64 (ab 0 + 264#64) .full (w64 rk 23) ∗ ptsToU8 (ab 0 + 272#64) .full (rk 31) ∗
      ptsToUninit (ab 0 + 273#64) 7 ∗
      ptsTo (ab 0 + 280#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
      ptsToU64 (ab 0 + 288#64) .full u288 ∗ ptsToU8 (ab 0 + 296#64) .full u296 ∗
      ptsToUninit (ab 0 + 297#64) 7 ∗ ptsToU32 (ab 0 + 304#64) .full u304 ∗
      AtomSep.ptsToU16 (ab 0 + 308#64) .full u308 ∗ ptsToUninit (ab 0 + 310#64) 26 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToUninit (ab 0 + 360#64) 40) ⊢
    TR 10
      [.int .w64 v0, .int .w64 statePtr, .int .w64 selfSessWord, .int .w64 scFlag,
       .int .w64 v4, .int .w64 v5, .int .w64 sretPtr, .int .w64 (ab 0 + 400#64),
       .int .w64 (ab 0 + 312#64), .v128 v9, .int .w64 rcBuf,
       .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
       .int .w64 v10, .int .w64 v11, .int .w64 v12, .int .w64 v13,
       .int .w64 (ab 0 + 40#64), .int .w64 (w64 rk 15), .int .w64 (w64 rk 7),
       .int .w64 u0, .int .w64 u1, .int .w64 u2, .int .w64 u3, .int .w64 u4, .int .w64 u5,
       .int .w64 (BitVec.zeroExtend 64 sd.previousCounter), .int .w64 (BitVec.ofNat 64 rcCap)] := by
  prog_enter
  prog_pure_n 2
  sep_rw [ptsTo_split_7b_lo (ab 0 + 256#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  prog_alloca_split (ab 0 + 40#64) into [56, 4, 68, 7, 37, 4, 24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 168#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_materialize (ab 0 + 172#64); intro b3_172 hb3_172
  prog_materialize (ab 0 + 212#64); intro pad4 hpad4
  prog_steps_block
  have h256_lo := ptsTo_split_7b_lo (ab 0 + 256#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h256_lo
  sep_rw [← h256_lo]
  sep_rw [ptsTo_split_7b_hi (ab 0 + 256#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w32]
  have hr168 := tr_reslice_7b_write (ab 0 + 168#64) (rk 0) (rk 1) (rk 2) (rk 3) b3_172 hb3_172
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr168
  sep_rw [hr168]
  prog_steps_block
  have h240_sp := tr_u64_split_4_2_2 (ab 0 + 240#64) (w64 rk 23)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h240_sp
  sep_rw [h240_sp]
  prog_alloca_split (ab 0 + 40#64) into [8, 8, 8, 8, 8, 8, 8]
  prog_alloca_split (ab 0 + 100#64) into [1, 4, 2, 8, 16, 1, 4, 8, 2, 1, 4, 1, 2, 1, 8, 1, 4]
  prog_alloca_split (ab 0 + 175#64) into [8, 8, 8, 1, 8, 4]
  prog_alloca_split (ab 0 + 310#64) into [2, 8, 1, 15]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  have hpq_pair := AtomSep.ptsTo_pair64_split (statePtr + 120#64) .full (BitVec.ofNat 64 pqCap) pqBuf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_pair
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (statePtr + 120#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (statePtr + 128#64) .full pqBuf) ∗ _) ?_
  rw [← hpq_pair]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w16, ptsTo_encodeLE_w32, ptsTo_encodeLE_w64, ptsTo_encodeLE_w128]
  rw [tr_select_maxForwardJumps selfSessWord selfSession hself]
  let sc104 := trScBytes104 v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308
  have hsc104_len : sc104.length = 104 := by simp [sc104]
  let rsTail152 := sc104 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
    leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4
  have hrsTail152 : rsTail152.length = 152 := by simp [rsTail152, hsc104_len, hpad4]
  have hpq_emp : (ptsTo (statePtr + 120#64) .full (leBytes128 18446744073709551616#128) ∗
      ptsToU64 (statePtr + 136#64) .full 0#64) ⊢ RustVecU8Own m.Block (statePtr + 0x78#64) .full [] := by
    rw [show leBytes128 18446744073709551616#128 = leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 1#32) by decide]
    rw [AtomSep.ptsTo_pair64_split]
    exact Entails.trans (by sep_perm) (tr_pq_empty_pack statePtr hsd344)
  have h168_hi := ptsTo_split_7b_hi (ab 0 + 168#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
  dsimp only [ptsToU32] at h168_hi
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h168_hi
  have hrk_join : (ptsTo (ab 0 + 168#64) .full [rk 0, rk 1, rk 2] ∗
      ptsTo (ab 0 + 171#64) .full (leBytes32 (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0)) ∗
      ptsToU64 (ab 0 + 175#64) .full (w64 rk 7) ∗ ptsToU64 (ab 0 + 183#64) .full (w64 rk 15) ∗
      ptsTo (ab 0 + 191#64) .full (leBytes64 (w64 rk 23)) ∗ ptsToU8 (ab 0 + 199#64) .full (rk 31)) =
      ptsTo (ab 0 + 168#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) := by
    rw [← AtomSep.sepConj_assoc, ← h168_hi]
    have hsp := ptsTo_split_rk (ab 0 + 168#64) .full rk
    dsimp only [b7] at hsp
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
    rw [keyToBytes32_bytesToKey32 hrk32, hrk_eq, hsp]
    rfl
  have hsc_join := tr_join_sc104 (ab 0 + 64#64) v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_join
  have hrs176_join : (ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 40#64 + 8#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 40#64 + 16#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsTo (ab 0 + 40#64 + 24#64) .full sc104 ∗
      ptsTo (ab 0 + 40#64 + 128#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
      ptsToU64 (ab 0 + 40#64 + 160#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
      ptsToU32 (ab 0 + 40#64 + 168#64) .full sd.previousCounter ∗ ptsTo (ab 0 + 40#64 + 172#64) .full pad4) =
      ptsTo (ab 0 + 40#64) .full (rs176Bytes sd rcCap rcBuf rsTail152) := by
    dsimp only [rs176Bytes, rsTail152, ptsToU32, ptsToU64]
    simp only [← AtomSep.sepConj_assoc]
    repeat' (rw [ptsTo_join_step (by simp [hsc104_len]) (by simp [hsc104_len, hpad4])]; simp only [List.append_assoc])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrs176_join
  have h246_2 : (List.drop 6 (leBytes64 (w64 rk 23))).length = 2 := by simp
  have h256_3 : ([rk 0, rk 1, rk 2] : List (BitVec 8)).length = 3 := rfl
  have h280_7 : ([rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] : List (BitVec 8)).length = 7 := rfl
  have hrec184 : (ptsToUninit (ab 0 + 216#64) 24 ∗ ptsTo (ab 0 + 240#64) .full (leBytes32 u304) ∗
      ptsTo (ab 0 + 244#64) .full (leBytes16 u308) ∗
      ptsTo (ab 0 + 246#64) .full (List.drop 6 (leBytes64 (w64 rk 23))) ∗
      ptsToU8 (ab 0 + 248#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 249#64) 7 ∗
      ptsTo (ab 0 + 256#64) .full [rk 0, rk 1, rk 2] ∗
      ptsToU32 (ab 0 + 259#64) .full (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0) ∗
      ptsToUninit (ab 0 + 263#64) 1 ∗ ptsTo (ab 0 + 264#64) .full (leBytes64 (w64 rk 23)) ∗
      ptsTo (ab 0 + 272#64) .full [rk 31] ∗ ptsToUninit (ab 0 + 273#64) 7 ∗
      ptsTo (ab 0 + 280#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
      ptsToUninit (ab 0 + 287#64) 1 ∗ ptsToU64 (ab 0 + 288#64) .full u288 ∗
      ptsToU8 (ab 0 + 296#64) .full u296 ∗ ptsToUninit (ab 0 + 297#64) 7 ∗
      ptsToU32 (ab 0 + 304#64) .full u304 ∗ AtomSep.ptsToU16 (ab 0 + 308#64) .full u308 ∗
      ptsToUninit (ab 0 + 310#64) 2 ∗ ptsTo (ab 0 + 312#64) .full (leBytes64 u288) ∗
      ptsTo (ab 0 + 320#64) .full [u296] ∗ ptsToUninit (ab 0 + 321#64) 15 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToUninit (ab 0 + 360#64) 40) ⊢ |==> ptsToUninit (ab 0 + 216#64) 184 := by
    change (ptsToUninit _ 24 ∗ ptsToU32 _ .full u304 ∗ AtomSep.ptsToU16 _ .full u308 ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗
      ptsToU64 _ .full _ ∗ ptsToU8 _ .full _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗
      ptsToU64 _ .full _ ∗ ptsToU8 _ .full _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ⊢ _
    tr_reclaim_chain
  have hpack_all : (ptsTo (ab 0 + 168#64) .full [rk 0, rk 1, rk 2] ∗
      ptsTo (ab 0 + 171#64) .full (leBytes32 (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0)) ∗
      ptsToU64 (ab 0 + 175#64) .full (w64 rk 7) ∗ ptsToU64 (ab 0 + 183#64) .full (w64 rk 15) ∗
      ptsTo (ab 0 + 191#64) .full (leBytes64 (w64 rk 23)) ∗ ptsToU8 (ab 0 + 199#64) .full (rk 31) ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 48#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToU64 (ab 0 + 64#64) .full scFlag ∗ ptsToU64 (ab 0 + 72#64) .full v4 ∗
      ptsToU64 (ab 0 + 80#64) .full v5 ∗ ptsTo (ab 0 + 88#64) .full (leBytes64 u4) ∗
      ptsToU32 (ab 0 + 96#64) .full (v0.truncate 32) ∗ ptsToU8 (ab 0 + 100#64) .full (u5.truncate 8) ∗
      ptsToU32 (ab 0 + 101#64) .full u304 ∗ ptsTo (ab 0 + 105#64) .full (leBytes16 u308) ∗
      ptsTo (ab 0 + 107#64) .full (leBytes64 v10) ∗ ptsTo (ab 0 + 115#64) .full (leBytes128 v9) ∗
      ptsToU8 (ab 0 + 131#64) .full (v13.truncate 8) ∗ ptsToU32 (ab 0 + 132#64) .full (u2.truncate 32) ∗
      ptsToU64 (ab 0 + 136#64) .full u3 ∗ AtomSep.ptsToU16 (ab 0 + 144#64) .full (u1.truncate 16) ∗
      ptsTo (ab 0 + 146#64) .full [(u1.truncate 32 >>> 16#32).truncate 8] ∗
      ptsToU32 (ab 0 + 147#64) .full (v12.truncate 32) ∗
      ptsTo (ab 0 + 151#64) .full [(v12 >>> 32#64).truncate 8] ∗
      AtomSep.ptsToU16 (ab 0 + 152#64) .full (u0.truncate 16) ∗
      ptsTo (ab 0 + 154#64) .full [(u0.truncate 32 >>> 16#32).truncate 8] ∗
      ptsTo (ab 0 + 155#64) .full (leBytes64 u288) ∗ ptsTo (ab 0 + 163#64) .full [u296] ∗
      ptsTo (ab 0 + 164#64) .full (leBytes32 (v11.truncate 32)) ∗
      ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
      ptsToU32 (ab 0 + 208#64) .full sd.previousCounter ∗ ptsTo (ab 0 + 212#64) .full pad4) ⊢
      ptsTo (ab 0 + 40#64) .full (rs176Bytes sd rcCap rcBuf rsTail152) := by
    rw [← hrs176_join, ← hrk_join, ← hsc_join]
    dsimp only [ptsToU8, AtomSep.ptsToU16, ptsToU32, ptsToU64]; sep_perm
  let R_sess := (if locCap = 0 then emp else
      ptsToUninit (locBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (locCap - sd.localIdentityPublic.length) ∗
      m.Block locBuf locCap) ∗
    ptsToU64 statePtr .full (BitVec.ofNat 64 locCap) ∗ ptsToU64 (statePtr + 8#64) .full locBuf ∗
    ptsToU64 (statePtr + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    RustVecU8Own m.Block (statePtr + 0x78#64) .full [] ∗
    ptsToU32 (statePtr + 332#64) .full sd.previousCounter ∗ TrB9Rest m.Block statePtr sd
  have hclose_sess : (ptsTo locBuf .full sd.localIdentityPublic ∗ R_sess) ⊢
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) := by
    rw [hsessAfter]
    refine Entails.trans ?_ (tr_b9_sess_close m.Block statePtr sd hsd344)
    have hloc_own : (ptsTo locBuf .full sd.localIdentityPublic ∗
        (if locCap = 0 then emp else
          ptsToUninit (locBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (locCap - sd.localIdentityPublic.length) ∗
          m.Block locBuf locCap) ∗
        ptsToU64 statePtr .full (BitVec.ofNat 64 locCap) ∗ ptsToU64 (statePtr + 8#64) .full locBuf ∗
        ptsToU64 (statePtr + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) ⊢
        RustVecU8Own m.Block statePtr .full sd.localIdentityPublic :=
      Entails.trans (by sep_perm) (vec_slice_close statePtr locCap locBuf sd.localIdentityPublic ⟨hlocHdr, hloc⟩)
    dsimp only [R_sess]
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hloc_own)
  have hrsPack : TrRsPack m.Block sd selfSession rcCap rcBuf rsTail152 optSc :=
    fun p hp176 hwf => tr_b9_pack_rs m.Block p rcBuf rcCap sd selfSession optSc sc104 pad4 hp176 hsc104_len hpad4 hwf
      (hScPack (p + 24#64) (by bv_omega))
  refine tr_apply_left hpq_emp (by sep_perm) ?_
  refine tr_apply_left hpack_all (by sep_perm) ?_
  refine tr_bupd_left hrec184 (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
  exact Entails.trans (by dsimp only [R_sess]; sep_perm)
    (tr_b11_ok rcCap pqCap rcBuf pqBuf locBuf rsTail152 optSc R_sess hab hsret264 hrsTail152 hpq
      hrk32 hoptSc hsessAfter hrsPack hrcs (by omega) (by omega) hclose_sess)

private theorem tr_b9_core (rcCap : Nat) (rcBuf : BitVec 64) (rk : Fin 32 → BitVec 8)
    (v0 scFlag v4 v5 : BitVec 64) (v9 : BitVec 128) (v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 : BitVec 64)
    (u288 : BitVec 64) (u296 : BitVec 8) (u304 : BitVec 32) (u308 : BitVec 16)
    (optSc : Option SenderChain)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrcCap63 : rcCap < 2 ^ 63) (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains)
    (hScPack : ∀ p : BitVec 64, p.toNat + 104 ≤ 2 ^ 64 →
      ptsTo p .full (trScBytes104 v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308) ⊢
        OptSenderChainAt p .full optSc) :
    (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 264 ∗ ptsToU64 (ab 0 + 264#64) .full (w64 rk 23) ∗
      ptsToU8 (ab 0 + 272#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 273#64) 7 ∗
      ptsTo (ab 0 + 280#64) .full (b7 rk) ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
      ptsToU64 (ab 0 + 288#64) .full u288 ∗ ptsToU8 (ab 0 + 296#64) .full u296 ∗
      ptsToUninit (ab 0 + 297#64) 7 ∗ ptsToU32 (ab 0 + 304#64) .full u304 ∗
      AtomSep.ptsToU16 (ab 0 + 308#64) .full u308 ∗ ptsToUninit (ab 0 + 310#64) 26 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToUninit (ab 0 + 360#64) 40) ⊢
    TR 9
      [.int .w64 v0, .int .w64 statePtr, .int .w64 selfSessWord, .int .w64 scFlag,
       .int .w64 v4, .int .w64 v5, .int .w64 sretPtr, .int .w64 (ab 0 + 400#64),
       .int .w64 (ab 0 + 312#64), .v128 v9, .int .w64 v10, .int .w64 v11, .int .w64 v12,
       .int .w64 v13, .int .w64 (ab 0 + 40#64), .int .w64 (w64 rk 15), .int .w64 (w64 rk 7),
       .int .w64 u0, .int .w64 u1, .int .w64 u2, .int .w64 u3, .int .w64 u4, .int .w64 u5] := by
  sep_rw [tr_b9_sess_open m.Block statePtr sd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun hsd344 => ?_
  sep_rw [open_vec_at (block := m.Block) (p := statePtr + 0x78#64) (bs := sd.pqRatchetState)]
  refine tr_ex_elim fun pqCap => tr_ex_elim fun pqBuf => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hpqHdr, hpq⟩ => ?_
  sep_rw [open_vec_at (block := m.Block) (p := statePtr) (bs := sd.localIdentityPublic)]
  refine tr_ex_elim fun locCap => tr_ex_elim fun locBuf => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hlocHdr, hloc⟩ => ?_
  sep_rw [vec_slice_open locCap locBuf sd.localIdentityPublic hloc.1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_alloca_split (ab 0) into [40, 200, 8, 1, 7, 7, 1]
  sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 256#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_pure_n 2
  prog_materialize (ab 0 + 260#64); intro b3_260 hb3_260
  dsimp only [b7]
  sep_rw [ptsTo_split_7b_lo (ab 0 + 280#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  have h280_lo := ptsTo_split_7b_lo (ab 0 + 280#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h280_lo
  sep_rw [← h280_lo]
  sep_rw [ptsTo_split_7b_hi (ab 0 + 280#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w32]
  have hr256 := tr_reslice_7b_write (ab 0 + 256#64) (rk 0) (rk 1) (rk 2) (rk 3) b3_260 hb3_260
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr256
  sep_rw [hr256]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64]
  prog_branch_false by exact ofNat64_add_one_ne_zero (by omega)
  have h280_hi := ptsTo_split_7b_hi (ab 0 + 280#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h280_hi
  sep_rw [← h280_hi]
  have h256_hi := ptsTo_split_7b_hi (ab 0 + 256#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
  dsimp only [ptsToU32] at h256_hi
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h256_hi
  sep_rw [← h256_hi]
  exact Entails.trans (by sep_perm)
    (tr_b10_ok rcCap pqCap locCap rcBuf pqBuf locBuf rk v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5
      u288 u296 u304 u308 optSc hab hsret264 hself hsd344 hpq hlocHdr hloc hrk32 hrk_eq hoptSc hsessAfter hrcs hScPack)

private theorem tr_b9_bupd {args : List Val} {P : SepProp}
    (hNext : P ⊢ TR 9 args) : (|==> P) ⊢ TR 9 args := by
  let A := ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)
  have heq : TR 9 args = ProofLib.V4.wpBlockStep A .erased (trExt m statePtr sd) { tlsBase := 0#64 }
      tripleRatchetFromSess_l2 ab (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
      (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (fun o _ => onExit o) TR 9 args :=
    ProofLib.V4.wpBlockTerm_eq_step A .erased (trExt m statePtr sd) { tlsBase := 0#64 }
      tripleRatchetFromSess_l2 ab (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
      (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (fun o _ => onExit o) 9 args
  refine Entails.trans (AtomSep.bupd_mono hNext) ?_
  rw [heq]
  have hblk : tripleRatchetFromSess_l2.blocks[9]? = some (tripleRatchetFromSess_l2.blocks[9]'(by decide +kernel)) := by
    simp
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hblk]
  have hemp : A.emitLeak .erased (.blockEntry 9) = emp := rfl
  rw [hemp]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
  rw [emp_sepConj]
  have hchk : opsIsPurePureLoad (tripleRatchetFromSess_l2.blocks[9]'(by decide +kernel)).ops = true := by decide +kernel
  cases hops : (tripleRatchetFromSess_l2.blocks[9]'(by decide +kernel)).ops with
  | nil => rw [hops] at hchk; cases hchk
  | cons o1 t1 =>
    cases o1 with
    | pure op1 a1 =>
      cases t1 with
      | nil => rw [hops] at hchk; cases hchk
      | cons o2 t2 =>
        cases o2 with
        | pure op2 a2 =>
          cases t2 with
          | nil => rw [hops] at hchk; cases hchk
          | cons o3 rest =>
            cases o3 with
            | load w v =>
              exact (@ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure trProg (trExt m statePtr sd) { tlsBase := 0#64 } ab
                (fun o _ => onExit o) op1 a1 _ _ _
                (@ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure trProg (trExt m statePtr sd) { tlsBase := 0#64 } ab
                  (fun o _ => onExit o) op2 a2 (.load w v :: rest) _ _
                  (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad _ _ _ _ _ _ _ _ _ _))).elim_bupd
            | _ => rw [hops] at hchk; cases hchk
        | _ => rw [hops] at hchk; cases hchk
    | _ => rw [hops] at hchk; cases hchk

private theorem tr_b9_none_ok (rcCap : Nat) (rcBuf : BitVec 64) (rk : Fin 32 → BitVec 8)
    (v0 v4 v5 : BitVec 64) (v9 : BitVec 128) (v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 : BitVec 64)
    (u288 : BitVec 64) (u296 : BitVec 8) (u304 : BitVec 32) (u308 : BitVec 16)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrcCap63 : rcCap < 2 ^ 63) (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc_none : sd.senderChain = none)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 264 ∗ ptsToU64 (ab 0 + 264#64) .full (w64 rk 23) ∗
      ptsToU8 (ab 0 + 272#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 273#64) 7 ∗
      ptsTo (ab 0 + 280#64) .full (b7 rk) ∗ ptsToUninit (ab 0 + 287#64) 1 ∗
      ptsToU64 (ab 0 + 288#64) .full u288 ∗ ptsToU8 (ab 0 + 296#64) .full u296 ∗
      ptsToUninit (ab 0 + 297#64) 7 ∗ ptsToU32 (ab 0 + 304#64) .full u304 ∗
      AtomSep.ptsToU16 (ab 0 + 308#64) .full u308 ∗ ptsToUninit (ab 0 + 310#64) 26 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToUninit (ab 0 + 360#64) 40) ⊢
    TR 9
      [.int .w64 v0, .int .w64 statePtr, .int .w64 selfSessWord, .int .w64 0#64,
       .int .w64 v4, .int .w64 v5, .int .w64 sretPtr, .int .w64 (ab 0 + 400#64),
       .int .w64 (ab 0 + 312#64), .v128 v9, .int .w64 v10, .int .w64 v11, .int .w64 v12,
       .int .w64 v13, .int .w64 (ab 0 + 40#64), .int .w64 (w64 rk 15), .int .w64 (w64 rk 7),
       .int .w64 u0, .int .w64 u1, .int .w64 u2, .int .w64 u3, .int .w64 u4, .int .w64 u5] := by
  have hoptSc : protoOptSenderChainDecode sd.senderChain = .ok none := by rw [hsc_none]; rfl
  have hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
    unfold trSessionAfter; simp [hrk32, hoptSc]
  refine tr_b9_core rcCap rcBuf rk v0 0#64 v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308
    none hab hsret264 hself hrcCap63 hrk32 hrk_eq hoptSc hsessAfter hrcs ?_
  intro p hp
  have hsc0 : trScBytes104 v0 0#64 v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 u288 u296 u304 u308 =
      leBytes32 0#32 ++ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 v4 ++ leBytes64 v5 ++ leBytes64 u4 ++
        leBytes32 (v0.truncate 32) ++ [u5.truncate 8] ++ leBytes32 u304 ++ leBytes16 u308 ++
        leBytes64 v10 ++ leBytes128 v9 ++ [v13.truncate 8] ++ leBytes32 (u2.truncate 32) ++
        leBytes64 u3 ++ leBytes16 (u1.truncate 16) ++ [(u1.truncate 32 >>> 16#32).truncate 8] ++
        leBytes32 (v12.truncate 32) ++ [(v12 >>> 32#64).truncate 8] ++ leBytes16 (u0.truncate 16) ++
        [(u0.truncate 32 >>> 16#32).truncate 8] ++ leBytes64 u288 ++ [u296] ++
        leBytes32 (v11.truncate 32)) := by
    unfold trScBytes104
    rw [show leBytes64 0#64 = leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] by decide]
    simp only [List.append_assoc]
  rw [hsc0]
  exact tr_opt_sc_none p _ hp (by simp [leBytes16, leBytes128])

private theorem le16_w16 (b0 b1 : BitVec 8) :
    leBytes16 (word16OfBytesLE [b0, b1] 0) = [b0, b1] := by
  simpa using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b0, b1]) (off := 0) (by simp)

private theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b0, b1, b2, b3, b4, b5, b6, b7]) (off := 0) (by simp)

private theorem tr_reslice_40_to_ck11 (p : BitVec 64) (f : Fin 32 → BitVec 8) :
    (ptsToU8 p .full 0#8 ∗ ptsToU32 (p + 1#64) .full (w32 f 0) ∗
      AtomSep.ptsToU16 (p + 5#64) .full (w16 f 4) ∗ ptsToU8 (p + 7#64) .full (f 6) ∗
      ptsToU64 (p + 8#64) .full (w64 f 7)) =
    (ptsTo p .full [0#8, f 0] ∗ ptsTo (p + 2#64) .full [f 1] ∗
      ptsTo (p + 3#64) .full [f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] ∗
      ptsTo (p + 11#64) .full [f 10, f 11, f 12, f 13, f 14]) := by
  dsimp only [ptsToU8, AtomSep.ptsToU16, ptsToU32, ptsToU64, w16, w32, w64]
  simp only [le16_w16, TripleRatchetV1Common.le32_eq, le64_w64, ← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)]; simp only [List.cons_append, List.nil_append])
  congr 1

private theorem tr_reslice_ck11 (p : BitVec 64) (f : Fin 32 → BitVec 8) :
    (AtomSep.ptsToU16 p .full (w16 f 4) ∗ ptsToU8 (p + 2#64) .full (f 6) ∗
      ptsToU64 (p + 3#64) .full (w64 f 7)) =
    (ptsToU64 p .full (w64 f 4) ∗ ptsTo (p + 8#64) .full [f 12, f 13, f 14]) := by
  dsimp only [ptsToU8, AtomSep.ptsToU16, ptsToU64, w16, w64]
  simp only [le16_w16, le64_w64, ← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)]; simp only [List.cons_append, List.nil_append])
  congr 1

private theorem tr_reslice_sr19 (p : BitVec 64) (f : Fin 32 → BitVec 8) :
    (AtomSep.ptsToU16 p .full (w16 f 4) ∗ ptsToU8 (p + 2#64) .full (f 6) ∗
      ptsToU64 (p + 3#64) .full (w64 f 7) ∗ ptsToU64 (p + 11#64) .full (w64 f 15)) =
    (ptsToU64 p .full (w64 f 4) ∗ ptsToU64 (p + 8#64) .full (w64 f 12) ∗
      ptsTo (p + 16#64) .full [f 20, f 21, f 22]) := by
  dsimp only [ptsToU8, AtomSep.ptsToU16, ptsToU64, w16, w64]
  simp only [le16_w16, le64_w64, ← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)]; simp only [List.cons_append, List.nil_append])
  congr 1

private theorem tr_clamp_hi_v5 (b : BitVec 8) :
    (BitVec.zeroExtend 64 (ProofLib.V4.bvInsertBits 0 6 64#32 (BitVec.zeroExtend 32 b))).truncate 8 =
      (b &&& 127#8) ||| 64#8 := by
  revert b; decide +kernel

private theorem tr_reclaim_sr_err (ab0 : BitVec 64) (rk sr : Fin 32 → BitVec 8) (srPad7 : List (BitVec 8))
    (hsrPad7 : srPad7.length = 7) :
    (ptsToUninit ab0 40 ∗ ptsToU8 (ab0 + 40#64) .full 0#8 ∗
     ptsToU32 (ab0 + 41#64) .full (w32 sr 0) ∗ AtomSep.ptsToU16 (ab0 + 45#64) .full (w16 sr 4) ∗
     ptsToU8 (ab0 + 47#64) .full (sr 6) ∗ ptsToU64 (ab0 + 48#64) .full (w64 sr 7) ∗
     ptsToU64 (ab0 + 56#64) .full (w64 sr 15) ∗ ptsToU32 (ab0 + 64#64) .full (w32 sr 23) ∗
     ptsToU8 (ab0 + 68#64) .full (sr 27) ∗ ptsToU32 (ab0 + 69#64) .full (w32 sr 28) ∗
     ptsTo (ab0 + 73#64) .full srPad7 ∗ ptsToUninit (ab0 + 80#64) 184 ∗
     ptsToU64 (ab0 + 264#64) .full (w64 rk 23) ∗ ptsToU8 (ab0 + 272#64) .full (rk 31) ∗
     ptsToUninit (ab0 + 273#64) 7 ∗ ptsTo (ab0 + 280#64) .full (b7 rk) ∗
     ptsToUninit (ab0 + 287#64) 45 ∗ AtomSep.ptsToU16 (ab0 + 332#64) .full (w16 sr 4) ∗
     ptsToU8 (ab0 + 334#64) .full (sr 6) ∗ ptsToUninit (ab0 + 335#64) 1) ⊢
    |==> ptsToUninit ab0 336 := by
  tr_reclaim_chain

private theorem tr_join_b27_err17 (p : BitVec 64) :
    (AtomSep.ptsToU16 p .full 17#16 ∗ ptsToU8 (p + 2#64) .full 0#8 ∗
      ptsToU32 (p + 3#64) .full 0#32 ∗ ptsToU8 (p + 7#64) .full 0#8) =
    ptsToU64 p .full 17#64 := by
  dsimp only [ptsToU8, AtomSep.ptsToU16, ptsToU32, ptsToU64]
  simp only [← AtomSep.sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)])
  congr 1

private theorem tr_sc_some_bytes (sr sk ck : Fin 32 → BitVec 8) (ckIdx : BitVec 32)
    {v0 scFlag v4 v5 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 : BitVec 64} {v9 : BitVec 128}
    (hv0 : v0.truncate 32 = w32 sr 28)
    (hscFlag : scFlag = 1#64 ||| BitVec.zeroExtend 64 (w32 sr 0) <<< 32#64)
    (hv4 : v4 = w64 sr 4) (hv5 : v5 = w64 sr 12) (hu4 : u4 = w64 sr 20)
    (hu5 : u5.truncate 8 = sk 0 &&& 248#8)
    (hv10 : v10 = w64 sk 7)
    (hv9 : v9 = word128OfBytesLE [sk 15, sk 16, sk 17, sk 18, sk 19, sk 20, sk 21, sk 22,
      sk 23, sk 24, sk 25, sk 26, sk 27, sk 28, sk 29, sk 30] 0)
    (hv13 : v13.truncate 8 = (sk 31 &&& 127#8) ||| 64#8)
    (hu2 : u2.truncate 32 = w32 ck 0) (hu3 : u3 = w64 ck 4)
    (hu1 : u1 = w64 ck 7 >>> 40#64) (hv12 : v12 = w64 ck 15) (hu0 : u0 = w64 ck 15 >>> 40#64)
    (hv11 : v11.truncate 32 = ckIdx) :
    trScBytes104 v0 scFlag v4 v5 v9 v10 v11 v12 v13 u0 u1 u2 u3 u4 u5 (w64 ck 23) (ck 31) (w32 sk 1) (w16 sk 5) =
      leBytes32 1#32 ++ List.ofFn sr ++ clampScalarBytes (List.ofFn sk) ++ List.ofFn ck ++ leBytes32 ckIdx := by
  have hscF : leBytes64 scFlag = leBytes32 1#32 ++ [sr 0, sr 1, sr 2, sr 3] := by
    rw [hscFlag]
    have : leBytes64 (1#64 ||| BitVec.zeroExtend 64 (w32 sr 0) <<< 32#64) =
        leBytes32 1#32 ++ leBytes32 (w32 sr 0) := by
      dsimp only [leBytes64, leBytes32, w32, word32OfBytesLE]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
    rw [this]; dsimp only [w32]; rw [TripleRatchetV1Common.le32_eq]; rfl
  have hu1_16 : u1.truncate 16 = w16 ck 12 := by
    rw [hu1]; dsimp only [w64, w16, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hu1_b : (u1.truncate 32 >>> 16#32).truncate 8 = ck 14 := by
    rw [hu1]; dsimp only [w64, word64OfBytesLE, word32OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hv12_32 : v12.truncate 32 = w32 ck 15 := by
    rw [hv12]; dsimp only [w64, w32, word64OfBytesLE, word32OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hv12_b : (v12 >>> 32#64).truncate 8 = ck 19 := by
    rw [hv12]; dsimp only [w64, word64OfBytesLE, word32OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hu0_16 : u0.truncate 16 = w16 ck 20 := by
    rw [hu0]; dsimp only [w64, w16, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hu0_b : (u0.truncate 32 >>> 16#32).truncate 8 = ck 22 := by
    rw [hu0]; dsimp only [w64, word64OfBytesLE, word32OfBytesLE]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
  have hof32 : ∀ f : Fin 32 → BitVec 8, List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15,
       f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31] := fun f => by
    simp only [List.ofFn_succ, List.ofFn_zero]; rfl
  unfold trScBytes104
  rw [hscF, hv0, hv4, hv5, hu4, hu5, hv10, hv9, hv13, hu2, hu3, hu1_16, hu1_b, hv12_32, hv12_b, hu0_16, hu0_b, hv11,
      clampScalarBytes_ofFn, hof32 sr, hof32 ck, hof32]
  dsimp only [w16, w32, w64]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp)]
  simp only [le16_w16, TripleRatchetV1Common.le32_eq, le64_w64, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, List.append_assoc]
  rfl

private theorem tr_b18_ok (rcCap skCap ckCap : Nat) (rcBuf skBuf ckBuf : BitVec 64)
    (rk sr : Fin 32 → BitVec 8) (ch : ProtoChainData) (srPk : PublicKey) (ckData : ProtoChainKeyData)
    (srPad7 ckPad4 : List (BitVec 8)) (selfSess32 : BitVec 64)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSess32.truncate 32 != 0#32) = selfSession)
    (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hrcCap63 : rcCap < 2 ^ 63)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc_some : sd.senderChain = some ch) (hdeser : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsr_eq : srPk.bytes.toList = List.ofFn sr) (hsrPad7 : srPad7.length = 7)
    (hskHdr : (statePtr + 168#64).toNat + 24 ≤ 2 ^ 64) (hsk : PqVecOk skCap skBuf ch.senderRatchetKeyPrivate)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32)
    (hckOpt : ch.chainKey = some ckData) (hck32 : (statePtr + 216#64).toNat + 32 ≤ 2 ^ 64)
    (hckPad4 : ckPad4.length = 4) (hckHdr : (statePtr + 216#64).toNat + 24 ≤ 2 ^ 64)
    (hck : PqVecOk ckCap ckBuf ckData.key) (hckLen32 : ckData.key.length = 32)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    (ptsToUninit sretPtr 264 ∗ RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] ∗ TrSessRest m.Block statePtr sd ∗
      RustVecU8Own m.Block (statePtr + 144#64) .full ch.senderRatchetKey ∗
      VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗
      ptsToU64 (statePtr + 168#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (statePtr + 176#64) .full skBuf ∗
      ptsToU64 (statePtr + 184#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      PqTail m.Block skCap skBuf ch.senderRatchetKeyPrivate ∗
      ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 ckCap) ∗ ptsToU64 (statePtr + 224#64) .full ckBuf ∗
      ptsToU64 (statePtr + 232#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
      PqTail m.Block ckCap ckBuf ckData.key ∗
      ptsToU32 (statePtr + 240#64) .full ckData.index ∗ ptsTo (statePtr + 244#64) .full ckPad4 ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
      ptsToU32 (ab 0 + 41#64) .full (w32 sr 0) ∗ AtomSep.ptsToU16 (ab 0 + 45#64) .full (w16 sr 4) ∗
      ptsToU8 (ab 0 + 47#64) .full (sr 6) ∗ ptsToU64 (ab 0 + 48#64) .full (w64 sr 7) ∗
      ptsToU64 (ab 0 + 56#64) .full (w64 sr 15) ∗ ptsToU32 (ab 0 + 64#64) .full (w32 sr 23) ∗
      ptsToU8 (ab 0 + 68#64) .full (sr 27) ∗ ptsToU32 (ab 0 + 69#64) .full (w32 sr 28) ∗
      ptsTo (ab 0 + 73#64) .full srPad7 ∗ ptsToUninit (ab 0 + 80#64) 184 ∗
      ptsToU64 (ab 0 + 264#64) .full (w64 rk 23) ∗ ptsToU8 (ab 0 + 272#64) .full (rk 31) ∗
      ptsToUninit (ab 0 + 273#64) 7 ∗ ptsTo (ab 0 + 280#64) .full (b7 rk) ∗
      ptsToUninit (ab 0 + 287#64) 45 ∗ AtomSep.ptsToU16 (ab 0 + 332#64) .full (w16 sr 4) ∗
      ptsToU8 (ab 0 + 334#64) .full (sr 6) ∗ ptsToUninit (ab 0 + 335#64) 1 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToUninit (ab 0 + 360#64) 40) ⊢
    TR 18
      [.int .w64 statePtr, .int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 312#64),
       .int .w64 selfSess32, .int .w64 (ab 0 + 40#64), .int .w64 (w64 rk 15), .int .w64 (w64 rk 7),
       .int .w64 (BitVec.zeroExtend 64 (w32 sr 0))] := by
  obtain ⟨sk, hsk_eq⟩ := list_eq_ofFn_32 hsk32
  obtain ⟨ck, hck_eq⟩ := list_eq_ofFn_32 hckLen32
  sep_rw [vec_slice_open skCap skBuf ch.senderRatchetKeyPrivate hsk.1]
  sep_rw [vec_slice_open ckCap ckBuf ckData.key hck.1]
  rw [hsk_eq, hck_eq]
  sep_rw [ptsTo_split_sk_io skBuf .full sk]
  sep_rw [ptsTo_split_loc_out ckBuf .full ck]
  prog_enter
  prog_alloca_split (ab 0 + 287#64) into [1, 8, 1, 7, 4, 2, 2, 2, 1, 8, 8, 1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  have h40 := tr_reslice_40_to_ck11 (ab 0 + 40#64) sr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
  refine tr_rw_left h40 (by sep_perm) ?_
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w16, ptsTo_encodeLE_w64]
  have hck11 := tr_reslice_ck11 (ab 0 + 40#64) ck
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hck11
  refine tr_rw_left hck11 (by sep_perm) ?_
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w32]
  have hsr19 := tr_reslice_sr19 (ab 0 + 312#64) sr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsr19
  refine tr_rw_left hsr19 (by sep_perm) ?_
  prog_steps_block
  refine tr_rw_left (ptsTo_split_sk_io skBuf .full sk).symm (by sep_perm) ?_
  rw [← hsk_eq]
  refine tr_rw_left (ptsTo_split_loc_out ckBuf .full ck).symm (by sep_perm) ?_
  rw [← hck_eq]
  have hsk_own :
      (ptsToU64 (statePtr + 168#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (statePtr + 176#64) .full skBuf ∗
       ptsToU64 (statePtr + 184#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
       ptsTo skBuf .full ch.senderRatchetKeyPrivate ∗
       (if skCap = 0 then emp else
         ptsToUninit (skBuf + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
           (skCap - ch.senderRatchetKeyPrivate.length) ∗ m.Block skBuf skCap)) ⊢
      RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate := by
    have h := vec_slice_close (block := m.Block) (statePtr + 168#64) skCap skBuf ch.senderRatchetKeyPrivate ⟨hskHdr, hsk⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hck_vec :
      (ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 ckCap) ∗ ptsToU64 (statePtr + 224#64) .full ckBuf ∗
       ptsToU64 (statePtr + 232#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
       ptsTo ckBuf .full ckData.key ∗
       (if ckCap = 0 then emp else
         ptsToUninit (ckBuf + BitVec.ofNat 64 ckData.key.length)
           (ckCap - ckData.key.length) ∗ m.Block ckBuf ckCap)) ⊢
      RustVecU8Own m.Block (statePtr + 216#64) .full ckData.key := by
    have h := vec_slice_close (block := m.Block) (statePtr + 216#64) ckCap ckBuf ckData.key ⟨hckHdr, hck⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hck_own :
      (RustVecU8Own m.Block (statePtr + 216#64) .full ckData.key ∗
       ptsToU32 (statePtr + 240#64) .full ckData.index ∗ ptsTo (statePtr + 244#64) .full ckPad4) ⊢
      OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full (some ckData) := by
    dsimp only [OptProtoChainKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ ckPad4)
    rw [pure_eq_emp ⟨hck32, hckPad4⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hclose_sess :
      (RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
       VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] ∗ TrSessRest m.Block statePtr sd ∗
       RustVecU8Own m.Block (statePtr + 144#64) .full ch.senderRatchetKey ∗
       RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate ∗
       VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗
       OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full (some ckData)) ⊢
      SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } := by
    refine Entails.trans ?_ (tr_sess_close_empty_rc m.Block statePtr sd hsd344)
    rw [hsc_some]
    have hch := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hckOpt] at hch
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono_left _ hch) (by sep_perm))
  have hrec264 :
      (ptsToUninit (ab 0) 40 ∗ ptsToU64 (ab 0 + 40#64) .full (w64 ck 4) ∗
       ptsTo (ab 0 + 48#64) .full [ck 12, ck 13, ck 14] ∗
       ptsTo (ab 0 + 51#64) .full [sr 10, sr 11, sr 12, sr 13, sr 14] ∗
       ptsToU64 (ab 0 + 56#64) .full (w64 sr 15) ∗ ptsToU32 (ab 0 + 64#64) .full (w32 sr 23) ∗
       ptsToU8 (ab 0 + 68#64) .full (sr 27) ∗ ptsToU32 (ab 0 + 69#64) .full (w32 sr 28) ∗
       ptsTo (ab 0 + 73#64) .full srPad7 ∗ ptsToUninit (ab 0 + 80#64) 184) ⊢
      |==> ptsToUninit (ab 0) 264 := by tr_reclaim_chain
  have hrec26 :
      (ptsToUninit (ab 0 + 310#64) 2 ∗ ptsToU64 (ab 0 + 312#64) .full (w64 sr 4) ∗
       ptsToU64 (ab 0 + 320#64) .full (w64 sr 12) ∗ ptsTo (ab 0 + 328#64) .full [sr 20, sr 21, sr 22] ∗
       ptsToUninit (ab 0 + 331#64) 1 ∗ AtomSep.ptsToU16 (ab 0 + 332#64) .full (w16 sr 4) ∗
       ptsToU8 (ab 0 + 334#64) .full (sr 6) ∗ ptsToUninit (ab 0 + 335#64) 1) ⊢
      |==> ptsToUninit (ab 0 + 310#64) 26 := by tr_reclaim_chain
  refine tr_bupd_left hrec264 (by sep_perm) (tr_b9_bupd ?_)
  refine tr_bupd_left hrec26 (by sep_perm) (tr_b9_bupd ?_)
  let optSc : Option SenderChain :=
    some ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
          ⟨bytesToKey32 ckData.key, ckData.index⟩⟩
  have hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc := by
    rw [hsc_some]
    dsimp only [protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode, optSc]
    rw [hdeser, hckOpt]; simp [hsk32, hckLen32]
  have hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
    unfold trSessionAfter; simp [hrk32, hoptSc]
  have hself' : ((BitVec.zeroExtend 64 (BitVec.truncate 32 selfSess32)).truncate 32 != 0#32) = selfSession := by
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSess32)).truncate 32 = selfSess32.truncate 32 by bv_solve]
    exact hself
  refine Entails.trans ?_ (tr_b9_core rcCap rcBuf rk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (w64 ck 23) (ck 31) (w32 sk 1) (w16 sk 5) optSc hab hsret264 hself' hrcCap63 hrk32 hrk_eq
    hoptSc hsessAfter hrcs ?_)
  · refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hsk_own)) ?_
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hck_vec)) ?_
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hck_own)) ?_
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hclose_sess)) ?_
    sep_perm
  · intro p hp
    rw [tr_sc_some_bytes sr sk ck ckData.index,
        ← hsr_eq, ← hsk_eq, ← hck_eq, ← keyToBytes32_bytesToKey32 hckLen32]
    · exact tr_opt_sc_some p ch srPk ckData hp hsk32
    · bv_solve
    · bv_solve
    · rfl
    · rfl
    · dsimp only [w64, w32, word64OfBytesLE, word32OfBytesLE]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; bv_solve
    · bv_solve
    · rfl
    · rfl
    · exact tr_clamp_hi_v5 (sk 31)
    · bv_solve
    · rfl
    · rfl
    · rfl
    · rfl
    · bv_solve

private theorem tr_sr_ok (rcCap : Nat) (rcBuf : BitVec 64) (rk sr : Fin 32 → BitVec 8)
    (ch : ProtoChainData) (srPk : PublicKey) (srPad7 : List (BitVec 8)) (selfSess32 : BitVec 64)
    (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSess32.truncate 32 != 0#32) = selfSession)
    (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hrcCap63 : rcCap < 2 ^ 63)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc_some : sd.senderChain = some ch)
    (hdeser : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsr_eq : srPk.bytes.toList = List.ofFn sr) (hsrPad7 : srPad7.length = 7)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    (ptsToUninit sretPtr 264 ∗ RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] ∗ TrSessRest m.Block statePtr sd ∗
      RustVecU8Own m.Block (statePtr + 144#64) .full ch.senderRatchetKey ∗
      RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗
      OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full ch.chainKey ∗
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗ cst3a0 pl ∗
      ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
      ptsTo (ab 0 + 41#64) .full (List.ofFn sr) ∗ ptsTo (ab 0 + 73#64) .full srPad7 ∗
      ptsToUninit (ab 0 + 80#64) 184 ∗ ptsToU64 (ab 0 + 264#64) .full (w64 rk 23) ∗
      ptsToU8 (ab 0 + 272#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 273#64) 7 ∗
      ptsTo (ab 0 + 280#64) .full (b7 rk) ∗ ptsToUninit (ab 0 + 287#64) 49 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToUninit (ab 0 + 360#64) 40) ⊢
    TR 15
      [.int .w64 sretPtr, .int .w64 (ab 0 + 400#64), .int .w64 (ab 0 + 312#64),
       .int .w64 selfSess32, .int .w64 statePtr, .int .w64 (ab 0 + 40#64),
       .int .w64 (w64 rk 15), .int .w64 (w64 rk 7)] := by
  have hch104 : (statePtr + 144#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hclose_sess_ch :
      (RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
       VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] ∗ TrSessRest m.Block statePtr sd ∗
       RustVecU8Own m.Block (statePtr + 144#64) .full ch.senderRatchetKey ∗
       RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate ∗
       VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗
       OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full ch.chainKey) ⊢
      SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } := by
    refine Entails.trans ?_ (tr_sess_close_empty_rc m.Block statePtr sd hsd344)
    rw [hsc_some]
    have hch := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hch104
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hch
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono_left _ hch) (by sep_perm))
  sep_rw [open_vec_at (block := m.Block) (p := statePtr + 168#64) (bs := ch.senderRatchetKeyPrivate)]
  refine tr_ex_elim fun skCap => tr_ex_elim fun skBuf => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hskHdr, hsk⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hclose_sk :
      (ptsToU64 (statePtr + 168#64) .full (BitVec.ofNat 64 skCap) ∗
       ptsToU64 (statePtr + 176#64) .full skBuf ∗
       ptsToU64 (statePtr + 184#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
       PqTail m.Block skCap skBuf ch.senderRatchetKeyPrivate) ⊢
      RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate := by
    have h := vec_open_close (block := m.Block) (statePtr + 168#64) skCap skBuf ch.senderRatchetKeyPrivate ⟨hskHdr, hsk⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hrc_pack :
      (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
       ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
       VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
      VecProtoChainOwn m.Block (ab 0 + 336#64) .full sd.receiverChains := by
    have h := vecProtoChainOwn_of_bytes m.Block (ab 0 + 336#64) rcCap rcBuf sd.receiverChains
      (tr_ab0_off_bound hab (off := 336) (len := 24) (by omega))
    refine Entails.trans ?_ h
    have hj : (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) =
        ptsTo (ab 0 + 336#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) := by
      dsimp only [ptsToU64]; simp only [← AtomSep.sepConj_assoc]
      rw [show ab 0 + 344#64 = (ab 0 + 336#64) + 8#64 by bv_solve,
          show ab 0 + 352#64 = (ab 0 + 336#64) + 16#64 by bv_solve]
      rw [ptsTo_join_step (by simp) (by simp), ptsTo_join_step (by simp) (by simp)]
    rw [← hj]; sep_perm
  sep_rw [ptsTo_split_sr_in (ab 0 + 41#64) .full sr]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_alloca_split (ab 0 + 287#64) into [45, 2, 1, 1]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w16]
  by_cases hsk32 : ch.senderRatchetKeyPrivate.length = 32
  · -- sk.length = 32 -> Block 16
    prog_branch_false by simp [hsk32]
    prog_enter
    cases hckOpt : ch.chainKey with
    | none =>
      refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full none ∗ _) ?_
      dsimp only [OptProtoChainKeyOwn]
      refine tr_ex_elim fun ckTail24 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hck32, hckTail24⟩ => ?_
      prog_steps_block
      prog_branch_true by decide
      prog_enter
      prog_steps_block
      have hoptErr : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
        rw [hsc_some]
        simp [protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdeser, hsk32, hckOpt, protoChainKeyDecode]
      have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
        unfold trExtract; simp [hrk32, hoptErr]
      have hsa : trSessionAfter sd = { sd with receiverChains := [] } := by
        unfold trSessionAfter; simp [hrk32, hoptErr]
      have hclose_ck : (ptsToU64 (statePtr + 216#64) .full vecNoneNicheWord ∗
          ptsTo (statePtr + 224#64) .full ckTail24) ⊢ OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full none := by
        have h := pack_opt_ck_none (block := m.Block) (statePtr + 216#64) ckTail24 ⟨hck32, hckTail24⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      refine tr_bupd_left (tr_reclaim_sr_err (ab 0) rk sr srPad7 hsrPad7) (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
      rw [hckOpt] at hclose_sess_ch
      refine Entails.trans ?_ (tr_err_b5 .missingSenderChain _ _ hab hsret264 hextr)
      rw [hsa]
      refine tr_apply_left hrc_pack (by sep_perm) (tr_apply_left hclose_ck (by sep_perm)
        (tr_apply_left hclose_sk (by sep_perm) (tr_apply_left hclose_sess_ch (by sep_perm) (by sep_perm))))
    | some ckData =>
      refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full (some ckData) ∗ _) ?_
      dsimp only [OptProtoChainKeyOwn]
      refine tr_ex_elim fun ckPad4 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hck32, hckPad4⟩ => ?_
      sep_rw [open_vec_at (block := m.Block) (p := statePtr + 216#64) (bs := ckData.key)]
      refine tr_ex_elim fun ckCap => tr_ex_elim fun ckBuf => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hckHdr, hck⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hclose_ck :
          (ptsToU64 (statePtr + 216#64) .full (BitVec.ofNat 64 ckCap) ∗
           ptsToU64 (statePtr + 224#64) .full ckBuf ∗
           ptsToU64 (statePtr + 232#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
           PqTail m.Block ckCap ckBuf ckData.key ∗
           ptsToU32 (statePtr + 240#64) .full ckData.index ∗
           ptsTo (statePtr + 244#64) .full ckPad4) ⊢
          OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full (some ckData) := by
        have h := pack_opt_ck_some (block := m.Block) (statePtr + 216#64) ckCap ckBuf ckData ckPad4
          ⟨hck32, hckPad4⟩ ⟨hckHdr, hck⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      prog_steps_block
      prog_branch_false by exact ofNat64_add_one_ne_zero hck.2.1
      prog_enter
      prog_steps_block
      by_cases hckLen32 : ckData.key.length = 32
      · prog_branch_false by simp [hckLen32]
        exact Entails.trans (by sep_perm)
          (tr_b18_ok rcCap skCap ckCap rcBuf skBuf ckBuf rk sr ch srPk ckData srPad7 ckPad4 selfSess32
            hab hsret264 hself hsd344 hrcCap63 hrk32 hrk_eq hsc_some hdeser hsr_eq hsrPad7
            hskHdr hsk hsk32 hckOpt hck32 hckPad4 hckHdr hck hckLen32 hrcs)
      · -- ckData.key.length ≠ 32 -> Block 27
        prog_branch_true by
          simp only [bne_iff_ne, ne_eq]
          intro heq
          exact hckLen32 (ofNat64_eq_32_ne hck.1 hck.2.1 (bne_eq_false_iff_eq.mpr heq))
        prog_enter
        prog_alloca_split (ab 0 + 287#64) into [33, 2, 1, 4, 1, 4]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w16, ptsTo_encodeLE_w32]
        have h17 := tr_join_b27_err17 (ab 0 + 320#64)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h17
        refine tr_rw_left h17 (by sep_perm) ?_
        prog_steps_block
        have hoptErr : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
          rw [hsc_some]
          simp [protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdeser, hsk32, hckOpt, protoChainKeyDecode, hckLen32]
        have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
          unfold trExtract; simp [hrk32, hoptErr]
        have hsa : trSessionAfter sd = { sd with receiverChains := [] } := by
          unfold trSessionAfter; simp [hrk32, hoptErr]
        have hrec45 :
            (ptsToUninit (ab 0 + 287#64) 33 ∗ ptsToU64 (ab 0 + 320#64) .full 17#64 ∗
             ptsToUninit (ab 0 + 328#64) 4) ⊢ |==> ptsToUninit (ab 0 + 287#64) 45 := by tr_reclaim_chain
        refine tr_bupd_left hrec45 (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
        refine tr_bupd_left (tr_reclaim_sr_err (ab 0) rk sr srPad7 hsrPad7) (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
        rw [hckOpt] at hclose_sess_ch
        refine Entails.trans ?_ (tr_err_b5 .missingSenderChain _ _ hab hsret264 hextr)
        rw [hsa]
        refine tr_apply_left hrc_pack (by sep_perm) (tr_apply_left hclose_ck (by sep_perm)
          (tr_apply_left hclose_sk (by sep_perm) (tr_apply_left hclose_sess_ch (by sep_perm) (by sep_perm))))
  · -- sk.length ≠ 32 -> Block 19
    prog_branch_true by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      exact hsk32 (ofNat64_eq_32_ne hsk.1 hsk.2.1 (bne_eq_false_iff_eq.mpr heq))
    prog_enter
    prog_steps_block
    have hoptErr : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
      rw [hsc_some]
      simp [protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdeser, hsk32]
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      unfold trExtract; simp [hrk32, hoptErr]
    have hsa : trSessionAfter sd = { sd with receiverChains := [] } := by
      unfold trSessionAfter; simp [hrk32, hoptErr]
    refine tr_bupd_left (tr_reclaim_sr_err (ab 0) rk sr srPad7 hsrPad7) (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
    refine Entails.trans ?_ (tr_err_b5 .missingSenderChain _ _ hab hsret264 hextr)
    rw [hsa]
    refine tr_apply_left hrc_pack (by sep_perm) (tr_apply_left hclose_sk (by sep_perm)
      (tr_apply_left hclose_sess_ch (by sep_perm) (by sep_perm)))

private theorem tr_b9_mat {args : List Val} {addr : BitVec 64} {n : Nat} {R : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo addr .full bs ∗ R) ⊢ TR 9 args) :
    (ptsToUninit addr n ∗ R) ⊢ TR 9 args := by
  let A := ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o)
  have heq : TR 9 args = ProofLib.V4.wpBlockStep A .erased (trExt m statePtr sd) { tlsBase := 0#64 }
      tripleRatchetFromSess_l2 ab (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
      (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (fun o _ => onExit o) TR 9 args :=
    ProofLib.V4.wpBlockTerm_eq_step A .erased (trExt m statePtr sd) { tlsBase := 0#64 }
      tripleRatchetFromSess_l2 ab (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln)
      (trPost m ab sretPtr statePtr sd selfSession pa sa pn sln) (fun o _ => onExit o) 9 args
  rw [heq]
  have hblk : tripleRatchetFromSess_l2.blocks[9]? = some (tripleRatchetFromSess_l2.blocks[9]'(by decide +kernel)) := by
    simp
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hblk]
  have hemp : A.emitLeak .erased (.blockEntry 9) = emp := rfl
  rw [hemp]
  change _ ⊢ (emp ∗ _)
  rw [emp_sepConj]
  have hchk : opsIsPurePureLoad (tripleRatchetFromSess_l2.blocks[9]'(by decide +kernel)).ops = true := by decide +kernel
  cases hops : (tripleRatchetFromSess_l2.blocks[9]'(by decide +kernel)).ops with
  | nil => rw [hops] at hchk; cases hchk
  | cons o1 t1 =>
    cases o1 with
    | pure op1 a1 =>
      cases t1 with
      | nil => rw [hops] at hchk; cases hchk
      | cons o2 t2 =>
        cases o2 with
        | pure op2 a2 =>
          cases t2 with
          | nil => rw [hops] at hchk; cases hchk
          | cons o3 rest =>
            cases o3 with
            | load w v =>
              dsimp only [A]
              refine (@ProofLib.Arm64.V5.instElimUninitArm64MidWpOpsPure
                (wpProgCall arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o))
                (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o) op1 a1 _ _ _
                (@ProofLib.Arm64.V5.instElimUninitArm64MidWpOpsPure _ (trExt m statePtr sd) { tlsBase := 0#64 } ab
                  (fun o _ => onExit o) op2 a2 (.load w v :: rest) _ _
                  (ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad _ _ _ _ _ _ _ _ _ _))).elim_uninit addr n R fun bs hbs => ?_
              have h' := h bs hbs
              rw [heq] at h'; dsimp only [ProofLib.V4.wpBlockStep] at h'
              rw [hblk, hemp] at h'
              change _ ⊢ (emp ∗ _) at h'
              rw [emp_sepConj, hops] at h'; exact h'
            | _ => rw [hops] at hchk; cases hchk
        | _ => rw [hops] at hchk; cases hchk
    | _ => rw [hops] at hchk; cases hchk

private theorem tr_step_undef64 {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : ∀ x : BitVec 64,
      P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 x :: env) k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 }
      (fun o _ => onExit o)) .erased (trExt m statePtr sd) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.undef (.int .w64) :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_undef_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased trProg (trExt m statePtr sd) { tlsBase := 0#64 } (fun o _ => onExit o))
    (ty := .int .w64) fun v hv => by
      cases v with
      | int w x => cases hv; exact h x
      | v128 _ => cases hv
      | bool _ => cases hv

private theorem tr_wp_ok (hab : TrHab ab) (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗
      cst3a0 pl ∗ ptsToUninit (ab 0) 400) ⊢
    TR 0 [.int .w64 sretPtr, .int .w64 statePtr, .int .w64 selfSessWord,
          .int .w64 x2, .int .w64 x3, .int .w64 x4] := by
  sep_rw [tr_sess_open m.Block statePtr sd]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun hsd344 => ?_
  -- Open VecProtoChainOwn at statePtr + 0x48#64
  refine Entails.trans (by sep_perm : _ ⊢ VecProtoChainOwn m.Block (statePtr + 0x48#64) .full sd.receiverChains ∗ _) ?_
  dsimp only [VecProtoChainOwn]
  refine tr_ex_elim fun rcCap => tr_ex_elim fun rcBuf => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hrcHdr, hrcLen, hrcCap63, hrcCap104, hrcBufNe, hrcBufAl, hrcBufBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  -- Open rootKey at statePtr + 0x30#64
  sep_rw [open_vec_at (block := m.Block) (p := statePtr + 0x30#64) (bs := sd.rootKey)]
  refine tr_ex_elim fun rkCap => tr_ex_elim fun rkBuf => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hrkHdr, hrk⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrcHeap :
      (if rcCap = 0 then emp else
        ProtoChainSliceOwn m.Block rcBuf .full sd.receiverChains ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rcCap - sd.receiverChains.length)) ∗
        m.Block rcBuf (104 * rcCap)) ⊢
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains := by
    dsimp only [VecProtoChainHeap]
    rw [pure_eq_emp ⟨hrcLen, hrcCap63, hrcCap104, hrcBufNe, hrcBufAl, hrcBufBnd⟩, emp_sepConj]; exact Entails.rfl
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hrcHeap)) ?_
  have hrc128_join :
      (ptsToU64 (statePtr + 72#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (statePtr + 80#64) .full rcBuf) =
      ptsTo (statePtr + 72#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) := by
    dsimp only [ptsToU64]
    rw [show statePtr + 80#64 = (statePtr + 72#64) + 8#64 by bv_solve, ptsTo_join_step (by simp) (by simp)]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (statePtr + 72#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (statePtr + 80#64) .full rcBuf) ∗ _) ?_
  rw [hrc128_join]
  prog_enter
  prog_alloca_split (ab 0) into [336, 16, 8, 40]
  prog_steps_block
  simp only [ptsTo_encodeLE_w64]
  -- Split ab 0 + 336#64 (16B) back into rcCap (336) and rcBuf (344), and pack empty VecProtoChainOwn at statePtr + 72#64
  rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp)]
  have hrc_ab_split :
      ptsTo (ab 0 + 336#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) =
      (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (by simp), show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 by simp,
        BitVec.add_assoc, show (336#64 : BitVec 64) + 8#64 = 344#64 by decide]
  rw [hrc_ab_split]
  have hrc_emp_pack :
      (ptsTo (statePtr + 72#64) .full (Val.encodeLE .w128 (.v128 147573952589676412928#128)) ∗
       ptsToU64 (statePtr + 88#64) .full 0#64) ⊢
      VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] := by
    rw [ptsTo_encodeLE_w128,
        show leBytes128 147573952589676412928#128 = leBytes64 0#64 ++ leBytes64 8#64 by decide]
    have h := TripleRatchet10a.pack_empty_vec_chain m.Block (statePtr + 0x48#64) hrcHdr
    dsimp only [ptsToU64] at h ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact h
  refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hrc_emp_pack)) ?_
  have hrc_pack :
      (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
       ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
       VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
      VecProtoChainOwn m.Block (ab 0 + 336#64) .full sd.receiverChains := by
    have h := vecProtoChainOwn_of_bytes m.Block (ab 0 + 336#64) rcCap rcBuf sd.receiverChains
      (tr_ab0_off_bound hab (off := 336) (len := 24) (by omega))
    refine Entails.trans ?_ h
    have hj : (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 344#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) =
        ptsTo (ab 0 + 336#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) := by
      dsimp only [ptsToU64]; simp only [← AtomSep.sepConj_assoc]
      rw [show ab 0 + 344#64 = (ab 0 + 336#64) + 8#64 by bv_solve,
          show ab 0 + 352#64 = (ab 0 + 336#64) + 16#64 by bv_solve]
      rw [ptsTo_join_step (by simp) (by simp), ptsTo_join_step (by simp) (by simp)]
    rw [← hj]; sep_perm
  have hclose_rk :
      (ptsToU64 (statePtr + 48#64) .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (statePtr + 56#64) .full rkBuf ∗
       ptsToU64 (statePtr + 64#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
       PqTail m.Block rkCap rkBuf sd.rootKey) ⊢
      RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey := by
    have h := vec_open_close (block := m.Block) (statePtr + 0x30#64) rkCap rkBuf sd.rootKey ⟨hrkHdr, hrk⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  by_cases hrk32 : sd.rootKey.length = 32
  · -- rootKey.length = 32 -> Block 1
    prog_branch_false by simp [hrk32]
    obtain ⟨rk, hrk_eq⟩ := list_eq_ofFn_32 hrk32
    sep_rw [vec_slice_open rkCap rkBuf sd.rootKey hrk.1]
    rw [hrk_eq]
    sep_rw [ptsTo_split_rk rkBuf .full rk]
    dsimp only [b7]
    sep_rw [ptsTo_split_7b_lo rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    cases hsc : sd.senderChain with
    | none =>
      refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full none ∗ _) ?_
      dsimp only [OptProtoChainOwn]
      refine tr_ex_elim fun scTail96 => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hsc104, hscTail96⟩ => ?_
      prog_enter
      prog_alloca_split (ab 0) into [264, 8, 1, 7, 7, 49]
      sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 280#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_pure_n 2
      prog_materialize (ab 0 + 284#64); intro b3_284 hb3_284
      prog_steps_block
      have hrk_lo := ptsTo_split_7b_lo rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 rkBuf .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
         ptsTo (rkBuf + 4#64) .full [rk 4, rk 5, rk 6]) ∗ _) ?_
      rw [← hrk_lo]
      sep_rw [ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
      prog_steps_block
      simp only [ptsTo_encodeLE_w32]
      have hr280 := tr_reslice_7b_write (ab 0 + 280#64) (rk 0) (rk 1) (rk 2) (rk 3) b3_284 hb3_284
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr280
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 (ab 0 + 280#64) .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
         ptsTo (ab 0 + 284#64) .full b3_284) ∗ _) ?_
      rw [hr280]
      prog_steps_block
      simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64]
      prog_branch_true by decide
      -- Block 8 (6 Op.undefs -> Block 9)
      prog_enter
      repeat (refine tr_step_undef64 fun _ => ?_)
      prog_steps_block
      -- Recombine b7 rk at ab 0 + 280#64 and rkBuf, close rootKey & OptProtoChainOwn & SessionStructureOwn
      have h280_hi := ptsTo_split_7b_hi (ab 0 + 280#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h280_hi
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 280#64) .full [rk 0, rk 1, rk 2] ∗
         ptsToU32 (ab 0 + 283#64) .full (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0)) ∗ _) ?_
      rw [← h280_hi]
      have hrk_hi := ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo rkBuf .full [rk 0, rk 1, rk 2] ∗
         ptsToU32 (rkBuf + 3#64) .full (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0)) ∗ _) ?_
      rw [← hrk_hi]
      have hrk_join := ptsTo_split_rk rkBuf .full rk
      dsimp only [b7] at hrk_join
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo rkBuf .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
         ptsToU64 (rkBuf + 7#64) .full (w64 rk 7) ∗ ptsToU64 (rkBuf + 15#64) .full (w64 rk 15) ∗
         ptsToU64 (rkBuf + 23#64) .full (w64 rk 23) ∗ ptsToU8 (rkBuf + 31#64) .full (rk 31)) ∗ _) ?_
      rw [← hrk_join, ← hrk_eq]
      have hrk_own :
          (ptsToU64 (statePtr + 48#64) .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (statePtr + 56#64) .full rkBuf ∗
           ptsToU64 (statePtr + 64#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗ ptsTo rkBuf .full sd.rootKey ∗
           (if rkCap = 0 then emp else
             ptsToUninit (rkBuf + BitVec.ofNat 64 sd.rootKey.length) (rkCap - sd.rootKey.length) ∗
             m.Block rkBuf rkCap)) ⊢
          RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey := by
        have h := vec_slice_close (block := m.Block) (statePtr + 0x30#64) rkCap rkBuf sd.rootKey ⟨hrkHdr, hrk⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      have hsc_own :
          (ptsToU64 (statePtr + 144#64) .full vecNoneNicheWord ∗ ptsTo (statePtr + 152#64) .full scTail96) ⊢
          OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain := by
        rw [hsc]
        have h := pack_opt_sc_none (block := m.Block) (statePtr + 0x90#64) scTail96 ⟨hsc104, hscTail96⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      -- Split ab 0 + 287#64 (49B) and materialize 288 (8B), 296 (1B), 304 (4B), 308 (2B) for tr_b9_none_ok
      prog_alloca_split (ab 0 + 287#64) into [1, 8, 1, 7, 4, 2, 26]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 288#64) 8 ∗ _) ?_
      refine tr_b9_mat fun b8 hb8 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 296#64) 1 ∗ _) ?_
      refine tr_b9_mat fun b1 hb1 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 304#64) 4 ∗ _) ?_
      refine tr_b9_mat fun b4 hb4 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 308#64) 2 ∗ _) ?_
      refine tr_b9_mat fun b2 hb2 => ?_
      rw [ptsTo_eq_u64 _ _ b8 hb8, ptsTo_eq_u32 _ _ b4 hb4]
      obtain ⟨u296, hu296⟩ : ∃ x : BitVec 8, b1 = [x] := by
        cases b1 with | nil => simp at hb1 | cons x t => cases t with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hb1
      obtain ⟨x0, x1, hx01⟩ : ∃ x0 x1 : BitVec 8, b2 = [x0, x1] := by
        cases b2 with
        | nil => simp at hb2
        | cons a t => cases t with | nil => simp at hb2 | cons b t' => cases t' with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at hb2
      rw [hu296, hx01, show ptsTo (ab 0 + 308#64) .full [x0, x1] = AtomSep.ptsToU16 (ab 0 + 308#64) .full (word16OfBytesLE [x0, x1] 0) by
        dsimp only [AtomSep.ptsToU16, leBytes16, word16OfBytesLE]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        congr 1; simp only [List.cons.injEq, and_true]; exact ⟨by bv_solve, by bv_solve⟩,
        show ptsTo (ab 0 + 296#64) .full [u296] = ptsToU8 (ab 0 + 296#64) .full u296 from rfl]
      dsimp only [Val.decodeLE]
      refine Entails.trans ?_ (tr_b9_none_ok rcCap rcBuf rk _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE b8 0) u296 (word32OfBytesLE b4 0) (word16OfBytesLE [x0, x1] 0)
        hab hsret264 hself hrcCap63 hrk32 hrk_eq hsc hrcs)
      refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hrk_own)) ?_
      refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hsc_own)) ?_
      refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ (tr_sess_close_empty_rc m.Block statePtr sd hsd344))) ?_
      dsimp only [b7]; sep_perm
    | some ch =>
      refine Entails.trans (by sep_perm : _ ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (some ch) ∗ _) ?_
      dsimp only [OptProtoChainOwn, ProtoChainOwn]
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun hch104 => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [open_vec_at (block := m.Block) (p := statePtr + 144#64) (bs := ch.senderRatchetKey)]
      refine tr_ex_elim fun srCap => tr_ex_elim fun srBuf => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hsrHdr, hsr⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter
      prog_alloca_split (ab 0) into [40, 40, 184, 8, 1, 7, 7, 49]
      sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 280#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_pure_n 2
      prog_materialize (ab 0 + 284#64); intro b3_284 hb3_284
      prog_steps_block
      have hrk_lo := ptsTo_split_7b_lo rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 rkBuf .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
         ptsTo (rkBuf + 4#64) .full [rk 4, rk 5, rk 6]) ∗ _) ?_
      rw [← hrk_lo]
      sep_rw [ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
      prog_steps_block
      simp only [ptsTo_encodeLE_w32]
      have hr280 := tr_reslice_7b_write (ab 0 + 280#64) (rk 0) (rk 1) (rk 2) (rk 3) b3_284 hb3_284
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr280
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 (ab 0 + 280#64) .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
         ptsTo (ab 0 + 284#64) .full b3_284) ∗ _) ?_
      rw [hr280]
      prog_steps_block
      simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64]
      prog_branch_false by exact ofNat64_add_one_ne_zero hsr.2.1
      -- Recombine b7 rk at ab 0 + 280#64 and close rootKey before entering Block 2
      have h280_hi := ptsTo_split_7b_hi (ab 0 + 280#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h280_hi
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 280#64) .full [rk 0, rk 1, rk 2] ∗
         ptsToU32 (ab 0 + 283#64) .full (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0)) ∗ _) ?_
      rw [← h280_hi]
      have hrk_hi := ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo rkBuf .full [rk 0, rk 1, rk 2] ∗
         ptsToU32 (rkBuf + 3#64) .full (word32OfBytesLE [rk 3, rk 4, rk 5, rk 6] 0)) ∗ _) ?_
      rw [← hrk_hi]
      have hrk_join := ptsTo_split_rk rkBuf .full rk
      dsimp only [b7] at hrk_join
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo rkBuf .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
         ptsToU64 (rkBuf + 7#64) .full (w64 rk 7) ∗ ptsToU64 (rkBuf + 15#64) .full (w64 rk 15) ∗
         ptsToU64 (rkBuf + 23#64) .full (w64 rk 23) ∗ ptsToU8 (rkBuf + 31#64) .full (rk 31)) ∗ _) ?_
      rw [← hrk_join, ← hrk_eq]
      have hrk_own :
          (ptsToU64 (statePtr + 48#64) .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (statePtr + 56#64) .full rkBuf ∗
           ptsToU64 (statePtr + 64#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗ ptsTo rkBuf .full sd.rootKey ∗
           (if rkCap = 0 then emp else
             ptsToUninit (rkBuf + BitVec.ofNat 64 sd.rootKey.length) (rkCap - sd.rootKey.length) ∗
             m.Block rkBuf rkCap)) ⊢
          RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey := by
        have h := vec_slice_close (block := m.Block) (statePtr + 0x30#64) rkCap rkBuf sd.rootKey ⟨hrkHdr, hrk⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hrk_own)) ?_
      -- Block 2: call PublicKey::deserialize(ch.senderRatchetKey) into ab 0 + 40#64
      sep_rw [vec_slice_open srCap srBuf ch.senderRatchetKey hsr.1]
      prog_enter
      prog_steps_block
      prog_ext_call! (trExt_call_deser m statePtr sd (ab 0 + 40#64, srBuf, .full, ch.senderRatchetKey)) => _
      · dsimp only []; have ⟨hsrLen, hsrCap63, _, hsrBnd⟩ := hsr
        exact ⟨rfl, rfl, rfl, by omega, tr_ab0_off_bound hab (off := 40) (len := 40) (by omega), by omega⟩
      dsimp only []
      have hsr_own :
          (ptsToU64 (statePtr + 144#64) .full (BitVec.ofNat 64 srCap) ∗ ptsToU64 (statePtr + 152#64) .full srBuf ∗
           ptsToU64 (statePtr + 160#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
           ptsTo srBuf .full ch.senderRatchetKey ∗
           (if srCap = 0 then emp else
             ptsToUninit (srBuf + BitVec.ofNat 64 ch.senderRatchetKey.length)
               (srCap - ch.senderRatchetKey.length) ∗ m.Block srBuf srCap)) ⊢
          RustVecU8Own m.Block (statePtr + 144#64) .full ch.senderRatchetKey := by
        have h := vec_slice_close (block := m.Block) (statePtr + 144#64) srCap srBuf ch.senderRatchetKey ⟨hsrHdr, hsr⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hsr_own)) ?_
      cases hdeser : PublicKey.deserialize ch.senderRatchetKey with
      | error eSr =>
        refine Entails.trans (Entails.trans (by sep_perm : _ ⊢
          CurvePubKeyResultOwn (ab 0 + 40#64) .full (.error eSr) ∗ _)
          (sepConj_mono_left _ (curvePubKeyResultOwn_forget_err (ab 0 + 40#64) eSr))) ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 41#64) 39) ∗ _) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine tr_wpOps_pure_load_bupd ?_
        prog_steps_block
        prog_enter
        prog_steps_block
        have hoptErr : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
          rw [hsc]; simp [protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdeser]
        have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
          unfold trExtract; simp [hrk32, hoptErr]
        have hsa : trSessionAfter sd = { sd with receiverChains := [] } := by
          unfold trSessionAfter; simp [hrk32, hoptErr]
        have hrec336 :
            (ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 1#8 ∗
             ptsToUninit (ab 0 + 41#64) 39 ∗ ptsToUninit (ab 0 + 80#64) 184 ∗
             ptsToU64 (ab 0 + 264#64) .full (w64 rk 23) ∗ ptsToU8 (ab 0 + 272#64) .full (rk 31) ∗
             ptsToUninit (ab 0 + 273#64) 7 ∗ ptsTo (ab 0 + 280#64) .full (b7 rk) ∗
             ptsToUninit (ab 0 + 287#64) 49) ⊢ |==> ptsToUninit (ab 0) 336 := by tr_reclaim_chain
        refine tr_bupd_left hrec336 (by sep_perm) (tr_elim_bupd (by decide +kernel) ?_)
        refine Entails.trans ?_ (tr_err_b5 .missingSenderChain _ _ hab hsret264 hextr)
        rw [hsa]
        have hch_own :
            (RustVecU8Own m.Block (statePtr + 144#64) .full ch.senderRatchetKey ∗
             RustVecU8Own m.Block (statePtr + 168#64) .full ch.senderRatchetKeyPrivate ∗
             VecProtoMessageKeyOwn m.Block (statePtr + 192#64) .full ch.messageKeys ∗
             OptProtoChainKeyOwn m.Block (statePtr + 216#64) .full ch.chainKey) ⊢
            OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain := by
          rw [hsc]
          have h := pack_opt_sc_some (block := m.Block) (statePtr + 0x90#64) ch hch104
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
        refine tr_apply_left hrc_pack (by sep_perm) (tr_apply_left hch_own (by sep_perm)
          (tr_apply_left (tr_sess_close_empty_rc m.Block statePtr sd hsd344) (by sep_perm) (by sep_perm)))
      | ok srPk =>
        refine Entails.trans (by sep_perm : _ ⊢ CurvePubKeyResultOwn (ab 0 + 40#64) .full (.ok srPk) ∗ _) ?_
        dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
        refine tr_ex_elim fun srPad7 => ?_
        rw [AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨_, hsrPad7⟩ => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 40#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine AtomSep.pure_sepConj_elim_left fun _ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        obtain ⟨sr, hsr_eq⟩ := list_eq_ofFn_32 (by simp : srPk.bytes.toList.length = 32)
        rw [hsr_eq]
        prog_steps_block
        have hself' : ((BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord)).truncate 32 != 0#32) = selfSession := by
          rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord)).truncate 32 = selfSessWord.truncate 32 by bv_solve]
          exact hself
        exact Entails.trans (by dsimp only [b7]; sep_perm)
          (tr_sr_ok rcCap rcBuf rk sr ch srPk srPad7 (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord))
            hab hsret264 hself' hsd344 hrcCap63 hrk32 hrk_eq hsc hdeser hsr_eq hsrPad7 hrcs)
  · -- rootKey.length ≠ 32 -> Block 4
    prog_branch_true by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      exact hrk32 (ofNat64_eq_32_ne hrk.1 hrk.2.1 (bne_eq_false_iff_eq.mpr heq))
    prog_enter
    prog_steps_block
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      unfold trExtract; simp [hrk32]
    have hsa : trSessionAfter sd = { sd with receiverChains := [] } := by
      unfold trSessionAfter; simp [hrk32]
    refine Entails.trans ?_ (tr_err_b5 .missingSenderChain _ _ hab hsret264 hextr)
    rw [hsa]
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hrc_pack)) ?_
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ hclose_rk)) ?_
    refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono_left _ (tr_sess_close_empty_rc m.Block statePtr sd hsd344))) ?_
    sep_perm

end TrProofs

/-! ## 3. External Callee Environment, `MidProg` Linking, & Top-Level `AbiCallOk` Contracts (`P117`) -/

private theorem tr_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_drop : 96 + m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) :
    Arm64ExtSound onExit ctx (trExt m statePtr sd) (trStackOf mcs) .sysv := by
  have h0 : Arm64ExtSound onExit ctx (trBaseEnv pl) (trStackOf mcs) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have h1 := arm64ExtSound_withCallFam_sret (sym := 0) (ccId := 1) (nArgs := 2)
    (abiSpec := fun x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) =>
      publicKeyDeserializeSpec x.1 x.2.1 x.2.2.1 x.2.2.2)
    (preFn := trDeserPre) (postFn := trDeserPost)
    h0 rfl (fun _ => by simp only [publicKeyDeserializeSpec, trStackOf]; omega)
    (fun x rb => by
      dsimp only [trDeserPre, aapcs64GprVals, publicKeyDeserializeSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ (by sep_perm))
    (fun x rb rb' => by
      dsimp only [trDeserPost, publicKeyDeserializeSpec]; sep_perm)
    (fun x => public_key_deserialize_sym_ok x.1 x.2.1 x.2.2.1 x.2.2.2 hpl hcore hlog hlog_align hlog_bnd)
  have h2 := arm64ExtSound_withCallFam_sret (sym := 5) (ccId := 1) (nArgs := 2)
    (abiSpec := fun x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) =>
      publicKeyDeserializeSpec x.1 x.2.1 x.2.2.1 x.2.2.2)
    (preFn := trDeserPre) (postFn := trDeserPost)
    h1 rfl (fun _ => by simp only [publicKeyDeserializeSpec, trStackOf]; omega)
    (fun x rb => by
      dsimp only [trDeserPre, aapcs64GprVals, publicKeyDeserializeSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ (by sep_perm))
    (fun x rb rb' => by
      dsimp only [trDeserPost, publicKeyDeserializeSpec]; sep_perm)
    (fun x => public_key_try_from_sym_ok x.1 x.2.1 x.2.2.1 x.2.2.2 hpl hcore hlog hlog_align hlog_bnd)
  have h3 := arm64ExtSound_withCallFam_sret (sym := 7) (ccId := 3) (nArgs := 1)
    (abiSpec := fun remSret : BitVec 64 =>
      sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176)
    (preFn := trRemIkPre m.Block statePtr (trSessionAfter sd))
    (postFn := trRemIkPost (pl := pl) m.Block statePtr (trSessionAfter sd))
    h2 rfl (fun _ => by simp only [sessionStateRemoteIkExactSpec, trStackOf]; omega)
    (fun remSret rb => by
      dsimp only [trRemIkPre, aapcs64GprVals, sessionStateRemoteIkExactSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ (by sep_perm))
    (fun remSret rb rb' => by
      dsimp only [trRemIkPost, sessionStateRemoteIkExactSpec]; exact Entails.rfl)
    (fun remSret => hRemoteIk remSret)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 2) (nArgs := 1) (nRets := 0)
    (abiSpec := fun x : BitVec 64 × List ProtoChainData × Nat × Nat =>
      dropGlueVecChainSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2 m.freeStackNeed)
    (preFn := trDropVcPre m.Heap m.Block) (postFn := trDropVcPost m.Heap)
    h3 rfl (fun _ => by simp only [dropGlueVecChainSpec, trStackOf]; omega)
    (fun x rb => by
      dsimp only [trDropVcPre, aapcs64GprVals, dropGlueVecChainSpec]
      exact AtomSep.pure_sepConj_elim_left fun h1 =>
        AtomSep.pure_sepConj_intro_left h1 (by sep_perm))
    (fun x rb rb' => by
      dsimp only [trDropVcPost, dropGlueVecChainSpec]; exact Entails.rfl)
    (fun x => drop_glue_vec_chain_atom_ok m x.1 x.2.1 x.2.2.1 x.2.2.2 hpl hdrop hrt hm)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 9) (ccId := 4) (nArgs := 1) (nRets := 1)
    (abiSpec := fun x : BitVec 64 × Nat × List (BitVec 8) =>
      dropGlueSpeCopySpec x.1 x.2.1 x.2.2)
    (preFn := trDropSpePre) (postFn := trDropSpePost)
    h4 rfl (fun _ => by simp only [dropGlueSpeCopySpec, trStackOf]; omega)
    (fun x rb => by
      dsimp only [trDropSpePre, aapcs64GprVals, dropGlueSpeCopySpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ (by sep_perm))
    (fun x rb rb' => by
      dsimp only [trDropSpePost, dropGlueSpeCopySpec]; exact Entails.rfl)
    (fun x => drop_glue_spe_copy_le27_atom_ok x.1 x.2.1 x.2.2 hdrop)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 13) (ccId := 5) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : BitVec 64 × Nat × Nat × Nat =>
      freeBlockNoRefundSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2 m.freeStackNeed)
    (preFn := trDeallocPre m.Heap m.Block) (postFn := trDeallocPost m.Heap)
    h5 rfl (fun _ => by simp only [freeBlockNoRefundSpec, trStackOf]; omega)
    (fun x rb => by
      dsimp only [trDeallocPre, aapcs64GprVals, freeBlockNoRefundSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h1, _, _, h4⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨h1, h4⟩ (by sep_perm))
    (fun x rb rb' => by
      dsimp only [trDeallocPost, freeBlockNoRefundSpec]; exact Entails.rfl)
    (fun x => dealloc_no_refund_in_runtime_ctx m x.1 x.2.1 x.2.2.1 x.2.2.2 hpl hrt hm)

private theorem tr_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_drop : 96 + m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) :
    Arm64ProgLinked onExit ctx trProg (trExt m statePtr sd) (trStackOf mcs) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded trFromSessionStateAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty
    (tr_ext_sound m statePtr sd mcs hpl hcore hdrop hlog hrt hm hRemoteIk hlog_align hlog_bnd hmcs_drop hmcs_176))
    rfl ?_
  intro envCtx hSymAddr _ hCallConvs hCalls
  refine tripleRatchetFromSess_lowerSoundWith onExit pl ctx envCtx mcs (fun _ => mcs) hcode hven
    (fun _ _ => Nat.le_refl mcs) ?_ ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [tripleRatchetFromSess_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    have hFn := hCalls desc.sym desc.ccId calleeCc sig spec hLk ?_ hCall
    · rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by simpa [trExt, trBaseEnv, trSymAddr, sessionStateRemoteIkSym] using hFn⟩
    · rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hSig
  · intro desc hMem
    rw [hSymAddr]
    simp only [tripleRatchetFromSess_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [trExt, trBaseEnv, trSymAddr]
  · intro desc hMem
    rw [hSymAddr]
    simp only [tripleRatchetFromSess_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    simp [trExt, trBaseEnv, trSymAddr]

/-- Full `AbiCallOk` for `P117` (`trFromSessionStateAtom`) parameterized
by exact `SessionState::remote_identity_key`. -/
public theorem tr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcst3a0 : ctx ⊢ cst3a0 pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off3a0_ptsTo hpl))
  have hmcs_176 : 176 ≤ stackNeed - 496 := by unfold trFromStackNeed at hstack; omega
  have hmcs_drop : 96 + m.freeStackNeed ≤ stackNeed - 496 := by unfold trFromStackNeed at hstack; omega
  have hLinked := tr_prog_linked m statePtr sd (stackNeed - 496) hpl hcore hrat hdrop hlog hrt hm
    hRemoteIk hlog_align hlog_bnd hmcs_drop hmcs_176
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sretV xs =>
    match xs with
    | [stateV, selfV, _, _, _] =>
      ⌜sretV = sretPtr ∧ stateV = statePtr ∧ (selfV.truncate 32 != 0#32) = selfSession ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 264 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa', ∃ₛ sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
      TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ m.Heap pa' sa'
  exact abiCallOk_of_wpProgCall_sret_first (sym := trEntrySym) (ccId := 0) (nArgs := 5) (tp := 0#64)
    hLinked rfl
    (by unfold trFromStackNeed at hstack; simp only [trFromSessionStateSpec, trStackOf, trEntrySym]; omega)
    preFn postFn
    (fun rb => by dsimp only [preFn, aapcs64GprVals, trFromSessionStateSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [postFn, trFromSessionStateSpec]; exact Entails.rfl)
    (fun sretV xs hLen => by
      match xs, hLen with
      | [stateV, selfV, x2V, x3V, x4V], _ =>
        dsimp only [preFn, postFn]
        refine Entails.trans (sepConj_mono_left _ hcst3a0) ?_
        rw [AtomSep.sepConj_comm (cst3a0 pl), AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hsret_eq, hstate_eq, hself, _, hsret264, _, _⟩ => ?_
        subst sretV stateV
        prog_inline
        intro ab habLayout
        change (_ ∗ (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp)) ⊢ _
        rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun hab400 => ?_
        exact Entails.trans (by rw [sepConj_emp]; sep_perm)
          (tr_wp_ok ⟨habLayout, hab400⟩ hsret264 hself hrcs))

/-- Self-contained `AbiCallOk` for `P117` (`trFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
public theorem tr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (trSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P117` (`trFromSessionStateSym`, `hpl.sym_38`). -/
public theorem tr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  exact tr_from_session_state_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `trFromSessionStateSpec` without requiring `ProtocolSessionCoreCtx`. -/
public theorem tr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  have hrem_eq : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet10a.tr_session_after_eq sd with h | h <;> rw [h]
  exact tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => remote_ik_spec_lift_exact hrem_eq hok (hRemoteIkSpec remSret))
    hrcs hlog_align hlog_bnd hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet11
