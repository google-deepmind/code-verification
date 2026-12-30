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
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SessionRecordPromoteDecomp
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord3
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord4
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `SessionRecord::promote_matching_session` ProofLib V5 Contract (`P062`, `Protocol.SessionRecord5`)

Proves the `0-sorry` top-level contracts `session_record_promote_matching_atom_ok` and
`session_record_promote_matching_sym_ok` (`201` insns, `AbiSpec` `100%` `rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`) via ProofLib V5 Tier-0 `MidProg`
(`GeneratedLean.VDec.ProtoV5SessionRecordPromoteDecomp`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId BlockId SymId Val)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx midAllocaRes)
open ProofLib.Arm64.V5 (
  aapcs64GprVals matchGprList
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr
  Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first ptsToU64_to_uninit
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
  subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own VecProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pack_rustVecU8Src ptsToU64_pair_eq memcpy_in_rt
  ofNat64_add_one_ne_zero reloc_ptsTo reloc_pair
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeSessionStructureAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (list_beq_symm)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteMatchingSym promoteMatchingSessionAtom PromoteMatchingResultOwn
  effectiveSessionVersion sessionMatches promoteOldPrev promoteMatchingLoop promoteMatch
  ProtocolSessionRecordCodecs rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
  archive_current_state_inner_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  add_mvn_eq_sub slice_open_for_erase hdr24_join_tail slice_close_after_erase
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevIterNoneWord PrevIterNextOutOwn prevNextStackNeed prevNextSubStack_bounds
  PrevNextBounded prevNextPhys prevNextSlots previousSessionStatesNextSpec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4 (previous_session_states_next_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  PromoteMatchingBounded promoteMatchLoopPhys promoteMatchLoopSlots
  promoteMatchSubStack promoteMatchStackNeed sessionRecordPromoteMatchingSpec
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_333AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_638AtomId
  rNvXs0_NtNtNtCs2kXltWtc1W_4core4iter8adapters3mapINtB5_3MapINtNtNtBb_5slice4iter4IterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENCNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB23_13SessionRecord23previous_session_states0ENtNtNtB9_6traits8iterator8Iterator4nextB27AtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId
)
open GeneratedLean.VDec.ProtoV5SessionRecordPromoteDecomp (
  sessionRecordPromote_ccTable sessionRecordPromote_hints
  sessionRecordPromote_l2 sessionRecordPromote_lowerSoundWith
)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Pure Helpers, Separation-Logic Lemmas, & ProofLib V5 Environment -/

private def gprRegs : List (BitVec 64) → MachineRegs
  | [x0] => { ({} : MachineRegs) with x0 }
  | [x0, x1] => { ({} : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { ({} : MachineRegs) with x0, x1, x2 }
  | _ => {}

private def sretRegs (x8 : BitVec 64) : List (BitVec 64) → MachineRegs
  | [x0, x1, x2, x3] => { ({} : MachineRegs) with x8, x0, x1, x2, x3 }
  | _ => {}

private def p062SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr subtleBlackBoxHpkeSym
  | 1 => pl.atomAddr rNvXs0_NtNtNtCs2kXltWtc1W_4core4iter8adapters3mapINtB5_3MapINtNtNtBb_5slice4iter4IterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENCNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB23_13SessionRecord23previous_session_states0ENtNtNtB9_6traits8iterator8Iterator4nextB27AtomId
  | 2 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureEBGAtomId
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.symAddr "memmove"
  | 5 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 6 => pl.atomAddr rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtomId
  | 7 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_638AtomId
  | 8 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 9 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_333AtomId
  | 10 => pl.symAddr "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed"
  | 11 => pl.atomAddr promoteMatchingSessionAtom.id
  | _ => 0#64

private def p062StackOf (mcs : Nat) : SymId → Nat
  | 11 => 1184 + mcs
  | _ => mcs

private def p062AbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout sessionRecordPromote_hints.frameSize sessionRecordPromote_hints.chunks

private def p062Prog : MidProg :=
  MidProg.add MidProg.empty 11
    { fn := sessionRecordPromote_l2, cc := 0, abPred := p062AbPred }

private theorem p062_l2_allocas : sessionRecordPromote_l2.allocas = [{ size := 1088, align := 16 }] := by
  decide +kernel

private abbrev p062Post_bb (xs rs : List (BitVec 64)) : SepProp :=
  ⌜rs.headD 0#64 = BitVec.zeroExtend 64 (BitVec.truncate 8 (xs.headD 0#64))⌝

private abbrev p062Pre_prevNext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr iterPtr curPtr : BitVec 64)
    (slice : List (List (BitVec 8))) (pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    ⌜x0 = outPtr ∧ x1 = iterPtr ∧ outPtr.toNat + 344 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64 ∧
      24 * slice.length < 2 ^ 63 ∧ curPtr.toNat + 24 * slice.length ≤ 2 ^ 64 ∧
      PrevNextBounded slice ∧ prevNextPhys slice ≤ pa ∧ prevNextSlots slice ≤ sa⌝ ∗
    ptsToUninit outPtr 344 ∗ ptsTo iterPtr .full (leBytes64 curPtr) ∗
    ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * slice.length))) ∗
    RustVecU8SliceOwn m.Block curPtr .full slice ∗ m.Heap pa sa
  | _ => ⌜False⌝

private abbrev p062Pre_dropSS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0] => ⌜x0 = ptr⌝ ∗ SessionStructureOwn m.Block ptr .full sd ∗ m.Heap pa sa
  | _ => ⌜False⌝

private abbrev p062Pre_memcpy (bs : List (BitVec 8)) (n : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, len] =>
    ⌜bs.length = n ∧ n = len.toNat ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n ∗ ptsTo src .full bs
  | _ => ⌜False⌝

private abbrev p062Post_memcpy (bs : List (BitVec 8)) (xs rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, _] => ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜rs.headD 0#64 = dst⌝
  | _ => ⌜False⌝

private abbrev p062Pre_memmove (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    ⌜x0 = base + BitVec.ofNat 64 dstOff ∧ x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + x2.toNat ≤ bufBs.length ∧ srcOff + x2.toNat ≤ bufBs.length ∧
      x2.toNat < 2 ^ 63 ∧ base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo base .full bufBs
  | _ => ⌜False⌝

private abbrev p062Post_memmove (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (xs rs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, _, x2] =>
    ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff x2.toNat)) ∗
    ⌜rs.headD 0#64 = x0⌝
  | _ => ⌜False⌝

private abbrev p062Pre_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz ∗ m.Block ptr sz ∗ m.Heap pa sa
  | _ => ⌜False⌝

private abbrev p062Pre_archive {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0] =>
    ⌜x0 = recPtr ∧ LibsignalBinary.Proofs.Protocol.SessionRecord2.ArchiveCurrBounded curr ∧
      archiveCurrPhys curr ≤ pa ∧ archiveCurrSlots curr ≤ sa⌝ ∗
    SessionRecordRawOwn m.Block recPtr .full prev curr ∗ m.Heap pa sa
  | _ => ⌜False⌝

private def p062Ext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (p062SymAddr pl) sessionRecordPromote_ccTable
  let e1 := e0.withCall 0 1 (mkV4GprSpec 1 1 1 (fun _ => emp) p062Post_bb)
  let e2 := e1.withCallFam 1 2
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × List (List (BitVec 8)) × Nat × Nat) =>
      mkV4GprSpec 2 2 1 (p062Pre_prevNext m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        (fun xs rs => (previousSessionStatesNextSpec m p.1 p.2.1 p.2.2.1 .full p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).post (gprRegs xs) (gprRegs rs)))
  let e3 := e2.withCallFam 2 3
    (fun (p : BitVec 64 × ProtoSessionData × Nat × Nat) =>
      mkV4GprSpec 3 1 0 (p062Pre_dropSS m p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun _ _ => ptsToUninit p.1 344 ∗ m.Heap p.2.2.1 p.2.2.2))
  let e4 := e3.withCallFam 3 4
    (fun (p : List (BitVec 8) × Nat) => mkV4GprSpec 4 3 1 (p062Pre_memcpy p.1 p.2) (p062Post_memcpy p.1))
  let e5 := e4.withCallFam 4 4
    (fun (p : BitVec 64 × List (BitVec 8) × Nat × Nat) =>
      mkV4GprSpec 4 3 1 (p062Pre_memmove p.1 p.2.1 p.2.2.1 p.2.2.2) (p062Post_memmove p.1 p.2.1 p.2.2.1 p.2.2.2))
  let e6 := e5.withCallFam 5 5
    (fun (p : BitVec 64 × Nat × Nat × Nat) =>
      mkV4GprSpec 5 3 0 (p062Pre_dealloc m p.1 p.2.1 p.2.2.1 p.2.2.2) (fun _ _ => m.Heap p.2.2.1 p.2.2.2))
  e6.withCallFam 6 1
    (fun (p : List (List (BitVec 8)) × Option ProtoSessionData × Nat × Nat) =>
      mkV4GprSpec 1 1 1 (p062Pre_archive m recPtr p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun xs rs => (archiveCurrentStateInnerSpec m recPtr p.1 p.2.1 p.2.2.1 p.2.2.2).post (gprRegs xs) (gprRegs rs)))

private theorem p062Ext_symAddr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64) :
    (p062Ext m recPtr).symAddr = p062SymAddr pl := rfl

private theorem p062Ext_call_bb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64) :
    (p062Ext m recPtr).calls 0 1 (mkV4GprSpec 1 1 1 (fun _ => emp) p062Post_bb) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))))))

private theorem p062Ext_call_prevNext {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr outPtr iterPtr curPtr : BitVec 64)
    (slice : List (List (BitVec 8))) (pa sa : Nat) :
    (p062Ext m recPtr).calls 1 2 (mkV4GprSpec 2 2 1 (p062Pre_prevNext m outPtr iterPtr curPtr slice pa sa)
      (fun xs rs => (previousSessionStatesNextSpec m outPtr iterPtr curPtr .full slice pa sa).post (gprRegs xs) (gprRegs rs))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 1 2 _ (outPtr, iterPtr, curPtr, slice, pa, sa))))))

private theorem p062Ext_call_dropSS {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr ptr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    (p062Ext m recPtr).calls 2 3 (mkV4GprSpec 3 1 0 (p062Pre_dropSS m ptr sd pa sa)
      (fun _ _ => ptsToUninit ptr 344 ∗ m.Heap pa sa)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 3 _ (ptr, sd, pa, sa)))))

private theorem p062Ext_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) :
    (p062Ext m recPtr).calls 3 4 (mkV4GprSpec 4 3 1 (p062Pre_memcpy bs n) (p062Post_memcpy bs)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 3 4 _ (bs, n))))

private theorem p062Ext_call_memmove {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) :
    (p062Ext m recPtr).calls 4 4 (mkV4GprSpec 4 3 1
      (p062Pre_memmove base bufBs dstOff srcOff) (p062Post_memmove base bufBs dstOff srcOff)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 4 4 _ (base, bufBs, dstOff, srcOff)))

private theorem p062Ext_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr ptr : BitVec 64) (sz pa sa : Nat) :
    (p062Ext m recPtr).calls 5 5 (mkV4GprSpec 5 3 0 (p062Pre_dealloc m ptr sz pa sa) (fun _ _ => m.Heap pa sa)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 5 5 _ (ptr, sz, pa, sa))

private theorem p062Ext_call_archive {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) :
    (p062Ext m recPtr).calls 6 1 (mkV4GprSpec 1 1 1 (p062Pre_archive m recPtr prev curr pa sa)
      (fun xs rs => (archiveCurrentStateInnerSpec m recPtr prev curr pa sa).post (gprRegs xs) (gprRegs rs))) :=
  Arm64EnvCtx.withCallFam_self _ 6 1 _ (prev, curr, pa, sa)

private theorem p062Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (recPtr : BitVec 64) (mcs : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hprev_le : prevNextStackNeed m ≤ mcs) (harch_le : archiveStackNeed m ≤ mcs)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (p062Ext m recPtr) (p062StackOf mcs) .sysv := by
  have hdrop_le : 128 + m.freeStackNeed ≤ mcs := by
    have h2 := (prevNextSubStack_bounds m).2.2.2.1; unfold prevNextStackNeed at hprev_le; omega
  have hfree_le : m.freeStackNeed ≤ mcs := by omega
  have hbb_le : 16 ≤ mcs := by unfold prevNextStackNeed at hprev_le; omega
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (p062SymAddr pl) sessionRecordPromote_ccTable) (p062StackOf mcs) .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 1) (nRets := 1)
    (preFn := fun _ => emp) (postFn := p062Post_bb) h0 (by rfl)
    (by dsimp only [subtleBlackBoxU8Spec, p062StackOf]; exact hbb_le)
    (fun _ => by dsimp only [aapcs64GprVals, subtleBlackBoxU8Spec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, subtleBlackBoxU8Spec, List.headD]; exact Entails.rfl) hbb
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × BitVec 64 × List (List (BitVec 8)) × Nat × Nat)
    (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => previousSessionStatesNextSpec m p.1 p.2.1 p.2.2.1 .full p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := fun p => p062Pre_prevNext m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (postFn := fun p xs rs => (previousSessionStatesNextSpec m p.1 p.2.1 p.2.2.1 .full p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).post (gprRegs xs) (gprRegs rs))
    h1 (by rfl) (fun _ => by dsimp only [previousSessionStatesNextSpec, p062StackOf]; exact hprev_le)
    (fun _ _ => by dsimp only [aapcs64GprVals, previousSessionStatesNextSpec, ptsToU64]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [aapcs64GprVals, gprRegs, previousSessionStatesNextSpec]; exact Entails.rfl)
    (fun p => previous_session_states_next_atom_ok m codecs p.1 p.2.1 p.2.2.1 .full p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 h169_nz hpl halloc hsess hro hfmt hrt hm)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × ProtoSessionData × Nat × Nat) (sym := 2) (ccId := 3) (nArgs := 1) (nRets := 0)
    (abiSpec := fun p => dropGlueSessionStructureSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := fun p => p062Pre_dropSS m p.1 p.2.1 p.2.2.1 p.2.2.2)
    (postFn := fun p _ _ => ptsToUninit p.1 344 ∗ m.Heap p.2.2.1 p.2.2.2)
    h2 (by rfl) (fun _ => by dsimp only [dropGlueSessionStructureSpec, p062StackOf]; exact hdrop_le)
    (fun _ _ => by dsimp only [aapcs64GprVals, dropGlueSessionStructureSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [aapcs64GprVals, dropGlueSessionStructureSpec]; exact Entails.rfl)
    (fun p => drop_glue_session_structure_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl halloc hrt hm)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := List (BitVec 8) × Nat) (sym := 3) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => memcpyUninitSpec .full p.1)
    (preFn := fun p => p062Pre_memcpy p.1 p.2) (postFn := fun p => p062Post_memcpy p.1)
    h3 (by rfl) (fun _ => by dsimp only [memcpyUninitSpec, p062StackOf]; exact Nat.zero_le _)
    (fun p rb => by
      change (⌜p.1.length = p.2 ∧ p.2 = rb.x2.toNat ∧ rb.x0.toNat + p.2 ≤ 2 ^ 64 ∧ rb.x1.toNat + p.2 ≤ 2 ^ 64⌝ ∗
        ptsToUninit rb.x0 p.2 ∗ ptsTo rb.x1 .full p.1) ⊢ _
      dsimp only [memcpyUninitSpec]; ipm enter as [pure hp, [hd, hs]]
      obtain ⟨h1, h2, h3, h4⟩ := hp; rw [← h1] at h2 h3 h4 ⊢; rw [← h2]
      ipm goal split; · exact ⟨rfl, h3, h4⟩
      ipm frame)
    (fun _ _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec, List.headD]; exact Entails.rfl)
    (fun p => memcpy_in_rt .full p.1 hpl hrt)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × List (BitVec 8) × Nat × Nat) (sym := 4) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
    (preFn := fun p => p062Pre_memmove p.1 p.2.1 p.2.2.1 p.2.2.2)
    (postFn := fun p => p062Post_memmove p.1 p.2.1 p.2.2.1 p.2.2.2)
    h4 (by rfl) (fun _ => by dsimp only [memmoveInBufSpec, p062StackOf]; exact Nat.zero_le _)
    (fun _ _ => by dsimp only [aapcs64GprVals, memmoveInBufSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [aapcs64GprVals, memmoveInBufSpec, List.headD]; exact Entails.rfl)
    (fun p => hmemmove p.1 p.2.1 p.2.2.1 p.2.2.2)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × Nat × Nat × Nat) (sym := 5) (ccId := 5) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := fun p => p062Pre_dealloc m p.1 p.2.1 p.2.2.1 p.2.2.2)
    (postFn := fun p _ _ => m.Heap p.2.2.1 p.2.2.2)
    h5 (by rfl) (fun _ => by dsimp only [freeBlockNoRefundSpec, p062StackOf]; exact hfree_le)
    (fun _ _ => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
    (fun p => dealloc_no_refund_in_runtime_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := List (List (BitVec 8)) × Option ProtoSessionData × Nat × Nat)
    (sym := 6) (ccId := 1) (nArgs := 1) (nRets := 1)
    (abiSpec := fun p => archiveCurrentStateInnerSpec m recPtr p.1 p.2.1 p.2.2.1 p.2.2.2)
    (preFn := fun p => p062Pre_archive m recPtr p.1 p.2.1 p.2.2.1 p.2.2.2)
    (postFn := fun p xs rs => (archiveCurrentStateInnerSpec m recPtr p.1 p.2.1 p.2.2.1 p.2.2.2).post (gprRegs xs) (gprRegs rs))
    h6 (by rfl) (fun _ => by dsimp only [archiveCurrentStateInnerSpec, p062StackOf]; exact harch_le)
    (fun _ _ => by dsimp only [aapcs64GprVals, archiveCurrentStateInnerSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [aapcs64GprVals, gprRegs, archiveCurrentStateInnerSpec]; exact Entails.rfl)
    (fun p => archive_current_state_inner_atom_ok m codecs hmemmove recPtr p.1 p.2.1 p.2.2.1 p.2.2.2
      hrec_nz hrec_al hpl halloc hsess hrt hm)

private theorem p062Prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (recPtr : BitVec 64) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hExt : Arm64ExtSound onExit ctx (p062Ext m recPtr) (p062StackOf mcs) .sysv) :
    Arm64ProgLinked onExit ctx p062Prog (p062Ext m recPtr) (p062StackOf mcs) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteMatchingSessionAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers promoteMatchingSessionAtom.id off))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx hSym _ _ hEnv => ?_
  refine sessionRecordPromote_lowerSoundWith onExit pl ctx envCtx mcs
    (fun d => p062StackOf mcs d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp only [sessionRecordPromote_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
  · intro desc calleeCc sig spec hd hLk hSig hCall
    simp only [sessionRecordPromote_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨rfl, ?_⟩
      simpa only [p062Ext_symAddr, LinkPlacement.resolveTarget_atom_zero,
        LinkPlacement.resolveTarget_sym_zero, p062SymAddr, subtleBlackBoxHpkeSym] using hEnv _ _ calleeCc sig spec hLk hSig hCall
  · intro desc hd
    simp only [sessionRecordPromote_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
    · rw [hSym, p062Ext_symAddr]
      simp only [p062SymAddr, LinkPlacement.resolveTarget_atom_zero]

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  AtomSep.stackFrame_ptsTo_to_uninit_len hlen

private theorem forget_u64 (p v : BitVec 64) : ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  ptsToU64_to_uninit p v

private theorem forget_vec_hdr (p v0 v1 v2 : BitVec 64) :
    (ptsTo p .full (leBytes64 v0) ∗ ptsTo (p + 8#64) .full (leBytes64 v1) ∗
      ptsTo (p + 16#64) .full (leBytes64 v2)) ⊢ |==> ptsToUninit p 24 := by
  ipm enter as [h0, [h1, h2]]
  ipm update u0 consuming h0 by forget_u64 p v0
  ipm update u1 consuming h1 by forget_u64 (p + 8#64) v1
  ipm update u2 consuming h2 by forget_u64 (p + 16#64) v2
  ipm update intro
  ipm have u01 consuming [u0, u1] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel : 8 + 8 = 16)
  ipm have u consuming [u01, u2] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel : 16 + 8 = 24)
  ipm goal exact u

private theorem forget_vec_hdr_off (a : BitVec 64) (off : BitVec 64) (v0 v1 v2 : BitVec 64) :
    (ptsTo (a + off) .full (leBytes64 v0) ∗ ptsTo (a + (off + 8#64)) .full (leBytes64 v1) ∗
      ptsTo (a + (off + 16#64)) .full (leBytes64 v2)) ⊢ |==> ptsToUninit (a + off) 24 := by
  rw [show a + (off + 8#64) = (a + off) + 8#64 by bv_omega,
      show a + (off + 16#64) = (a + off) + 16#64 by bv_omega]
  exact forget_vec_hdr (a + off) v0 v1 v2

private theorem forget_vec_buf (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  ipm enter as [hbs, hu]
  ipm update hu1 consuming hbs by forget_ptsTo rfl
  ipm update intro
  ipm have hall consuming [hu1, hu] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega : bs.length + (cap - bs.length) = cap)
  ipm goal exact hall

private theorem unpack_vec_u8 (blk : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own blk p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (p + 8#64) .full (leBytes64 buf) ∗
        ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp
         else ptsTo buf .full bs ∗
           ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ blk buf cap) := by
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl

private def P062SessionTailRest (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block q dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (q + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (q + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (q + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (q + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (q + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (q + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (q + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (q + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (q + 0x13c#64) dq sd.localRegistrationId

private theorem sessionTail320_focus_abk_ver (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionTail320Own block q dq sd =
      (RustVecU8Own block (q + 0x48#64) dq sd.aliceBaseKey ∗
        ptsToU32 (q + 0x130#64) dq sd.sessionVersion ∗
        P062SessionTailRest block q dq sd) := by
  dsimp only [SessionTail320Own, P062SessionTailRest]; sep_perm

private theorem ofNat64_add_two_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 2#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; bv_omega

private theorem ofNat64_add_one {n : Nat} :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  bv_omega

private theorem decodeLE64_leBytes64 (v : BitVec 64) :
    ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w64 (List.take 8 (List.drop 0 (leBytes64 v))) =
      .int .w64 v := by
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (AtomSep.Pure.leBytes64_length v))]
  exact ProofLib.Core.V5.val_decodeLE_leBytes64 v

private theorem split_sret16 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 16 ⊢
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7 := by
  ipm enter as h
  ipm have [h0, h8] consuming h by AtomSep.IPM.ptsToUninit_slice0 (total := 16) 8 (by decide +kernel)
  ipm have [h8a, h9] consuming h8 by AtomSep.IPM.ptsToUninit_slice0 (total := 8) 1 (by decide +kernel)
  rw [show sretPtr + 9#64 = (sretPtr + 8#64) + 1#64 by bv_omega]
  ipm frame

private theorem split_400 (a : BitVec 64) :
    ptsToUninit (a + 400#64) 336 ⊢
      ptsToUninit (a + 400#64) 320 ∗ ptsToUninit (a + 720#64) 16 := by
  ipm enter as h
  ipm have [h0, h1] consuming h by AtomSep.IPM.ptsToUninit_slice0 (total := 336) 320 (by decide +kernel)
  rw [show a + 720#64 = (a + 400#64) + 320#64 by bv_omega]
  ipm frame

private theorem join_400 (a : BitVec 64) :
    (ptsToUninit (a + 400#64) 320 ∗ ptsToUninit (a + 720#64) 16) ⊢
      ptsToUninit (a + 400#64) 336 :=
  AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) (by decide +kernel)

private theorem p062_pack_vec (blk : BitVec 64 → Nat → SepProp) (p buf : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (p + 8#64) .full (leBytes64 buf) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ blk buf cap) ⊢
      RustVecU8Own blk p .full bs := by
  simpa only [↓reduceIte, ptsToU64] using pack_rustVecU8Src (block := blk) (ptr := p) (bufPtr := buf) (dq := .full) hp

private theorem p062_pack_ss736 (blk : BitVec 64 → Nat → SepProp) (a sBuf : BitVec 64)
    (sCap : Nat) (sd : ProtoSessionData)
    (hs344 : (a + 736#64).toNat + 344 ≤ 2 ^ 64) (hs24 : (a + 736#64).toNat + 24 ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64) :
    (ptsTo (a + 736#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (a + 744#64) .full (leBytes64 sBuf) ∗
      ptsTo (a + 752#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         blk sBuf sCap) ∗
      RustVecU8Own blk ((a + 760#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (a + 1064#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest blk (a + 760#64) .full sd) ⊢
    SessionStructureOwn blk (a + 736#64) .full sd := by
  have htail_focus := sessionTail320_focus_abk_ver blk (a + 760#64) .full sd
  ipm enter as [x0, [x1, [x2, [x3, [x4, [x5, x6]]]]]]
  rw [sessionStructure_eq_head_tail320, show (a + 736#64) + 0x18#64 = a + 760#64 by bv_omega,
      htail_focus, show (a + 760#64) + 0x130#64 = a + 1064#64 by bv_omega]
  ipm goal split; · exact hs344
  ipm goal split right [x4, x5, x6]; swap; · dsimp only [ptsToU32]; ipm frame
  ipm goal apply by p062_pack_vec blk (a + 736#64) sBuf sCap sd.localIdentityPublic ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm frame

private def P062StepOut (block : BitVec 64 → Nat → SepProp) (ab0 headWord : BitVec 64) :
    Option ProtoSessionData → SepProp
  | none =>
    ⌜headWord = vecNoneNicheWord⌝ ∗ PrevIterNextOutOwn block (ab0 + 736#64) (some none)
  | some sd =>
    ∃ₛ sCap : Nat, ∃ₛ sBuf : BitVec 64,
      ⌜headWord = BitVec.ofNat 64 sCap ∧
        (ab0 + 736#64).toNat + 344 ≤ 2 ^ 64 ∧ (ab0 + 736#64).toNat + 24 ≤ 2 ^ 64 ∧
        sd.localIdentityPublic.length ≤ sCap ∧ sCap < 2 ^ 63 ∧
        sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
      ptsTo (ab0 + 736#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (ab0 + 744#64) .full (leBytes64 sBuf) ∗
      ptsTo (ab0 + 752#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (sCap - sd.localIdentityPublic.length) ∗ block sBuf sCap) ∗
      SessionTail320Own block (ab0 + 760#64) .full sd

private theorem p062_prevNext_to_stepOut (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) (raw : List (BitVec 8)) :
    PrevIterNextOutOwn block (ab0 + 736#64) (some (decodeSessionStructureAt 100 raw)) ⊢
      ∃ₛ headWord : BitVec 64, ⌜(headWord + 2#64 == 0#64) = false⌝ ∗
        ptsTo (ab0 + 736#64) .full (leBytes64 headWord) ∗
        (ptsTo (ab0 + 736#64) .full (leBytes64 headWord) -∗
          P062StepOut block ab0 headWord (decodeSessionStructureAt 100 raw)) := by
  cases hdec : decodeSessionStructureAt 100 raw with
  | none =>
    dsimp only [PrevIterNextOutOwn, P062StepOut, ptsToU64]
    ipm enter as ⟨pure sPtr, pure sBs, pure tail320, pure hsPure, h736, h744, h752, h760, hstr⟩
    ipm goal exists vecNoneNicheWord; ipm goal split; · decide +kernel
    ipm goal split left [h736]; · ipm goal exact h736
    ipm intro h736; ipm goal split; · rfl
    ipm goal exists sPtr, sBs, tail320; ipm goal split; · exact hsPure
    ipm frame
  | some sd =>
    dsimp only [PrevIterNextOutOwn, P062StepOut]
    ipm enter as h736Out
    ipm have [pure hs344, [hli, htail]] consuming h736Out by
      Entails.of_eq (sessionStructure_eq_head_tail320 block (ab0 + 736#64) .full sd)
    ipm have ⟨pure sCap, pure sBuf, pure hsPure, h736, h744, h752, hsRest⟩ consuming hli by
      unpack_vec_u8 block (ab0 + 736#64) sd.localIdentityPublic
    obtain ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩ := hsPure
    ipm goal exists (BitVec.ofNat 64 sCap); ipm goal split; · exact ofNat64_add_two_ne_zero hs63
    ipm goal split left [h736]; · ipm goal exact h736
    ipm intro h736
    ipm goal exists sCap, sBuf; ipm goal split; · exact ⟨rfl, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
    rw [show (ab0 + 736#64) + 8#64 = ab0 + 744#64 by bv_omega,
        show (ab0 + 736#64) + 16#64 = ab0 + 752#64 by bv_omega,
        show (ab0 + 736#64) + 0x18#64 = ab0 + 760#64 by bv_omega]; ipm frame

/-! ## 2. Factored Context (`P062Ctx`) & Block-Level V5 Setup -/

private structure P062Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) where
  ab : AllocaId → BitVec 64
  sretPtr : BitVec 64
  pad7 : List (BitVec 8)
  recPtr : BitVec 64
  bkPtr : BitVec 64
  dqBk : Dfrac
  prev : List (List (BitVec 8))
  curr : Option ProtoSessionData
  ver : Nat
  bkBs : List (BitVec 8)
  pa : Nat
  sa : Nat
  pn : Nat
  sln : Nat
  sn : Nat
  hpad7 : pad7.length = 7
  hrec_nz : recPtr ≠ 0#64
  hrec_al : recPtr.toNat % 8 = 0
  hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64
  hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64
  hbk63 : bkBs.length < 2 ^ 63
  hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64
  hab0 : (ab 0).toNat + 1088 ≤ 2 ^ 64
  hbnd_all : PromoteMatchingBounded prev curr
  hpn : promoteMatchLoopPhys curr prev ≤ pn
  hsln : promoteMatchLoopSlots curr prev ≤ sln
  hsn : promoteMatchStackNeed m ≤ sn

private structure P062PrevBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : P062Ctx m) where
  bufPtr : BitVec 64
  pCap : Nat
  hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64
  hpLe : c.prev.length ≤ pCap
  hp63 : pCap < 2 ^ 63
  hp24c : 24 * pCap < 2 ^ 63
  hpNe : bufPtr ≠ 0#64
  hpAl : bufPtr.toNat % 8 = 0
  hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64

private structure P062HeadVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : P062Ctx m) (sd : ProtoSessionData) where
  sBuf : BitVec 64
  sCap : Nat
  hs344 : (c.ab 0 + 736#64).toNat + 344 ≤ 2 ^ 64
  hs24 : (c.ab 0 + 736#64).toNat + 24 ≤ 2 ^ 64
  hsLe : sd.localIdentityPublic.length ≤ sCap
  hs63 : sCap < 2 ^ 63
  hsNe : sBuf ≠ 0#64
  hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64

private structure P062Step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : P062Ctx m) (pb : P062PrevBuf c) where
  paCur : Nat
  saCur : Nat
  idx : Nat
  raw : List (BitVec 8)
  rem : List (List (BitVec 8))
  hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem
  hidx : idx < c.prev.length
  hpa_arch : archiveCurrPhys c.curr ≤ paCur
  hsa_arch : archiveCurrSlots c.curr ≤ saCur
  hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr
  hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr
  hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem)

section P062Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} (c : P062Ctx m)

private abbrev P062Ctx.resOwn : SepProp :=
  match promoteMatch c.prev c.curr c.ver c.bkBs with
  | some (matched, prev', curr') =>
    PromoteMatchingResultOwn c.sretPtr (some matched) ∗
    SessionRecordRawOwn m.Block c.recPtr .full prev' curr'
  | none =>
    ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
      PromoteMatchingResultOwn c.sretPtr none ∗
      SessionRecordRawOwn m.Block c.recPtr .full prev' curr'

private def P062Ctx.postFn : SepProp :=
  ∃ₛ pa' sa' : Nat, ⌜c.pa - c.pn ≤ pa' ∧ c.sa - c.sln ≤ sa'⌝ ∗
    c.resOwn ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap pa' sa'

private def P062Ctx.retPost : List Val → SepProp := fun rets =>
  |==> (midAllocaRes arm64V4Arch.logic sessionRecordPromote_l2.allocas c.ab ∗
    matchGprList 0 rets fun _ => c.postFn)

private instance instElimBupdRetPost (rets : List Val) :
    @AtomSep.IPM.ElimBupd SepProp _ (c.retPost rets) :=
  ⟨by dsimp only [P062Ctx.retPost]; exact Entails.of_eq (AtomSep.bupd_trans _)⟩

private abbrev P062Ctx.sretSlot : SepProp :=
  ptsToUninit c.sretPtr 8 ∗ ptsToUninit (c.sretPtr + 8#64) 1 ∗
  ptsTo (c.sretPtr + 9#64) .full c.pad7

private abbrev P062Ctx.mbc : MidBlockCtx arm64V4Arch .erased :=
  { prog := p062Prog
    ext := p062Ext m c.recPtr
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := sessionRecordPromote_l2
    ab := c.ab
    post := c.retPost
    tailPost := c.retPost }

private abbrev P062Ctx.wp (blk : BlockId) (args : List Val) : SepProp :=
  c.mbc.wpBlk blk args

private abbrev P062Ctx.spillsB0 : SepProp :=
  ptsTo (c.ab 0) .full (leBytes64 0#64) ∗
  ptsToUninit (c.ab 0 + 8#64) 40 ∗
  ptsTo (c.ab 0 + 48#64) .full (leBytes64 c.bkPtr)

private abbrev P062Ctx.spillsB11 (pb : P062PrevBuf c) : SepProp :=
  ptsTo (c.ab 0) .full (leBytes64 0#64) ∗
  ptsTo (c.ab 0 + 8#64) .full (leBytes64 (c.recPtr + 24#64)) ∗
  ptsTo (c.ab 0 + 16#64) .full (leBytes64 pb.bufPtr) ∗
  ptsTo (c.ab 0 + 24#64) .full (leBytes64 c.recPtr) ∗
  ptsTo (c.ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
  ptsTo (c.ab 0 + 40#64) .full (leBytes64 c.sretPtr) ∗
  ptsTo (c.ab 0 + 48#64) .full (leBytes64 c.bkPtr)

private abbrev P062Ctx.iterStk (pb : P062PrevBuf c) (idx idxW : Nat) : SepProp :=
  ptsTo (c.ab 0 + 56#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
  ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
  ptsTo (c.ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 idxW)) ∗
  ptsToUninit (c.ab 0 + 80#64) 320 ∗
  ptsToUninit (c.ab 0 + 400#64) 336

private abbrev P062Ctx.headMem (sd : ProtoSessionData) (hv : P062HeadVec c sd) : SepProp :=
  ptsTo (c.ab 0 + 736#64) .full (leBytes64 (BitVec.ofNat 64 hv.sCap)) ∗
  ptsTo (c.ab 0 + 744#64) .full (leBytes64 hv.sBuf) ∗
  ptsTo (c.ab 0 + 752#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
  (if hv.sCap = 0 then emp
   else ptsTo hv.sBuf .full sd.localIdentityPublic ∗
     ptsToUninit (hv.sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
       (hv.sCap - sd.localIdentityPublic.length) ∗ m.Block hv.sBuf hv.sCap)

private abbrev P062Ctx.recTail (pb : P062PrevBuf c) (idx : Nat)
    (rem : List (List (BitVec 8))) (pa sa : Nat) : SepProp :=
  ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
  ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
  (if pb.pCap = 0 then emp
   else RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
     RustVecU8SliceOwn m.Block (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem ∗
     ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pb.pCap - c.prev.length)) ∗
     m.Block pb.bufPtr (24 * pb.pCap)) ∗
  OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
  c.sretSlot ∗ m.Heap pa sa

private theorem p062_forget_spillsB0 :
    c.spillsB0 ⊢ |==> ptsToUninit (c.ab 0) 56 := by
  ipm enter as [h0, [h8, h48]]
  ipm update u0 consuming h0 by forget_u64 (c.ab 0) 0#64
  ipm update u48 consuming h48 by forget_u64 (c.ab 0 + 48#64) c.bkPtr
  ipm update intro
  ipm have u0_48 consuming [u0, h8] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel : 8 + 40 = 48)
  ipm have u0_56 consuming [u0_48, u48] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel : 48 + 8 = 56)
  ipm goal exact u0_56

private theorem p062_forget_spillsB11 (pb : P062PrevBuf c) :
    c.spillsB11 pb ⊢ |==> ptsToUninit (c.ab 0) 56 := by
  ipm enter as [h0, [h8, [h16, [h24, [h32, [h40, h48]]]]]]
  ipm update u0_24 consuming [h0, h8, h16] by forget_vec_hdr (c.ab 0) _ _ _
  ipm update u24_48 consuming [h24, h32, h40] by forget_vec_hdr_off (c.ab 0) 24#64 _ _ _
  ipm update u48 consuming h48 by forget_u64 (c.ab 0 + 48#64) c.bkPtr
  ipm update intro
  ipm have u0_48 consuming [u0_24, u24_48] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel : 24 + 24 = 48)
  ipm have u0_56 consuming [u0_48, u48] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel : 48 + 8 = 56)
  ipm goal exact u0_56

private theorem p062_join_ab0_1032 (a : BitVec 64) :
    (ptsToUninit (a + 56#64) 24 ∗ ptsToUninit (a + 80#64) 320 ∗ ptsToUninit (a + 400#64) 336 ∗
      ptsToUninit (a + 736#64) 8 ∗ ptsToUninit (a + 744#64) 336 ∗ ptsToUninit (a + 1080#64) 8) ⊢
    ptsToUninit (a + 56#64) 1032 := by
  ipm enter as [h0, [h1, [h2, [h3, [h4, h5]]]]]
  ipm have m1 consuming [h0, h1] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 80#64) (by bv_omega) (by decide +kernel : 24 + 320 = 344)
  ipm have m2 consuming [m1, h2] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 400#64) (by bv_omega) (by decide +kernel : 344 + 336 = 680)
  ipm have m3 consuming [m2, h3] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 736#64) (by bv_omega) (by decide +kernel : 680 + 8 = 688)
  ipm have m4 consuming [m3, h4] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 744#64) (by bv_omega) (by decide +kernel : 688 + 336 = 1024)
  ipm have m5 consuming [m4, h5] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 1080#64) (by bv_omega) (by decide +kernel : 1024 + 8 = 1032)
  ipm goal exact m5

private theorem p062_join_ab0_56_1032 :
    (ptsToUninit (c.ab 0) 56 ∗ ptsToUninit (c.ab 0 + 56#64) 1032) ⊢ ptsToUninit (c.ab 0) 1088 :=
  AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by decide +kernel)

private theorem p062_pack_rec_gen (pb : P062PrevBuf c) (prev' : List (List (BitVec 8)))
    (hle' : prev'.length ≤ pb.pCap) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev'.length)) ∗
      (if pb.pCap = 0 then emp
       else RustVecU8SliceOwn m.Block pb.bufPtr .full prev' ∗
         ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * prev'.length)) (24 * (pb.pCap - prev'.length)) ∗
         m.Block pb.bufPtr (24 * pb.pCap)) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr) ⊢
      SessionRecordRawOwn m.Block c.recPtr .full prev' c.curr := by
  ipm enter as [r0, [r1, [r2, [r3, r4]]]]
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  ipm goal split; · exact c.hrec368
  ipm goal split right [r4]; swap; · ipm goal exact r4
  ipm goal exists pb.pCap, pb.bufPtr; simp only [↓reduceIte]
  ipm goal split; · exact ⟨pb.hhdr24, hle', pb.hp63, pb.hp24c, pb.hpNe, pb.hpAl, pb.hpBnd⟩
  ipm frame

private theorem p062_pack_rec (pb : P062PrevBuf c) (prev' : List (List (BitVec 8)))
    (hle' : prev'.length ≤ pb.pCap) (hne0 : pb.pCap ≠ 0) :
    (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev'.length)) ∗
      RustVecU8SliceOwn m.Block pb.bufPtr .full prev' ∗
      ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * prev'.length)) (24 * (pb.pCap - prev'.length)) ∗
      m.Block pb.bufPtr (24 * pb.pCap) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr) ⊢
      SessionRecordRawOwn m.Block c.recPtr .full prev' c.curr := by
  have h := p062_pack_rec_gen c pb prev' hle'
  simpa only [hne0, ↓reduceIte, AtomSep.sepConj_assoc] using h

private theorem p062_join_prev (pb : P062PrevBuf c) (idx : Nat) (rem : List (List (BitVec 8)))
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length) :
    (RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
      RustVecU8SliceOwn m.Block (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem) ⊢
      RustVecU8SliceOwn m.Block pb.bufPtr .full c.prev := by
  have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) rem pb.bufPtr
    (by have := pb.hpLe; have := pb.hp24c; rw [htake_len]; omega)
  rw [htake_len, ← hprev_eq] at ha; exact Entails.of_eq ha.symm

private theorem p062_return_32 (paCur saCur : Nat)
    (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur) :
    (c.resOwn ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗
      ptsToUninit (c.ab 0) 1088) ⊢
    c.wp 32 [] := by
  prog_enter
  prog_steps
  dsimp only [P062Ctx.retPost]
  rw [p062_l2_allocas]
  dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, matchGprList, P062Ctx.postFn]
  ipm enter as [hres, [hbk, [hheap, hab0]]]
  ipm update intro
  ipm goal split left [hab0]
  · ipm goal split; · exact c.hab0
    ipm goal split left [hab0]; · ipm goal exact hab0
    ipm goal pure
  · ipm goal exists paCur, saCur; ipm goal split; · exact ⟨hpa, hsa⟩
    ipm frame

private theorem p062_ret_bool (b : Bool) (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData)
    (paCur saCur : Nat) (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (b, prev', curr')) :
    (ptsTo c.sretPtr .full (leBytes64 0#64) ∗
      ptsTo (c.sretPtr + 8#64) .full [if b then 1#8 else 0#8] ∗
      ptsTo (c.sretPtr + 9#64) .full c.pad7 ∗
      SessionRecordRawOwn m.Block c.recPtr .full prev' curr' ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗ ptsToUninit (c.ab 0) 1088) ⊢
    c.wp 32 [] := by
  ipm enter as [hs0, [hs8, [hs9, [hrec, [hbk, [hheap, hab0]]]]]]
  ipm goal apply by p062_return_32 c paCur saCur hpa hsa
  dsimp only [P062Ctx.resOwn]; rw [hpm]; dsimp only [PromoteMatchingResultOwn, ptsToU64, ptsToU8]
  ipm goal split right [hbk, hheap, hab0]; swap; · ipm frame
  ipm goal split right [hrec]; swap; · ipm goal exact hrec
  ipm goal exists c.pad7; ipm goal split; · exact ⟨c.hsret16, c.hpad7⟩
  ipm frame

private theorem p062_forget_ab56_iter (w56 w64 w72 w736 : BitVec 64) :
    (ptsTo (c.ab 0 + 56#64) .full (leBytes64 w56) ∗
      ptsTo (c.ab 0 + 64#64) .full (leBytes64 w64) ∗
      ptsTo (c.ab 0 + 72#64) .full (leBytes64 w72) ∗
      ptsToUninit (c.ab 0 + 80#64) 320 ∗ ptsToUninit (c.ab 0 + 400#64) 336 ∗
      ptsTo (c.ab 0 + 736#64) .full (leBytes64 w736) ∗
      ptsToUninit (c.ab 0 + 744#64) 336 ∗ ptsToUninit (c.ab 0 + 1080#64) 8) ⊢
    |==> ptsToUninit (c.ab 0 + 56#64) 1032 := by
  ipm enter as [h56, [h64, [h72, [h80, [h400, [h736, [h744, h1080]]]]]]]
  ipm update u56_24 consuming [h56, h64, h72] by forget_vec_hdr_off (c.ab 0) 56#64 _ _ _
  ipm update u736 consuming h736 by forget_u64 (c.ab 0 + 736#64) _
  ipm update intro
  ipm have hab56 consuming [u56_24, h80, h400, u736, h744, h1080] by p062_join_ab0_1032 (c.ab 0)
  ipm goal exact hab56

private theorem p062_exhausted_12 (pb : P062PrevBuf c) (Q : SepProp)
    (hQ : Q ⊢ |==> ptsToUninit (c.ab 0 + 56#64) 1032) (paCur saCur : Nat)
    (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (false, c.prev, c.curr)) :
    (c.sretSlot ∗ SessionRecordRawOwn m.Block c.recPtr .full c.prev c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗
      c.spillsB11 pb ∗ Q) ⊢
    c.wp 12 [] := by
  ipm enter as [[hs0, [hs8, hs9]], [hrec, [hbk, [hheap, [hsp, hq]]]]]
  ipm have [h0, [h8, [h16, [h24, [h32, [h40, h48]]]]]] from hyp hsp
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm update u56 consuming [h0, h8, h16, h24, h32, h40, h48] by p062_forget_spillsB11 c pb
  ipm update hab56 consuming hq by hQ
  ipm have hab0 consuming [u56, hab56] by p062_join_ab0_56_1032 c
  ipm goal apply by p062_ret_bool c false c.prev c.curr paCur saCur hpa hsa hpm
  ipm frame

/-! ## 3. Constant-Time Byte-Slice Loops (`B5` and `B22`) -/

private theorem p062_ct_acc_bv (acc : Bool) (a b : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 8
            (BitVec.zeroExtend 64
              (if (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true
               then 0#32 else 1#32)))) &&&
        BitVec.truncate 32 (if acc then 1#64 else 0#64)) =
      (if (acc && (a == b)) then 1#64 else 0#64) := by
  by_cases h : a = b
  · subst h; cases acc <;> simp
  · have hne : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := by bv_omega
    simp only [bne_iff_ne.mpr hne, beq_false_of_ne h, ↓reduceIte, Bool.and_false]
    cases acc <;> decide +kernel

private theorem p062_ct_loop_b5 (e0 e1 e2 e3 e4 : Val) (R : SepProp) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 → pAbk.toNat + ys.length ≤ 2 ^ 64 →
      ((ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R) ⊢
        c.wp 6 [e0, e1, e2, e3, .int .w64 (if (acc && (xs == ys)) then 1#64 else 0#64), e4]) →
      (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R) ⊢
        c.wp 5 [e0, e1, e2, e3, .int .w64 (if acc then 1#64 else 0#64), e4,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 pAbk, .int .w64 pBk]
  | [], _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, _ => by
    intro hlen hlt64 hbndA hbndB hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hspA : ptsTo pBk c.dqBk (a :: xs') = (ptsTo pBk c.dqBk [a] ∗ ptsTo (pBk + 1#64) c.dqBk xs') := by
      change ptsTo pBk c.dqBk ([a] ++ xs') = _; rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hspB : ptsTo pAbk .full (b :: ys') = (ptsTo pAbk .full [b] ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _; rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    ipm enter as [hA, [hB, hR]]
    ipm have [ha, hA'] consuming hA by Entails.of_eq hspA
    ipm have [hb, hB'] consuming hB by Entails.of_eq hspB
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => r0)
    ipm have pure hr0 from hyp H
    dsimp only [List.headD] at hr0
    v5_ipm_do prog_steps_block
    have hr0' : BitVec.zeroExtend 64 (BitVec.truncate 32 r0 &&& BitVec.truncate 32 (if acc then 1#64 else 0#64)) =
        (if (acc && (a == b)) then 1#64 else 0#64) := by rw [hr0]; exact p062_ct_acc_bv acc a b
    rcases xs' with _ | ⟨a2, xs''⟩
    · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'; subst hysNil
      have hbeq : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
        change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
      simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr0', ← hbeq]
      ipm goal apply by hk; rw [hspA, hspB]; ipm frame
    · have hne1 : (BitVec.ofNat 64 (a :: a2 :: xs'').length != 1#64) = true := by
        rw [bne_iff_ne]; intro heq
        have hto := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at hto; rw [Nat.mod_eq_of_lt (by simp at hlt64; omega)] at hto; omega
      have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 = BitVec.ofNat 64 (a2 :: xs'').length := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      simp only [hne1, ↓reduceIte, hsub, hr0']
      ipm goal apply by p062_ct_loop_b5 e0 e1 e2 e3 e4 (ptsTo pBk c.dqBk [a] ∗ ptsTo pAbk .full [b] ∗ R)
        (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b))
        (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega)
        (by have : (pBk + 1#64).toNat = pBk.toNat + 1 := by simp at hbndA; bv_omega
            simp at hbndA ⊢; omega)
        (by have : (pAbk + 1#64).toNat = pAbk.toNat + 1 := by simp [hlen'] at hbndB; bv_omega
            simp at hbndB ⊢; omega) ?_
      · ipm frame
      · have hbeq : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
        rw [Bool.and_assoc, ← hbeq]
        ipm enter as [hA', [hB', [ha, [hb, hR]]]]; ipm goal apply by hk; rw [hspA, hspB]; ipm frame

private theorem p062_ct_loop_b22 (e0 e1 e2 e3 e4 e5 : Val) (R : SepProp) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 → pAbk.toNat + ys.length ≤ 2 ^ 64 →
      ((ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R) ⊢
        c.wp 23 [e0, e1, e2, .int .w64 (if (acc && (xs == ys)) then 1#64 else 0#64), e3, e4, e5]) →
      (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R) ⊢
        c.wp 22 [e0, e1, e2, .int .w64 (if acc then 1#64 else 0#64), e3, e4, e5,
          .int .w64 pAbk, .int .w64 pBk, .int .w64 (BitVec.ofNat 64 xs.length)]
  | [], _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, _ => by
    intro hlen hlt64 hbndA hbndB hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hspA : ptsTo pBk c.dqBk (a :: xs') = (ptsTo pBk c.dqBk [a] ∗ ptsTo (pBk + 1#64) c.dqBk xs') := by
      change ptsTo pBk c.dqBk ([a] ++ xs') = _; rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hspB : ptsTo pAbk .full (b :: ys') = (ptsTo pAbk .full [b] ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _; rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    ipm enter as [hA, [hB, hR]]
    ipm have [ha, hA'] consuming hA by Entails.of_eq hspA
    ipm have [hb, hB'] consuming hB by Entails.of_eq hspB
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => r0)
    ipm have pure hr0 from hyp H
    dsimp only [List.headD] at hr0
    v5_ipm_do prog_steps_block
    have hr0' : BitVec.zeroExtend 64 (BitVec.truncate 32 r0 &&& BitVec.truncate 32 (if acc then 1#64 else 0#64)) =
        (if (acc && (a == b)) then 1#64 else 0#64) := by rw [hr0]; exact p062_ct_acc_bv acc a b
    rcases xs' with _ | ⟨a2, xs''⟩
    · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'; subst hysNil
      have hbeq : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
        change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
      simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr0', ← hbeq]
      ipm goal apply by hk; rw [hspA, hspB]; ipm frame
    · have hne1 : (BitVec.ofNat 64 (a :: a2 :: xs'').length != 1#64) = true := by
        rw [bne_iff_ne]; intro heq
        have hto := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at hto; rw [Nat.mod_eq_of_lt (by simp at hlt64; omega)] at hto; omega
      have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 = BitVec.ofNat 64 (a2 :: xs'').length := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      simp only [hne1, ↓reduceIte, hsub, hr0']
      ipm goal apply by p062_ct_loop_b22 e0 e1 e2 e3 e4 e5 (ptsTo pBk c.dqBk [a] ∗ ptsTo pAbk .full [b] ∗ R)
        (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b))
        (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega)
        (by have : (pBk + 1#64).toNat = pBk.toNat + 1 := by simp at hbndA; bv_omega
            simp at hbndA ⊢; omega)
        (by have : (pAbk + 1#64).toNat = pAbk.toNat + 1 := by simp [hlen'] at hbndB; bv_omega
            simp at hbndB ⊢; omega) ?_
      · ipm frame
      · have hbeq : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
        rw [Bool.and_assoc, ← hbeq]
        ipm enter as [hA', [hB', [ha, [hb, hR]]]]; ipm goal apply by hk; rw [hspA, hspB]; ipm frame

/-! ## 4. Match-Promotion Path (`B25 .. B31`) -/

private theorem p062_promote_b29 {pb : P062PrevBuf c} (st : P062Step c pb)
    (sd : ProtoSessionData) (hv : P062HeadVec c sd) (raw336 : List (BitVec 8))
    (hraw336 : raw336.length = 8 + 8 + 320)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs =
      some (true, promoteOldPrev c.prev c.curr st.idx, some sd)) :
    (c.spillsB11 pb ∗
      ptsTo (c.ab 0 + 56#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (st.idx + 1)))) ∗
      ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 (st.idx + 1))) ∗
      ptsToUninit (c.ab 0 + 80#64) 320 ∗ ptsTo (c.ab 0 + 400#64) .full raw336 ∗
      ptsTo (c.ab 0 + 736#64) .full (leBytes64 (BitVec.ofNat 64 hv.sCap)) ∗
      ptsToUninit (c.ab 0 + 744#64) 336 ∗ ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      (if hv.sCap = 0 then emp
       else ptsTo hv.sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (hv.sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (hv.sCap - sd.localIdentityPublic.length) ∗ m.Block hv.sBuf hv.sCap) ∗
      (ptsTo (c.recPtr + 32#64) .full raw336 -∗
        (ptsTo (c.recPtr + 32#64) .full
            (leBytes64 hv.sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          SessionTail320Own m.Block (c.recPtr + 48#64) .full sd)) ∗
      SessionRecordRawOwn m.Block c.recPtr .full (c.prev.eraseIdx st.idx) c.curr ∗
      c.sretSlot ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap st.paCur st.saCur) ⊢
    c.wp 29 [.int .w64 (BitVec.ofNat 64 hv.sCap), .int .w64 c.recPtr] := by
  ipm enter as [hsp, [ha56, [ha64, [ha72, [ha80, [ha400Mem, [ha736, [ha744U, [ha1080, [hsRest, [hrelBack, [hrecEr, [hsret, [hbk, hheap]]]]]]]]]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_archive m c.recPtr (c.prev.eraseIdx st.idx) c.curr st.paCur st.saCur) => _rarch)
  · exact ⟨rfl, c.hbnd_all.1, st.hpa_arch, st.hsa_arch⟩
  dsimp only [archiveCurrentStateInnerSpec, gprRegs]
  ipm have ⟨pure pa1, pure sa1, pure haPure, hrecArch, hheap⟩ from hyp H
  obtain ⟨_, hpa1, hsa1⟩ := haPure
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
  ipm have [pure _h368, [hprevVec, ⟨pure tail336, pure htPure, hrecTag, hrecTail⟩]] from hyp hrecArch
  v5_ipm_do prog_steps_block
  rw [decodeLE64_leBytes64]
  simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide +kernel, ↓reduceDIte, ↓reduceIte]
  ipm update hrecTailU consuming hrecTail by forget_ptsTo htPure.2
  rw [show (c.recPtr + 0x18#64) + 8#64 = c.recPtr + 32#64 by bv_omega]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_memcpy m c.recPtr raw336 336) => _mc)
  · exact ⟨hraw336, by decide +kernel,
           by have := c.hrec368; bv_omega, by have := c.hab0; bv_omega⟩
  ipm ctx rename H to hrecTailMem
  ipm have [h0, [h8, [h16, [h24, [h32, [h40, h48]]]]]] from hyp hsp
  ipm have [hs0, [hs8, hs9]] from hyp hsret
  v5_ipm_do prog_steps_block
  ipm update u56 consuming [h0, h8, h16, h24, h32, h40, h48] by p062_forget_spillsB11 c pb
  ipm update u56_24 consuming [ha56, ha64, ha72] by forget_vec_hdr_off (c.ab 0) 56#64 _ _ _
  ipm update u400 consuming ha400Mem by forget_ptsTo hraw336
  ipm update u736 consuming ha736 by forget_u64 (c.ab 0 + 736#64) _
  ipm have u56_1032 consuming [u56_24, ha80, u400, u736, ha744U, ha1080] by p062_join_ab0_1032 (c.ab 0)
  ipm have hab0 consuming [u56, u56_1032] by p062_join_ab0_56_1032 c
  ipm have [hrecPair, hrecTail320] from hyp hrelBack with [hyp hrecTailMem]
  ipm have [hliBuf, hliLen] consuming hrecPair by
    Entails.of_eq (ptsToU64_pair_eq (c.recPtr + 32#64) hv.sBuf
      (BitVec.ofNat 64 sd.localIdentityPublic.length)).symm
  dsimp only [ptsToU64]
  have hpack_li : (ptsTo (c.recPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 hv.sCap)) ∗
      ptsTo (c.recPtr + 32#64) .full (leBytes64 hv.sBuf) ∗
      ptsTo ((c.recPtr + 32#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if hv.sCap = 0 then emp
       else ptsTo hv.sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (hv.sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (hv.sCap - sd.localIdentityPublic.length) ∗ m.Block hv.sBuf hv.sCap)) ⊢
      RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic := by
    rw [show c.recPtr + 32#64 = (c.recPtr + 0x18#64) + 8#64 by bv_omega,
        show ((c.recPtr + 0x18#64) + 8#64) + 8#64 = (c.recPtr + 0x18#64) + 16#64 by bv_omega]
    exact p062_pack_vec m.Block (c.recPtr + 0x18#64) hv.sBuf hv.sCap sd.localIdentityPublic
      ⟨by have := c.hrec368; bv_omega, hv.hsLe, hv.hs63, hv.hsNe, hv.hsBnd⟩
  ipm goal apply by p062_ret_bool c true (promoteOldPrev c.prev c.curr st.idx) (some sd) pa1 sa1
    (by have := st.hpa_out; omega) (by have := st.hsa_out; omega) hpm
  ipm goal split left [H]; · ipm frame
  ipm goal split left [H1]; · ipm frame
  ipm goal split left [hs9]; · ipm goal exact hs9
  ipm goal split right [hbk, hheap, hab0]; swap; · ipm frame
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [sessionStructure_eq_head_tail320, show (c.recPtr + 0x18#64) + 0x18#64 = c.recPtr + 48#64 by bv_omega]
  ipm goal split; · exact c.hrec368
  ipm goal split left [hprevVec]; · unfold promoteOldPrev; ipm goal exact hprevVec
  ipm goal split; · have := c.hrec368; bv_omega
  ipm goal split right [hrecTail320]; swap; · ipm goal exact hrecTail320
  ipm goal apply by hpack_li
  ipm frame

private theorem p062_promote_match_25 {pb : P062PrevBuf c} (st : P062Step c pb)
    (sd : ProtoSessionData) (hv : P062HeadVec c sd)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs =
      some (true, promoteOldPrev c.prev c.curr st.idx, some sd)) :
    (c.spillsB11 pb ∗ c.iterStk pb st.idx (st.idx + 1) ∗
      c.headMem sd hv ∗ SessionTail320Own m.Block (c.ab 0 + 760#64) .full sd ∗
      ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
      RustVecU8SliceOwn m.Block pb.bufPtr .full c.prev ∗
      ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pb.pCap - c.prev.length)) ∗
      m.Block pb.bufPtr (24 * pb.pCap) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      c.sretSlot ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap st.paCur st.saCur) ⊢
    c.wp 25 [.int .w64 (c.ab 0 + 736#64), .int .w64 (BitVec.ofNat 64 hv.sCap),
             .int .w64 (BitVec.ofNat 64 st.idx)] := by
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; have := st.hidx; omega
  have hp24 := pb.hp24c; have hpLe := pb.hpLe; have hp63 := pb.hp63; have hpBnd := pb.hpBnd; have hidx := st.hidx
  dsimp only [P062Ctx.iterStk, P062Ctx.headMem]
  ipm enter as [hsp, [[ha56, [ha64, [ha72, [ha80, ha400]]]], [[ha736, [ha744, [ha752, hsRest]]], [hsTail, [ha1080, [hpCap, [hpBuf, [hpLen, [hslice, [hpU, [hpBlk, [hcurr, [hsret, [hbk, hheap]]]]]]]]]]]]]]
  have hrel336 := reloc_pair
    (reloc_ptsTo .full (leBytes64 hv.sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
    (reloc_sessionTail320 m.Block .full sd) (c.ab 0 + 744#64) (c.recPtr + 32#64)
    (by have := c.hrec368; simp only [List.length_append, AtomSep.Pure.leBytes64_length]; bv_omega)
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc] at hrel336
  have hp744 := ptsToU64_pair_eq (c.ab 0 + 744#64) hv.sBuf (BitVec.ofNat 64 sd.localIdentityPublic.length)
  simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hp744
  ipm have hpair744 consuming [ha744, ha752] by Entails.of_eq hp744
  ipm have ⟨pure raw336, pure hraw336, hsrc336, hrelBack⟩ consuming [hpair744, hsTail] by hrel336
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_memcpy m c.recPtr raw336 336) => _mc)
  · exact ⟨hraw336, by decide +kernel,
           by have := c.hab0; bv_omega, by have := c.hab0; bv_omega⟩
  ipm ctx rename H to ha400Mem
  ipm have [h0, [h8, [h16, [h24, [h32, [h40, h48]]]]]] from hyp hsp
  v5_ipm_do prog_steps_block
  have hnot_ge : (BitVec.ule (BitVec.ofNat 64 c.prev.length) (BitVec.ofNat 64 st.idx)) = false := by
    rw [BitVec.ule_eq_decide]; simp [BitVec.toNat_ofNat]; omega
  simp only [hnot_ge, Bool.false_eq_true, ↓reduceIte]
  have hshl_bv : ((BitVec.ofNat 64 (c.prev.length - 1 - st.idx) +
      BitVec.ofNat 64 (c.prev.length - 1 - st.idx) <<< 1) <<< 3) =
      BitVec.ofNat 64 (24 * (c.prev.length - 1 - st.idx)) :=
    BitVec.eq_of_toNat_eq (by rw [mul24_shl_eq (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hopen := slice_open_for_erase m.Block c.prev hidx pb.bufPtr (by omega) (by omega)
  dsimp only at hopen
  ipm have ⟨pure eCap, pure eBuf, pure tailRaw, pure hePure, heCap, heBuf, heLen, htailRaw, heRest, heraseBack⟩ consuming hslice by hopen
  obtain ⟨_, heLe, he63, heNe, heBnd, htailLen⟩ := hePure
  dsimp only [ptsToU64]
  generalize helemEq : pb.bufPtr + BitVec.ofNat 64 (24 * st.idx) = elemPtr
  v5_ipm_do (prog_enter; prog_steps_block)
  rw [show pb.bufPtr + BitVec.ofNat 64 st.idx * 24#64 = pb.bufPtr + BitVec.ofNat 64 (24 * st.idx) by
        simpa using mul24_madd_eq pb.bufPtr (n := st.idx) (by omega),
      helemEq, add_mvn_eq_sub (by omega) hidx, hshl_bv]
  ipm have hbufMove consuming [heCap, heBuf, heLen, htailRaw] by
    Entails.of_eq (hdr24_join_tail elemPtr (BitVec.ofNat 64 eCap) eBuf
      (BitVec.ofNat 64 c.prev[st.idx].length) tailRaw (by rw [htailLen]; omega))
  have hlen_mm : (BitVec.ofNat 64 (24 * (c.prev.length - 1 - st.idx))).toNat = 24 * (c.prev.length - 1 - st.idx) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  v5_ipm_do (prog_ext_call! (p062Ext_call_memmove m c.recPtr elemPtr
      ((leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++
        leBytes64 (BitVec.ofNat 64 c.prev[st.idx].length)) ++ tailRaw) 0 24) => _mm)
  · exact ⟨by simp, rfl, by simp [htailLen, hlen_mm]; omega, by simp [htailLen, hlen_mm]; omega,
           by simp [hlen_mm]; omega, by simp [htailLen]; rw [← helemEq]; bv_omega⟩
  ipm ctx rename H to hbufMoved
  rw [hlen_mm, ← htailLen]
  have hclose := slice_close_after_erase m.Block c.prev hidx hpLe pb.bufPtr hp24 hpBnd
    (leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 c.prev[st.idx].length))
    tailRaw (by simp) htailLen
  dsimp only at hclose; rw [helemEq] at hclose
  ipm update [hsliceEr, hpUEr] consuming [hbufMoved, heraseBack, hpU] by hclose
  ipm update ha744U consuming hsrc336 by forget_ptsTo hraw336
  v5_ipm_do prog_steps_block
  ipm ctx rename H to hpLen'
  rw [ofNat64_sub_one (by omega) (by omega), ← List.length_eraseIdx_of_lt hidx]
  ipm have hrecEr consuming [hpCap, hpBuf, hpLen', hsliceEr, hpUEr, hpBlk, hcurr] by
    p062_pack_rec c pb (c.prev.eraseIdx st.idx) (by rw [List.length_eraseIdx_of_lt hidx]; omega) hp_cap_ne0
  by_cases hcap0 : eCap = 0
  · subst hcap0; simp only [↓reduceIte]; ipm ctx clear [heRest]
    ipm goal apply by p062_promote_b29 c st sd hv raw336 hraw336 hpm
    dsimp only [P062Ctx.spillsB11]; ipm frame
  · have hne0 : (BitVec.ofNat 64 eCap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    simp only [hne0, hcap0, Bool.false_eq_true, ↓reduceIte]
    ipm have [heBs, [heU, heBlk]] from hyp heRest
    v5_ipm_do (prog_enter; prog_steps_block)
    rw [ofNat64_add_one_ne_zero he63]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm update heBufU consuming [heBs, heU] by forget_vec_buf eBuf c.prev[st.idx] eCap heLe
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_ext_call! (p062Ext_call_dealloc m c.recPtr eBuf eCap st.paCur st.saCur) => _)
    v5_ipm_do (prog_steps 1)
    ipm goal apply by p062_promote_b29 c st sd hv raw336 hraw336 hpm
    dsimp only [P062Ctx.spillsB11]; ipm frame

/-! ## 5. Iterator Body (`B14 .. B24`) & Main Loop (`p062_iter_loop`) -/

private abbrev P062Ctx.b15Args : List Val :=
  [.int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 2#64,
   .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
   .int .w64 (c.ab 0 + 736#64)]

private abbrev P062Ctx.cont15 (pb : P062PrevBuf c) (idx paCur saCur : Nat)
    (raw : List (BitVec 8)) (rem : List (List (BitVec 8))) : Prop :=
  ∀ sd : ProtoSessionData, decodeSessionStructureAt 100 raw = some sd →
    sessionMatches c.ver c.bkBs sd = false →
    (c.spillsB11 pb ∗ c.iterStk pb idx (idx + 1) ∗
      SessionStructureOwn m.Block (c.ab 0 + 736#64) .full sd ∗
      ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb idx rem paCur saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs) ⊢
    c.wp 15 c.b15Args

private theorem p062_iter_step_14 {pb : P062PrevBuf c} (st : P062Step c pb) (sd : ProtoSessionData)
    (hv : P062HeadVec c sd) (matched : Bool) (hdec : decodeSessionStructureAt 100 st.raw = some sd)
    (hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true)
    (hmatch : (sd.aliceBaseKey == c.bkBs) = matched)
    (h15 : c.cont15 pb st.idx st.paCur st.saCur st.raw st.rem) :
    (c.spillsB11 pb ∗ c.iterStk pb st.idx (st.idx + 1) ∗ c.headMem sd hv ∗
      RustVecU8Own m.Block ((c.ab 0 + 760#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (c.ab 0 + 1064#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.ab 0 + 760#64) .full sd ∗
      ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs) ⊢
    c.wp 14 [.int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 2#64,
        .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .int .w64 (if matched then 1#64 else 0#64), .int .w64 (c.ab 0 + 736#64),
        .int .w64 (BitVec.ofNat 64 hv.sCap), .int .w64 (BitVec.ofNat 64 st.idx)] := by
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; have := st.hidx; omega
  have htail_focus := sessionTail320_focus_abk_ver m.Block (c.ab 0 + 760#64) .full sd
  dsimp only [P062Ctx.iterStk, P062Ctx.headMem, P062Ctx.recTail]
  ipm enter as [hsp, [[ha56, [ha64, [ha72, [ha80, ha400]]]], [[h736, [h744, [h752, hsRest]]], [habk, [hver, [htailRest, [ha1080, [[hpCap, [hpBuf, [hpLen, [hpRest, [hcurr, [hsret, hheap]]]]]], hbk]]]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => rbb)
  ipm have pure hrbb from hyp H
  dsimp only [List.headD] at hrbb
  v5_ipm_do prog_steps_block
  have hmask : (BitVec.truncate 32 rbb &&& 255#32 != 0#32) = matched := by
    rw [hrbb]; cases matched <;> decide +kernel
  cases matched with
  | true =>
    simp only [hmask, ↓reduceIte]
    have hsm_t : sessionMatches c.ver c.bkBs sd = true := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
    have hpm_t : promoteMatch c.prev c.curr c.ver c.bkBs =
        some (true, promoteOldPrev c.prev c.curr st.idx, some sd) := by
      rw [st.hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_t]; rfl
    have hpack_tail : (RustVecU8Own m.Block ((c.ab 0 + 760#64) + 0x48#64) .full sd.aliceBaseKey ∗
        ptsTo (c.ab 0 + 1064#64) .full (leBytes32 sd.sessionVersion) ∗
        P062SessionTailRest m.Block (c.ab 0 + 760#64) .full sd) ⊢
        SessionTail320Own m.Block (c.ab 0 + 760#64) .full sd := by
      rw [htail_focus, show (c.ab 0 + 760#64) + 0x130#64 = c.ab 0 + 1064#64 by bv_omega]
      dsimp only [ptsToU32]; exact Entails.rfl
    ipm have hsTail consuming [habk, hver, htailRest] by hpack_tail
    simp only [hp_cap_ne0, ↓reduceIte]
    ipm have [hsl1, [hsl2, [hpU, hpBlk]]] from hyp hpRest
    ipm have hsliceAll consuming [hsl1, hsl2] by p062_join_prev c pb st.idx st.rem st.hprev_eq st.hidx
    ipm goal apply by p062_promote_match_25 c st sd hv hpm_t
    dsimp only [P062Ctx.iterStk, P062Ctx.headMem]; ipm frame
  | false =>
    simp only [hmask, Bool.false_eq_true, ↓reduceIte]
    have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
    ipm have hsd consuming [h736, h744, h752, hsRest, habk, hver, htailRest] by
      p062_pack_ss736 m.Block (c.ab 0) hv.sBuf hv.sCap sd hv.hs344 hv.hs24 hv.hsLe hv.hs63 hv.hsNe hv.hsBnd
    ipm goal apply by h15 sd hdec hsm_f
    dsimp only [P062Ctx.iterStk, P062Ctx.recTail]; ipm frame

private theorem p062_iter_step_19 {pb : P062PrevBuf c} (st : P062Step c pb) (sd : ProtoSessionData)
    (hv : P062HeadVec c sd) (hdec : decodeSessionStructureAt 100 st.raw = some sd)
    (hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true)
    (h15 : c.cont15 pb st.idx st.paCur st.saCur st.raw st.rem) :
    (c.spillsB11 pb ∗ c.iterStk pb st.idx (st.idx + 1) ∗ c.headMem sd hv ∗
      RustVecU8Own m.Block (c.ab 0 + 832#64) .full sd.aliceBaseKey ∗
      ptsTo (c.ab 0 + 1064#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.ab 0 + 760#64) .full sd ∗
      ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs) ⊢
    c.wp 19 [.int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 2#64,
        .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .int .w64 (c.ab 0 + 736#64), .int .w64 (BitVec.ofNat 64 hv.sCap),
        .int .w64 (BitVec.ofNat 64 st.idx)] := by
  ipm enter as [hsp, [hstk, [hhead, [habk, [hver, [htailRest, [ha1080, [hrecTail, hbk]]]]]]]]
  ipm have ⟨pure aCap, pure aBuf, pure haPure, haCap, haBuf, haLen, haRest⟩ consuming habk by
    unpack_vec_u8 m.Block (c.ab 0 + 832#64) sd.aliceBaseKey
  obtain ⟨ha24, haLe, ha63, haNe, haBnd⟩ := haPure
  have hpack_abk := p062_pack_vec m.Block (c.ab 0 + 832#64) aBuf aCap sd.aliceBaseKey ⟨ha24, haLe, ha63, haNe, haBnd⟩
  rw [show (c.ab 0 + 832#64) + 8#64 = c.ab 0 + 840#64 by bv_omega,
      show (c.ab 0 + 832#64) + 16#64 = c.ab 0 + 848#64 by bv_omega] at hpack_abk ⊢
  v5_ipm_do (prog_enter; prog_steps_block)
  by_cases hlen_eq : sd.aliceBaseKey.length = c.bkBs.length
  · have hne_f : (BitVec.ofNat 64 c.bkBs.length != BitVec.ofNat 64 sd.aliceBaseKey.length) = false := by
      rw [hlen_eq]; simp
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps_block)
    by_cases hb0 : c.bkBs.length = 0
    · have hbt : (sd.aliceBaseKey == c.bkBs) = true := by
        rw [List.eq_nil_of_length_eq_zero (by omega : sd.aliceBaseKey.length = 0),
            List.eq_nil_of_length_eq_zero hb0]; rfl
      simp only [show (BitVec.ofNat 64 c.bkBs.length == 0#64) = true by rw [hb0]; rfl,
        show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, ↓reduceIte]
      ipm have habk consuming [haCap, haBuf, haLen, haRest] by hpack_abk
      ipm goal apply by p062_iter_step_14 c st sd hv true hdec hv_t hbt h15
      rw [show (c.ab 0 + 760#64) + 0x48#64 = c.ab 0 + 832#64 by bv_omega]; ipm frame
    · have hne0 : (BitVec.ofNat 64 c.bkBs.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; have := c.hbk63; bv_omega
      have haCap_ne0 : aCap ≠ 0 := by omega
      simp only [hne0, haCap_ne0, Bool.false_eq_true, ↓reduceIte]
      ipm have [haBs, [haU, haBlk]] from hyp haRest
      ipm have [h0, [h8, [h16, [h24, [h32, [h40, h48]]]]]] from hyp hsp
      v5_ipm_do (prog_enter; prog_steps_block)
      let fr : SepProp :=
        c.spillsB11 pb ∗ c.iterStk pb st.idx (st.idx + 1) ∗ c.headMem sd hv ∗
        ptsTo (c.ab 0 + 1064#64) .full (leBytes32 sd.sessionVersion) ∗
        P062SessionTailRest m.Block (c.ab 0 + 760#64) .full sd ∗
        ptsToUninit (c.ab 0 + 1080#64) 8 ∗ c.recTail pb st.idx st.rem st.paCur st.saCur ∗
        ptsTo (c.ab 0 + 832#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
        ptsTo (c.ab 0 + 840#64) .full (leBytes64 aBuf) ∗
        ptsTo (c.ab 0 + 848#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
        ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
        m.Block aBuf aCap
      ipm goal apply by p062_ct_loop_b22 c
        (.int .w64 (BitVec.ofNat 64 c.bkBs.length)) (.int .w64 2#64)
        (.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))))
        (.int .w64 (c.ab 0 + 736#64)) (.int .w64 (BitVec.ofNat 64 hv.sCap)) (.int .w64 (BitVec.ofNat 64 st.idx))
        fr c.bkBs sd.aliceBaseKey c.bkPtr aBuf true
        (List.ne_nil_of_length_pos (by omega)) hlen_eq (by have := c.hbk63; omega) c.hbk_bnd (by omega) ?_
      · dsimp only [fr, P062Ctx.spillsB11]; ipm frame
      · dsimp only [fr]
        ipm enter as [hbk, [haBs, [hsp, [hstk, [hhead, [hver, [htailRest, [ha1080, [hrecTail, [haCap, [haBuf, [haLen, [haU, haBlk]]]]]]]]]]]]]
        v5_ipm_do (prog_enter; prog_steps 1)
        rw [Bool.true_and, list_beq_symm]
        simp only [haCap_ne0, ↓reduceIte] at hpack_abk
        ipm have habk consuming [haCap, haBuf, haLen, haBs, haU, haBlk] by hpack_abk
        ipm goal apply by p062_iter_step_14 c st sd hv (sd.aliceBaseKey == c.bkBs) hdec hv_t rfl h15
        rw [show (c.ab 0 + 760#64) + 0x48#64 = c.ab 0 + 832#64 by bv_omega]; ipm frame
  · have hne_t : (BitVec.ofNat 64 c.bkBs.length != BitVec.ofNat 64 sd.aliceBaseKey.length) = true := by
      rw [bne_iff_ne]; have := c.hbk63; bv_omega
    have hbf : (sd.aliceBaseKey == c.bkBs) = false := beq_false_of_ne fun h => hlen_eq (congrArg List.length h)
    simp only [hne_t, show BitVec.zeroExtend 64 0#32 = 0#64 from rfl, ↓reduceIte]
    ipm have habk consuming [haCap, haBuf, haLen, haRest] by hpack_abk
    ipm goal apply by p062_iter_step_14 c st sd hv false hdec hv_t hbf h15
    rw [show (c.ab 0 + 760#64) + 0x48#64 = c.ab 0 + 832#64 by bv_omega]; ipm frame

private theorem p062_effVer_ne_eq (sd : ProtoSessionData) (ver : Nat) :
    ((if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) !=
        BitVec.truncate 32 (BitVec.ofNat 64 ver)) =
      !(effectiveSessionVersion sd == BitVec.ofNat 32 ver) := by
  unfold effectiveSessionVersion
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 ver) = BitVec.ofNat 32 ver := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [htr]
  by_cases hsv : sd.sessionVersion = 0#32 <;> simp [hsv, bne]

private theorem p062_join_ab0_1032_none (a : BitVec 64) :
    (ptsToUninit (a + 56#64) 24 ∗ ptsToUninit (a + 80#64) 320 ∗ ptsToUninit (a + 400#64) 336 ∗
      ptsToUninit (a + 736#64) 24 ∗ ptsToUninit (a + 760#64) 320 ∗ ptsToUninit (a + 1080#64) 8) ⊢
    ptsToUninit (a + 56#64) 1032 := by
  ipm enter as [h0, [h1, [h2, [h3, [h4, h5]]]]]
  ipm have m1 consuming [h0, h1] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 80#64) (by bv_omega) (by decide +kernel : 24 + 320 = 344)
  ipm have m2 consuming [m1, h2] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 400#64) (by bv_omega) (by decide +kernel : 344 + 336 = 680)
  ipm have m3 consuming [m2, h3] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 736#64) (by bv_omega) (by decide +kernel : 680 + 24 = 704)
  ipm have m4 consuming [m3, h4] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 760#64) (by bv_omega) (by decide +kernel : 704 + 320 = 1024)
  ipm have m5 consuming [m4, h5] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := a + 56#64) (a2 := a + 1080#64) (by bv_omega) (by decide +kernel : 1024 + 8 = 1032)
  ipm goal exact m5

private theorem p062_step16_copy2 (R : SepProp) (idx : Nat) (headWord w744 w752 : BitVec 64)
    (tail320 : List (BitVec 8)) (hidx63 : idx < 2 ^ 63) (htail320 : tail320.length = 320)
    (hcont :
      (ptsTo (c.ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (c.ab 0 + 80#64) .full tail320 ∗ ptsTo (c.ab 0 + 400#64) .full tail320 ∗
        ptsTo (c.ab 0 + 736#64) .full (leBytes64 headWord) ∗
        ptsTo (c.ab 0 + 744#64) .full (leBytes64 w744) ∗
        ptsTo (c.ab 0 + 752#64) .full (leBytes64 w752) ∗
        ptsTo (c.ab 0 + 760#64) .full tail320 ∗ R) ⊢
      (if (headWord + 1#64 == 0#64) = true
       then c.wp 24 [.int .w64 w752, .int .w64 w744]
       else c.wp 18 [
         .int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 2#64,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
         .int .w64 w752, .int .w64 (c.ab 0 + 736#64), .int .w64 headWord,
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 w744])) :
    (ptsTo (c.ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 idx)) ∗
      ptsToUninit (c.ab 0 + 80#64) 320 ∗ ptsToUninit (c.ab 0 + 400#64) 320 ∗
      ptsTo (c.ab 0 + 736#64) .full (leBytes64 headWord) ∗
      ptsTo (c.ab 0 + 744#64) .full (leBytes64 w744) ∗
      ptsTo (c.ab 0 + 752#64) .full (leBytes64 w752) ∗
      ptsTo (c.ab 0 + 760#64) .full tail320 ∗ R) ⊢
    c.wp 16 (c.b15Args ++ [.int .w64 headWord]) := by
  dsimp only [P062Ctx.b15Args]
  ipm enter as [ha72, [ha80, [ha400_320, [h736, [h744, [h752, [h760, hR]]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_memcpy m c.recPtr tail320 320) => _mc1)
  · exact ⟨htail320, by decide +kernel, by have := c.hab0; bv_omega, by have := c.hab0; bv_omega⟩
  ipm ctx rename H to ha400Mem
  v5_ipm_do prog_steps_block
  rw [ofNat64_add_one_ne_zero hidx63]; simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm ctx rename H to ha72'
  rw [show ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx + 1#64)) =
      leBytes64 (BitVec.ofNat 64 (idx + 1)) by rw [ofNat64_add_one]; rfl]
  v5_ipm_do (prog_ext_call! (p062Ext_call_memcpy m c.recPtr tail320 320) => _mc2)
  · exact ⟨htail320, by decide +kernel, by have := c.hab0; bv_omega, by have := c.hab0; bv_omega⟩
  ipm ctx rename H to ha80Mem
  v5_ipm_do prog_steps_block
  ipm goal apply by hcont
  ipm frame

private theorem p062_step18_body (P Q R : SepProp) (sd : ProtoSessionData)
    (sCap idx : Nat) (sBuf : BitVec 64) (tail320 : List (BitVec 8))
    (htail320 : tail320.length = 320)
    (hback : (ptsTo (c.ab 0 + 760#64) .full tail320 ∗ P) ⊢
      (ptsToU32 (c.ab 0 + 1064#64) .full sd.sessionVersion ∗ Q))
    (hcont :
      (ptsTo (c.ab 0 + 736#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
        ptsTo (c.ab 0 + 744#64) .full (leBytes64 sBuf) ∗
        ptsTo (c.ab 0 + 752#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
        ptsToUninit (c.ab 0 + 80#64) 320 ∗
        ptsToU32 (c.ab 0 + 1064#64) .full sd.sessionVersion ∗ Q ∗ R) ⊢
      (if (!(effectiveSessionVersion sd == BitVec.ofNat 32 c.ver)) = true
       then c.wp 15 c.b15Args
       else c.wp 19 (c.b15Args ++ [.int .w64 (BitVec.ofNat 64 sCap), .int .w64 (BitVec.ofNat 64 idx)]))) :
    (ptsTo (c.ab 0 + 736#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (c.ab 0 + 744#64) .full (leBytes64 sBuf) ∗
      ptsTo (c.ab 0 + 752#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      ptsToUninit (c.ab 0 + 760#64) 320 ∗
      ptsTo (c.ab 0 + 80#64) .full tail320 ∗ P ∗ R) ⊢
    c.wp 18 [
      .int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 2#64,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
      .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length),
      .int .w64 (c.ab 0 + 736#64), .int .w64 (BitVec.ofNat 64 sCap),
      .int .w64 (BitVec.ofNat 64 idx), .int .w64 sBuf] := by
  ipm enter as [h736, [h744, [h752, [h760U, [ha80Mem, [hP, hR]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_memcpy m c.recPtr tail320 320) => _mc3)
  · exact ⟨htail320, by decide +kernel, by have := c.hab0; bv_omega, by have := c.hab0; bv_omega⟩
  ipm ctx rename H to h760Mem
  ipm have [hver, hQ] consuming [h760Mem, hP] by hback
  dsimp only [ptsToU32]
  v5_ipm_do (prog_steps 3)
  ipm update ha80U consuming ha80Mem by forget_ptsTo htail320
  v5_ipm_do prog_steps_block
  rw [show ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sCap)) = leBytes64 (BitVec.ofNat 64 sCap) from rfl,
      show ProofLib.V4.Val.encodeLE .w64 (.int .w64 sBuf) = leBytes64 sBuf from rfl,
      show ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) =
        leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length) from rfl,
      p062_effVer_ne_eq sd c.ver]
  ipm goal apply by hcont
  dsimp only [ptsToU32]; ipm frame

private theorem p062_iter_step_16_none {pb : P062PrevBuf c} (st : P062Step c pb) (headWord : BitVec 64)
    (hpa_base : c.pa - c.pn ≤ st.paCur) (hsa_base : c.sa - c.sln ≤ st.saCur)
    (hdec : decodeSessionStructureAt 100 st.raw = none) :
    (c.spillsB11 pb ∗ c.iterStk pb st.idx st.idx ∗
      P062StepOut m.Block (c.ab 0) headWord none ∗
      ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs) ⊢
    c.wp 16 (c.b15Args ++ [.int .w64 headWord]) := by
  rcases st with ⟨paCur, saCur, idx, raw, rem, hprev_eq, hidx, _, _, _, _, hpm⟩
  have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; omega
  have hidx63 : idx < 2 ^ 63 := by have := pb.hpLe; have := pb.hp63; omega
  dsimp only [P062Ctx.iterStk]
  ipm enter as [hsp, [[ha56, [ha64, [ha72, [ha80, ha400]]]], [hstep, [ha1080, [hrecT, hbk]]]]]
  ipm have [ha400_320, ha720_16] consuming ha400 by split_400 (c.ab 0)
  dsimp only [P062StepOut, PrevIterNextOutOwn, ptsToU64]
  ipm have [pure hhead, ⟨pure sPtr, pure sBs, pure tail320, pure hsPure, h736, h744, h752, h760, hstr⟩] from hyp hstep
  subst hhead; obtain ⟨hsnz, hslt63, hsbnd, htail320⟩ := hsPure
  rw [show (c.ab 0 + 736#64) + 8#64 = c.ab 0 + 744#64 by bv_omega,
      show (c.ab 0 + 736#64) + 16#64 = c.ab 0 + 752#64 by bv_omega,
      show (c.ab 0 + 736#64) + 24#64 = c.ab 0 + 760#64 by bv_omega]
  let R : SepProp :=
    c.spillsB11 pb ∗
    ptsTo (c.ab 0 + 56#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
    ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
    ptsToUninit (c.ab 0 + 720#64) 16 ∗ ptsToUninit (c.ab 0 + 1080#64) 8 ∗
    c.recTail pb idx rem paCur saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗
    ptsTo sPtr .discarded sBs
  ipm goal apply by p062_step16_copy2 c R idx vecNoneNicheWord sPtr (BitVec.ofNat 64 sBs.length) tail320 hidx63 htail320 ?_
  · dsimp only [R]; ipm frame
  rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide +kernel]; simp only [↓reduceIte]
  dsimp only [R, P062Ctx.recTail]
  ipm enter as [ha72', [ha80Mem, [ha400Mem, [h736, [h744, [h752, [h760, [hsp, [ha56, [ha64, [ha720_16, [ha1080, [[hpCap, [hpBuf, [hpLen, [hpRest, [hcurr, [hsret, hheap]]]]]], [hbk, hstr]]]]]]]]]]]]]]
  ipm have [hs0, [hs8, hs9]] from hyp hsret
  ipm have [h0, [h8, [h16, [h24, [h32, [h40, h48]]]]]] from hyp hsp
  v5_ipm_do (prog_enter; prog_steps 2)
  ipm update hs9U consuming hs9 by forget_ptsTo c.hpad7
  ipm have hs8_8 consuming [hs8, hs9U] by
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (a1 := c.sretPtr + 8#64) (a2 := c.sretPtr + 9#64)
      (by bv_omega) (by decide +kernel : 1 + 7 = 8)
  v5_ipm_do prog_steps_block
  ipm update u56 consuming [h0, h8, h16, h24, h32, h40, h48] by p062_forget_spillsB11 c pb
  ipm update u56_24 consuming [ha56, ha64, ha72'] by forget_vec_hdr_off (c.ab 0) 56#64 _ _ _
  ipm update u80 consuming ha80Mem by forget_ptsTo htail320
  ipm update u400_320 consuming ha400Mem by forget_ptsTo htail320
  ipm have u400_336 consuming [u400_320, ha720_16] by join_400 (c.ab 0)
  ipm update u736_24 consuming [h736, h744, h752] by forget_vec_hdr_off (c.ab 0) 736#64 _ _ _
  ipm update u760 consuming h760 by forget_ptsTo htail320
  ipm have u56_1032 consuming [u56_24, u80, u400_336, u736_24, u760, ha1080] by p062_join_ab0_1032_none (c.ab 0)
  ipm have hab0 consuming [u56, u56_1032] by p062_join_ab0_56_1032 c
  simp only [hp_cap_ne0, ↓reduceIte]
  ipm have [hsl1, [hsl2, [hpU, hpBlk]]] from hyp hpRest
  ipm have hsliceAll consuming [hsl1, hsl2] by p062_join_prev c pb idx rem hprev_eq hidx
  ipm have hrec consuming [hpCap, hpBuf, hpLen, hsliceAll, hpU, hpBlk, hcurr] by
    p062_pack_rec c pb c.prev pb.hpLe hp_cap_ne0
  ipm goal apply by p062_return_32 c paCur saCur hpa_base hsa_base
  dsimp only [P062Ctx.resOwn]
  rw [show promoteMatch c.prev c.curr c.ver c.bkBs = none by rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]]
  dsimp only
  ipm goal split right [hbk, hheap, hab0]; swap; · ipm frame
  ipm goal exists c.prev, c.curr
  ipm goal split right [hrec]; swap; · ipm goal exact hrec
  dsimp only [PromoteMatchingResultOwn, ptsToU64]
  ipm goal exists sPtr, sBs; ipm goal split; · exact ⟨c.hsret16, hsnz, hslt63, hsbnd⟩
  rw [show ProofLib.V4.Val.encodeLE .w64 (.int .w64 sPtr) = leBytes64 sPtr from rfl,
      show ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sBs.length)) =
        leBytes64 (BitVec.ofNat 64 sBs.length) from rfl]
  ipm frame

private theorem p062_iter_step_16 {pb : P062PrevBuf c} (st : P062Step c pb) (headWord : BitVec 64)
    (hpa_base : c.pa - c.pn ≤ st.paCur) (hsa_base : c.sa - c.sln ≤ st.saCur)
    (h15 : c.cont15 pb st.idx st.paCur st.saCur st.raw st.rem) :
    (c.spillsB11 pb ∗ c.iterStk pb st.idx st.idx ∗
      P062StepOut m.Block (c.ab 0) headWord (decodeSessionStructureAt 100 st.raw) ∗
      ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs) ⊢
    c.wp 16 (c.b15Args ++ [.int .w64 headWord]) := by
  have hidx63 : st.idx < 2 ^ 63 := by have := pb.hpLe; have := pb.hp63; have := st.hidx; omega
  cases hdec : decodeSessionStructureAt 100 st.raw with
  | none => exact p062_iter_step_16_none c st headWord hpa_base hsa_base hdec
  | some sd =>
    dsimp only [P062Ctx.iterStk]
    ipm enter as [hsp, [[ha56, [ha64, [ha72, [ha80, ha400]]]], [hstep, [ha1080, [hrecT, hbk]]]]]
    ipm have [ha400_320, ha720_16] consuming ha400 by split_400 (c.ab 0)
    dsimp only [P062StepOut]
    ipm have ⟨pure sCap, pure sBuf, pure hsPure, h736, h744, h752, hsRest, hsTail⟩ from hyp hstep
    obtain ⟨hhead, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩ := hsPure; subst hhead
    let hv : P062HeadVec c sd := ⟨sBuf, sCap, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
    ipm have ⟨pure tail320, pure htail320, h760, htailBack⟩ consuming hsTail by
      reloc_sessionTail320 m.Block .full sd (c.ab 0 + 760#64) (c.ab 0 + 760#64) (by have := c.hab0; bv_omega)
    let R1 : SepProp :=
      c.spillsB11 pb ∗
      ptsTo (c.ab 0 + 56#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (st.idx + 1)))) ∗
      ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsToUninit (c.ab 0 + 720#64) 16 ∗ ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap) ∗
      (ptsTo (c.ab 0 + 760#64) .full tail320 -∗ SessionTail320Own m.Block (c.ab 0 + 760#64) .full sd)
    ipm goal apply by p062_step16_copy2 c R1 st.idx (BitVec.ofNat 64 sCap) sBuf
      (BitVec.ofNat 64 sd.localIdentityPublic.length) tail320 hidx63 htail320 ?_
    · dsimp only [R1]; ipm frame
    rw [ofNat64_add_one_ne_zero hs63]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [R1]
    ipm enter as [ha72', [ha80Mem, [ha400Mem, [h736, [h744, [h752, [h760, [hsp, [ha56, [ha64, [ha720_16, [ha1080, [hrecT, [hbk, [hsRest, htailBack]]]]]]]]]]]]]]]
    ipm update h760U consuming h760 by forget_ptsTo htail320
    ipm update ha400_320U consuming ha400Mem by forget_ptsTo htail320
    ipm have ha400U consuming [ha400_320U, ha720_16] by join_400 (c.ab 0)
    let P18 : SepProp :=
      ptsTo (c.ab 0 + 760#64) .full tail320 -∗ SessionTail320Own m.Block (c.ab 0 + 760#64) .full sd
    let Q18 : SepProp :=
      RustVecU8Own m.Block (c.ab 0 + 832#64) .full sd.aliceBaseKey ∗
      P062SessionTailRest m.Block (c.ab 0 + 760#64) .full sd
    let R18 : SepProp :=
      c.spillsB11 pb ∗
      ptsTo (c.ab 0 + 56#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (st.idx + 1)))) ∗
      ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 (st.idx + 1))) ∗
      ptsToUninit (c.ab 0 + 400#64) 336 ∗ ptsToUninit (c.ab 0 + 1080#64) 8 ∗
      c.recTail pb st.idx st.rem st.paCur st.saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap)
    have hback : (ptsTo (c.ab 0 + 760#64) .full tail320 ∗ P18) ⊢
        (ptsToU32 (c.ab 0 + 1064#64) .full sd.sessionVersion ∗ Q18) := by
      dsimp only [P18, Q18]
      ipm enter as [h760m, htb]
      ipm have hst from hyp htb with [hyp h760m]
      ipm have [habk, [hver, hrest]] consuming hst by
        Entails.of_eq (sessionTail320_focus_abk_ver m.Block (c.ab 0 + 760#64) .full sd)
      rw [show (c.ab 0 + 760#64) + 0x130#64 = c.ab 0 + 1064#64 by bv_omega,
          show (c.ab 0 + 760#64) + 0x48#64 = c.ab 0 + 832#64 by bv_omega]
      ipm frame
    ipm goal apply by p062_step18_body c P18 Q18 R18 sd sCap st.idx sBuf tail320 htail320 hback ?_
    · dsimp only [P18, R18]; ipm frame
    dsimp only [Q18, R18]
    ipm enter as [h736, [h744, [h752, [ha80U, [hver, [[habk, htailRest], [hsp, [ha56, [ha64, [ha72', [ha400U, [ha1080, [hrecT, [hbk, hsRest]]]]]]]]]]]]]]
    by_cases hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true
    · simp only [hv_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      ipm goal apply by p062_iter_step_19 c st sd hv hdec hv_t h15
      dsimp only [hv, P062Ctx.iterStk, P062Ctx.headMem]; ipm frame
    · have hv_f : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = false :=
        Bool.eq_false_iff.mpr hv_t
      simp only [hv_f, Bool.not_false, ↓reduceIte]
      have hsm_f : sessionMatches c.ver c.bkBs sd = false := by
        dsimp only [sessionMatches]; rw [hv_f]; rfl
      rw [show c.ab 0 + 832#64 = (c.ab 0 + 760#64) + 0x48#64 by bv_omega]; dsimp only [ptsToU32]
      ipm have hsd consuming [h736, h744, h752, hsRest, habk, hver, htailRest] by
        p062_pack_ss736 m.Block (c.ab 0) sBuf sCap sd hs344 hs24 hsLe hs63 hsNe hsBnd
      ipm goal apply by h15 sd hdec hsm_f
      dsimp only [P062Ctx.iterStk]; ipm frame

private theorem p062_step15_advance (R : SepProp) (sd : ProtoSessionData) (curPtr : BitVec 64)
    (rem : List (List (BitVec 8))) (paCur saCur : Nat)
    (h24 : 24 * rem.length < 2 ^ 63)
    (hbnd : curPtr.toNat + 24 * rem.length ≤ 2 ^ 64)
    (hpnb : PrevNextBounded rem)
    (hpn : prevNextPhys rem ≤ paCur) (hsn : prevNextSlots rem ≤ saCur)
    (hcont :
      match rem with
      | [] =>
        ∀ paN saN, paCur - prevNextPhys [] ≤ paN → saCur - prevNextSlots [] ≤ saN →
          (ptsTo (c.ab 0 + 56#64) .full (leBytes64 curPtr) ∗
            ptsTo (c.ab 0 + 64#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 0)) ∗
            ptsTo (c.ab 0 + 736#64) .full (leBytes64 prevIterNoneWord) ∗
            ptsToUninit (c.ab 0 + 744#64) 336 ∗
            m.Heap paN saN ∗ R) ⊢ c.wp 12 []
      | rawNext :: remNext =>
        ∀ paN saN headWordN,
          paCur - prevNextPhys (rawNext :: remNext) ≤ paN →
          saCur - prevNextSlots (rawNext :: remNext) ≤ saN →
          (ptsTo (c.ab 0 + 56#64) .full (leBytes64 (curPtr + 24#64)) ∗
            ptsTo (c.ab 0 + 64#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (rawNext :: remNext).length))) ∗
            P062StepOut m.Block (c.ab 0) headWordN (decodeSessionStructureAt 100 rawNext) ∗
            RustVecU8Own m.Block curPtr .full rawNext ∗
            RustVecU8SliceOwn m.Block (curPtr + 24#64) .full remNext ∗
            m.Heap paN saN ∗ R) ⊢ c.wp 16 (c.b15Args ++ [.int .w64 headWordN])) :
    (SessionStructureOwn m.Block (c.ab 0 + 736#64) .full sd ∗
      ptsTo (c.ab 0 + 56#64) .full (leBytes64 curPtr) ∗
      ptsTo (c.ab 0 + 64#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * rem.length))) ∗
      RustVecU8SliceOwn m.Block curPtr .full rem ∗ m.Heap paCur saCur ∗ R) ⊢
    c.wp 15 c.b15Args := by
  dsimp only [P062Ctx.b15Args]
  ipm enter as [hsd, [ha56, [ha64, [hsl, [hheap, hR]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_ext_call! (p062Ext_call_dropSS m c.recPtr (c.ab 0 + 736#64) sd paCur saCur) => _)
  v5_ipm_do prog_steps_block
  rw [show c.ab 0 + 64#64 = (c.ab 0 + 56#64) + 8#64 by bv_omega]
  v5_ipm_do (prog_ext_call! (p062Ext_call_prevNext m c.recPtr (c.ab 0 + 736#64) (c.ab 0 + 56#64)
      curPtr rem paCur saCur) => _rnext)
  · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; bv_omega,
           h24, hbnd, hpnb, hpn, hsn⟩
  dsimp only [previousSessionStatesNextSpec, gprRegs, ptsToU64]
  ipm have ⟨pure paN, pure saN, pure hnp, h736Out, ha56', ha64', hslOut, hheap'⟩ from hyp H
  obtain ⟨hpaN, hsaN⟩ := hnp
  rw [show (c.ab 0 + 56#64) + 8#64 = c.ab 0 + 64#64 by bv_omega]
  cases rem with
  | nil =>
    dsimp only [PrevIterNextOutOwn, ptsToU64, RustVecU8SliceOwn]
    ipm have [h736, h744U] from hyp h736Out
    ipm ctx clear [hslOut]
    v5_ipm_do prog_steps_block
    rw [decodeLE64_leBytes64]
    simp only [show (prevIterNoneWord + 2#64 == 0#64) = true by decide +kernel, ↓reduceDIte, ↓reduceIte]
    rw [show (c.ab 0 + 736#64) + 8#64 = c.ab 0 + 744#64 by bv_omega]
    ipm goal apply by hcont paN saN hpaN hsaN
    ipm frame
  | cons rawNext remNext =>
    dsimp only [RustVecU8SliceOwn]
    ipm have [hrawVec, hslRem] from hyp hslOut
    ipm have ⟨pure headWordN, pure hne2N, h736, hstepBack⟩ consuming h736Out by
      p062_prevNext_to_stepOut m.Block (c.ab 0) rawNext
    v5_ipm_do prog_steps_block
    simp only [hne2N, Bool.false_eq_true, ↓reduceIte]
    ipm have hstepN from hyp hstepBack with [hyp h736]
    ipm goal apply by hcont paN saN headWordN hpaN hsaN
    ipm frame

private abbrev P062Ctx.b15Frame (pb : P062PrevBuf c) (idx : Nat) : SepProp :=
  c.spillsB11 pb ∗
  ptsTo (c.ab 0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
  ptsToUninit (c.ab 0 + 80#64) 320 ∗ ptsToUninit (c.ab 0 + 400#64) 336 ∗
  ptsToUninit (c.ab 0 + 1080#64) 8 ∗
  ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pb.pCap)) ∗
  ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
  RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
  ptsToUninit (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pb.pCap - c.prev.length)) ∗
  m.Block pb.bufPtr (24 * pb.pCap) ∗
  OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
  c.sretSlot ∗ ptsTo c.bkPtr c.dqBk c.bkBs

private theorem p062_iter_loop (pb : P062PrevBuf c) (rem : List (List (BitVec 8))) :
    ∀ (raw : List (BitVec 8)) (idx paCur saCur : Nat) (headWord : BitVec 64),
      c.prev = c.prev.take (idx + 1) ++ rem → idx < c.prev.length →
      Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) ≤ paCur →
      Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) ≤ saCur →
      c.pa - c.pn ≤ paCur - Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) →
      c.sa - c.sln ≤ saCur - Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) →
      promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem) →
      (c.spillsB11 pb ∗ c.iterStk pb idx idx ∗
        P062StepOut m.Block (c.ab 0) headWord (decodeSessionStructureAt 100 raw) ∗
        ptsToUninit (c.ab 0 + 1080#64) 8 ∗
        c.recTail pb idx rem paCur saCur ∗ ptsTo c.bkPtr c.dqBk c.bkBs) ⊢
      c.wp 16 (c.b15Args ++ [.int .w64 headWord]) := by
  induction rem with
  | nil =>
    intro raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm
    have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; omega
    have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
    have hlen_rem : c.prev.length = idx + 1 := by
      have := congrArg List.length hprev_eq; rw [List.length_append, htake_len] at this; simpa using this
    have hmax_pL := Nat.le_max_left (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr [])
    have hmax_sL := Nat.le_max_left (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr [])
    refine p062_iter_step_16 c
      ⟨paCur, saCur, idx, raw, [], hprev_eq, hidx,
        Nat.le_trans hmax_pL hpa_in, Nat.le_trans hmax_sL hsa_in,
        Nat.le_trans hpa_out (Nat.sub_le_sub_left hmax_pL paCur),
        Nat.le_trans hsa_out (Nat.sub_le_sub_left hmax_sL saCur), hpm⟩
      headWord (by dsimp only; omega) (by dsimp only; omega) fun sd hdec hsm_f => ?_
    have hpm_rem : promoteMatch c.prev c.curr c.ver c.bkBs = some (false, c.prev, c.curr) := by
      rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_f]; rfl
    have hend_eq : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + BitVec.ofNat 64 0 =
        pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length) := by rw [hlen_rem]; simp
    dsimp only [P062Ctx.iterStk, P062Ctx.recTail]
    ipm enter as [hsp, [[ha56, [ha64, [ha72, [ha80, ha400]]]], [hsd, [ha1080, [[hpCap, [hpBuf, [hpLen, [hpRest, [hcurr, [hsret, hheap]]]]]], hbk]]]]]
    simp only [hp_cap_ne0, ↓reduceIte]
    ipm have [hsl1, [hsl2, [hpU, hpBlk]]] from hyp hpRest
    ipm goal apply by p062_step15_advance c (c.b15Frame pb idx) sd (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) [] paCur saCur
      (by decide +kernel) (by have := (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))).isLt; simp; omega)
      trivial (Nat.zero_le _) (Nat.zero_le _) ?_
    · rw [show BitVec.ofNat 64 (24 * ([] : List (List (BitVec 8))).length) = BitVec.ofNat 64 0 from rfl,
          hend_eq]; dsimp only [P062Ctx.b15Frame]; ipm frame
    intro paN saN hpaN hsaN
    dsimp only [P062Ctx.b15Frame]
    ipm enter as [ha56', [ha64', [h736, [h744U, [hheap', [hsp, [ha72, [ha80, [ha400, [ha1080, [hpCap, [hpBuf, [hpLen, [hsl1, [hpU, [hpBlk, [hcurr, [hsret, hbk]]]]]]]]]]]]]]]]]]
    have htake_all : c.prev.take (idx + 1) = c.prev := by conv_rhs => rw [hprev_eq]; simp
    rw [htake_all]
    ipm have hrec consuming [hpCap, hpBuf, hpLen, hsl1, hpU, hpBlk, hcurr] by
      p062_pack_rec c pb c.prev pb.hpLe hp_cap_ne0
    ipm goal apply by p062_exhausted_12 c pb _
      (p062_forget_ab56_iter c (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))
        (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1)) + BitVec.ofNat 64 0)
        (BitVec.ofNat 64 (idx + 1)) prevIterNoneWord) paN saN
      (by dsimp only [prevNextPhys] at hpaN; omega)
      (by dsimp only [prevNextSlots] at hsaN; omega) hpm_rem
    ipm frame
  | cons rawNext remNext ih =>
    intro raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm
    have hp_cap_ne0 : pb.pCap ≠ 0 := by have := pb.hpLe; omega
    have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
    have hlen_rem : c.prev.length = (idx + 1) + (rawNext :: remNext).length := by
      have := congrArg List.length hprev_eq; rw [List.length_append, htake_len] at this; exact this
    have hmax_pL := Nat.le_max_left (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr (rawNext :: remNext))
    have hmax_pR := Nat.le_max_right (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr (rawNext :: remNext))
    have hmax_sL := Nat.le_max_left (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr (rawNext :: remNext))
    have hmax_sR := Nat.le_max_right (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr (rawNext :: remNext))
    refine p062_iter_step_16 c
      ⟨paCur, saCur, idx, raw, rawNext :: remNext, hprev_eq, hidx,
        Nat.le_trans hmax_pL hpa_in, Nat.le_trans hmax_sL hsa_in,
        Nat.le_trans hpa_out (Nat.sub_le_sub_left hmax_pL paCur),
        Nat.le_trans hsa_out (Nat.sub_le_sub_left hmax_sL saCur), hpm⟩
      headWord (by dsimp only; omega) (by dsimp only; omega) fun sd hdec hsm_f => ?_
    have hpm_rem : promoteMatch c.prev c.curr c.ver c.bkBs =
        promoteMatchingLoop c.prev c.curr c.ver c.bkBs (idx + 1) (rawNext :: remNext) := by
      rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_f]; rfl
    have hend_eq : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + BitVec.ofNat 64 (24 * (rawNext :: remNext).length) =
        pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 24 * (idx + 1) + 24 * (rawNext :: remNext).length = 24 * c.prev.length by omega]
    have hcur_bnd : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))).toNat + 24 * (rawNext :: remNext).length ≤ 2 ^ 64 := by
      have := pb.hpLe; have := pb.hpBnd
      have hle_cap : 24 * (idx + 1) + 24 * (rawNext :: remNext).length ≤ 24 * pb.pCap := by omega
      bv_omega
    have hpnb : PrevNextBounded (rawNext :: remNext) := c.hbnd_all.2 rawNext (by rw [hprev_eq]; simp)
    have hpa_rem : promoteMatchLoopPhys c.curr (rawNext :: remNext) ≤ paCur := Nat.le_trans hmax_pR hpa_in
    have hsa_rem : promoteMatchLoopSlots c.curr (rawNext :: remNext) ≤ saCur := Nat.le_trans hmax_sR hsa_in
    have hpn_rem : prevNextPhys (rawNext :: remNext) ≤ paCur := by
      dsimp only [prevNextPhys, promoteMatchLoopPhys] at hpa_rem ⊢; omega
    have hsn_rem : prevNextSlots (rawNext :: remNext) ≤ saCur := by
      dsimp only [prevNextSlots, promoteMatchLoopSlots] at hsa_rem ⊢; omega
    dsimp only [P062Ctx.iterStk, P062Ctx.recTail]
    ipm enter as [hsp, [[ha56, [ha64, [ha72, [ha80, ha400]]]], [hsd, [ha1080, [[hpCap, [hpBuf, [hpLen, [hpRest, [hcurr, [hsret, hheap]]]]]], hbk]]]]]
    simp only [hp_cap_ne0, ↓reduceIte]
    ipm have [hsl1, [hsl2, [hpU, hpBlk]]] from hyp hpRest
    ipm goal apply by p062_step15_advance c (c.b15Frame pb idx) sd (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))
      (rawNext :: remNext) paCur saCur
      (by have := pb.hpLe; have := pb.hp24c; omega) hcur_bnd hpnb hpn_rem hsn_rem ?_
    · rw [hend_eq]; dsimp only [P062Ctx.b15Frame]; ipm frame
    intro paN saN headWordN hpaN hsaN
    dsimp only [P062Ctx.b15Frame]
    ipm enter as [ha56', [ha64', [hstepN, [hrawVec, [hslRem, [hheap', [hsp, [ha72, [ha80, [ha400, [ha1080, [hpCap, [hpBuf, [hpLen, [hsl1, [hpU, [hpBlk, [hcurr, [hsret, hbk]]]]]]]]]]]]]]]]]]]
    rw [hend_eq]
    have hnext_ptr : (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + 24#64 = pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 2)) := by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add, show 24 * (idx + 1) + 24 = 24 * (idx + 2) by omega]
    have htake_next : c.prev.take (idx + 2) = c.prev.take (idx + 1) ++ [rawNext] := by
      have hlt : idx + 1 < c.prev.length := by simp at hlen_rem; omega
      rw [List.take_succ_eq_append_getElem hlt]
      have hget : c.prev[idx + 1] =
          (c.prev.take (idx + 1) ++ rawNext :: remNext)[idx + 1]'(by rw [← hprev_eq]; exact hlt) := by congr 1
      rw [hget, List.getElem_append_right (by rw [htake_len])]; simp [htake_len]
    have hprev_next : c.prev = c.prev.take (idx + 2) ++ remNext := by rw [htake_next, List.append_assoc]; exact hprev_eq
    rw [hnext_ptr]
    have hjoin_take : (RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 1)) ∗
        RustVecU8Own m.Block (pb.bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rawNext) ⊢
        RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take (idx + 2)) := by
      have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) [rawNext] pb.bufPtr
        (by have := pb.hpLe; have := pb.hp24c; rw [htake_len]; omega)
      rw [htake_len, ← htake_next] at ha; dsimp only [RustVecU8SliceOwn] at ha
      rw [AtomSep.sepConj_emp] at ha; exact Entails.of_eq ha.symm
    ipm have hslNext consuming [hsl1, hrawVec] by hjoin_take
    dsimp only [promoteMatchLoopPhys, promoteMatchLoopSlots, prevNextPhys, prevNextSlots] at hpa_rem hsa_rem hpa_out hsa_out hpaN hsaN
    have hmP : Nat.max (archiveCurrPhys c.curr) (SessionRecord1.prevSessionDecodePhys rawNext +
        Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr remNext)) = _ :=
      Nat.max_eq_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))
    have hmS : Nat.max (archiveCurrSlots c.curr) (SessionRecord1.prevSessionDecodeSlots rawNext +
        Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr remNext)) = _ :=
      Nat.max_eq_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))
    rw [hmP] at hpa_out; rw [hmS] at hsa_out
    ipm goal apply by ih rawNext (idx + 1) paN saN headWordN hprev_next (by simp at hlen_rem; omega)
      (by omega) (by omega) (by omega) (by omega) hpm_rem
    dsimp only [P062Ctx.iterStk, P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; ipm frame

/-! ## 6. Entry (`B0`–`B13`) & Top-Level `p062_entry_wp` -/

private theorem p062_split_ab0 (a : BitVec 64) :
    ptsToUninit a 1088 ⊢
      ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 40 ∗
      ptsToUninit (a + 48#64) 8 ∗ ptsToUninit (a + 56#64) 1032 := by
  ipm enter as h
  ipm have [h0, r1] consuming h by AtomSep.IPM.ptsToUninit_slice0 (total := 1088) 8 (by decide +kernel)
  ipm have [h8, r2] consuming r1 by AtomSep.IPM.ptsToUninit_slice0 (total := 1080) 40 (by decide +kernel)
  ipm have [h48, h56] consuming r2 by AtomSep.IPM.ptsToUninit_slice0 (total := 1040) 8 (by decide +kernel)
  rw [show (a + 8#64) + 40#64 = a + 48#64 by bv_omega,
      show (a + 48#64) + 8#64 = a + 56#64 by bv_omega]
  ipm frame

private theorem p062_split_ab0_8_40 (a : BitVec 64) :
    ptsToUninit (a + 8#64) 40 ⊢
      ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗
      ptsToUninit (a + 24#64) 8 ∗ ptsToUninit (a + 32#64) 8 ∗
      ptsToUninit (a + 40#64) 8 := by
  ipm enter as h
  ipm have [h8, r1] consuming h by AtomSep.IPM.ptsToUninit_slice0 (total := 40) 8 (by decide +kernel)
  ipm have [h16, r2] consuming r1 by AtomSep.IPM.ptsToUninit_slice0 (total := 32) 8 (by decide +kernel)
  ipm have [h24, r3] consuming r2 by AtomSep.IPM.ptsToUninit_slice0 (total := 24) 8 (by decide +kernel)
  ipm have [h32, h40] consuming r3 by AtomSep.IPM.ptsToUninit_slice0 (total := 16) 8 (by decide +kernel)
  rw [show (a + 8#64) + 8#64 = a + 16#64 by bv_omega,
      show (a + 16#64) + 8#64 = a + 24#64 by bv_omega,
      show (a + 24#64) + 8#64 = a + 32#64 by bv_omega,
      show (a + 32#64) + 8#64 = a + 40#64 by bv_omega]
  ipm frame

private theorem p062_split_ab0_56_1032 (a : BitVec 64) :
    ptsToUninit (a + 56#64) 1032 ⊢
      ptsToUninit (a + 56#64) 8 ∗ ptsToUninit (a + 64#64) 8 ∗
      ptsToUninit (a + 72#64) 8 ∗ ptsToUninit (a + 80#64) 320 ∗
      ptsToUninit (a + 400#64) 336 ∗ ptsToUninit (a + 736#64) 344 ∗
      ptsToUninit (a + 1080#64) 8 := by
  ipm enter as h
  ipm have [h56, r1] consuming h by AtomSep.IPM.ptsToUninit_slice0 (total := 1032) 8 (by decide +kernel)
  ipm have [h64, r2] consuming r1 by AtomSep.IPM.ptsToUninit_slice0 (total := 1024) 8 (by decide +kernel)
  ipm have [h72, r3] consuming r2 by AtomSep.IPM.ptsToUninit_slice0 (total := 1016) 8 (by decide +kernel)
  ipm have [h80, r4] consuming r3 by AtomSep.IPM.ptsToUninit_slice0 (total := 1008) 320 (by decide +kernel)
  ipm have [h400, r5] consuming r4 by AtomSep.IPM.ptsToUninit_slice0 (total := 688) 336 (by decide +kernel)
  ipm have [h736, h1080] consuming r5 by AtomSep.IPM.ptsToUninit_slice0 (total := 352) 344 (by decide +kernel)
  rw [show (a + 56#64) + 8#64 = a + 64#64 by bv_omega,
      show (a + 64#64) + 8#64 = a + 72#64 by bv_omega,
      show (a + 72#64) + 8#64 = a + 80#64 by bv_omega,
      show (a + 80#64) + 320#64 = a + 400#64 by bv_omega,
      show (a + 400#64) + 336#64 = a + 736#64 by bv_omega,
      show (a + 736#64) + 344#64 = a + 1080#64 by bv_omega]
  ipm frame

private theorem p062_step11_body (pb : P062PrevBuf c) (R : SepProp)
    (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa)
    (hcont :
      match c.prev with
      | [] =>
        ∀ paN saN, c.pa - prevNextPhys [] ≤ paN → c.sa - prevNextSlots [] ≤ saN →
          (c.spillsB11 pb ∗
            ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
            ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 0)) ∗
            ptsTo (c.ab 0 + 56#64) .full (leBytes64 pb.bufPtr) ∗
            ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 0)) ∗
            ptsTo (c.ab 0 + 72#64) .full (leBytes64 0#64) ∗
            ptsTo (c.ab 0 + 736#64) .full (leBytes64 prevIterNoneWord) ∗
            ptsToUninit (c.ab 0 + 744#64) 336 ∗ m.Heap paN saN ∗ R) ⊢ c.wp 12 []
      | raw0 :: rem0 =>
        ∀ paN saN headWord0,
          c.pa - prevNextPhys (raw0 :: rem0) ≤ paN →
          c.sa - prevNextSlots (raw0 :: rem0) ≤ saN →
          (c.spillsB11 pb ∗
            ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
            ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (raw0 :: rem0).length)) ∗
            ptsTo (c.ab 0 + 56#64) .full (leBytes64 (pb.bufPtr + 24#64)) ∗
            ptsTo (c.ab 0 + 64#64) .full (leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * (raw0 :: rem0).length))) ∗
            ptsTo (c.ab 0 + 72#64) .full (leBytes64 0#64) ∗
            P062StepOut m.Block (c.ab 0) headWord0 (decodeSessionStructureAt 100 raw0) ∗
            RustVecU8Own m.Block pb.bufPtr .full raw0 ∗
            RustVecU8SliceOwn m.Block (pb.bufPtr + 24#64) .full rem0 ∗
            m.Heap paN saN ∗ R) ⊢ c.wp 16 (c.b15Args ++ [.int .w64 headWord0])) :
    (c.spillsB0 ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 pb.bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
      ptsToUninit (c.ab 0 + 56#64) 8 ∗ ptsToUninit (c.ab 0 + 64#64) 8 ∗
      ptsToUninit (c.ab 0 + 72#64) 8 ∗ ptsToUninit (c.ab 0 + 736#64) 344 ∗
      RustVecU8SliceOwn m.Block pb.bufPtr .full c.prev ∗ m.Heap c.pa c.sa ∗ R) ⊢
    c.wp 11 [.int .w64 c.recPtr, .int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 c.sretPtr,
             .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
             .int .w64 (c.recPtr + 24#64)] := by
  ipm enter as [[h0, [h8_40, h48]], [hpBuf, [hpLen, [ha56, [ha64, [ha72, [ha736, [hsl, [hheap, hR]]]]]]]]]
  ipm have [u8, [u16, [u24, [u32, u40]]]] consuming h8_40 by p062_split_ab0_8_40 (c.ab 0)
  v5_ipm_do (prog_enter; prog_steps_block)
  rw [show BitVec.ofNat 64 c.prev.length * (24#64 : BitVec 64) = BitVec.ofNat 64 (24 * c.prev.length) by bv_omega,
      show c.ab 0 + 64#64 = (c.ab 0 + 56#64) + 8#64 by bv_omega,
      show ProofLib.V4.Val.encodeLE .w64 (.int .w64 pb.bufPtr) = leBytes64 pb.bufPtr from rfl,
      show ProofLib.V4.Val.encodeLE .w64 (.int .w64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) =
        leBytes64 (pb.bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) from rfl]
  have h24 : 24 * c.prev.length < 2 ^ 63 := by have := pb.hpLe; have := pb.hp24c; omega
  have hbnd : pb.bufPtr.toNat + 24 * c.prev.length ≤ 2 ^ 64 := by have := pb.hpLe; have := pb.hpBnd; omega
  have hpnb : PrevNextBounded c.prev := by
    cases hpr : c.prev with
    | nil => trivial
    | cons raw0 rem0 => exact c.hbnd_all.2 raw0 (by rw [hpr]; simp)
  have hpn : prevNextPhys c.prev ≤ c.pa := by
    cases hpr : c.prev with
    | nil => exact Nat.zero_le _
    | cons raw0 rem0 =>
      have := c.hpn; rw [hpr] at this; dsimp only [promoteMatchLoopPhys] at this
      dsimp only [prevNextPhys]; omega
  have hsn : prevNextSlots c.prev ≤ c.sa := by
    cases hpr : c.prev with
    | nil => exact Nat.zero_le _
    | cons raw0 rem0 =>
      have := c.hsln; rw [hpr] at this; dsimp only [promoteMatchLoopSlots] at this
      dsimp only [prevNextSlots]; omega
  v5_ipm_do (prog_ext_call! (p062Ext_call_prevNext m c.recPtr (c.ab 0 + 736#64) (c.ab 0 + 56#64)
      pb.bufPtr c.prev c.pa c.sa) => _rnext)
  · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; bv_omega,
           h24, hbnd, hpnb, hpn, hsn⟩
  dsimp only [previousSessionStatesNextSpec, gprRegs, ptsToU64]
  ipm have ⟨pure paN, pure saN, pure hnp, h736Out, ha56', ha64', hslOut, hheap'⟩ from hyp H
  obtain ⟨hpaN, hsaN⟩ := hnp
  rw [show (c.ab 0 + 56#64) + 8#64 = c.ab 0 + 64#64 by bv_omega]
  cases hpr : c.prev with
  | nil =>
    rw [hpr] at hpaN hsaN hcont
    dsimp only [PrevIterNextOutOwn, ptsToU64, RustVecU8SliceOwn]
    ipm have [h736, h744U] from hyp h736Out
    ipm ctx clear [hslOut]
    v5_ipm_do prog_steps_block
    rw [decodeLE64_leBytes64]
    simp only [show (prevIterNoneWord + 2#64 != 0#64) = false by decide +kernel,
               Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    rw [show (c.ab 0 + 736#64) + 8#64 = c.ab 0 + 744#64 by bv_omega]
    ipm goal apply by hcont paN saN hpaN hsaN
    dsimp only [P062Ctx.spillsB11]; simp only [hpr, List.length_nil]
    ipm frame
  | cons raw0 rem0 =>
    rw [hpr] at hpaN hsaN hcont
    dsimp only [RustVecU8SliceOwn]
    ipm have [hrawVec, hslRem] from hyp hslOut
    ipm have ⟨pure headWord0, pure hne2, h736, hstepBack⟩ consuming h736Out by
      p062_prevNext_to_stepOut m.Block (c.ab 0) raw0
    v5_ipm_do prog_steps_block
    have hne2' : (headWord0 + 2#64 != 0#64) = true := by rw [bne, hne2]; rfl
    simp only [hne2', ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps 1)
    ipm have hstep0 from hyp hstepBack with [hyp h736]
    ipm goal apply by hcont paN saN headWord0 hpaN hsaN
    dsimp only [P062Ctx.spillsB11]; simp only [hpr]
    ipm frame

private theorem p062_start_iter_11 (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa)
    (hpm_loop : promoteMatch c.prev c.curr c.ver c.bkBs =
      promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev) :
    (c.sretSlot ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗
      c.spillsB0 ∗ ptsToUninit (c.ab 0 + 56#64) 1032) ⊢
    c.wp 11 [.int .w64 c.recPtr, .int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 c.sretPtr,
             .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
             .int .w64 (c.recPtr + 24#64)] := by
  ipm enter as [hsret, [hprevVec, [hcurr, [hbk, [hheap, [hsp0, hab56]]]]]]
  dsimp only [RustVecVecU8Own, ptsToU64]; simp only [↓reduceIte]
  ipm have ⟨pure pCap, pure bufPtr, pure hpPure, hpCap, hpBuf, hpLen, hpRest⟩ from hyp hprevVec
  obtain ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
  let pb : P062PrevBuf c := ⟨bufPtr, pCap, hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
  ipm have [ha56, [ha64, [ha72, [ha80, [ha400, [ha736, ha1080]]]]]] consuming hab56 by
    p062_split_ab0_56_1032 (c.ab 0)
  cases hpr : c.prev with
  | nil =>
    have hpm_nil : promoteMatch c.prev c.curr c.ver c.bkBs = some (false, c.prev, c.curr) := by
      rw [hpm_loop, hpr]; rfl
    have hslEmp : (emp : SepProp) = RustVecU8SliceOwn m.Block pb.bufPtr .full c.prev := by
      rw [hpr]; rfl
    let R : SepProp :=
      c.sretSlot ∗ ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      (if pCap = 0 then emp
       else RustVecU8SliceOwn m.Block bufPtr .full [] ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * ([] : List (List (BitVec 8))).length))
           (24 * (pCap - ([] : List (List (BitVec 8))).length)) ∗
         m.Block bufPtr (24 * pCap)) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗
      ptsToUninit (c.ab 0 + 80#64) 320 ∗ ptsToUninit (c.ab 0 + 400#64) 336 ∗
      ptsToUninit (c.ab 0 + 1080#64) 8
    ipm goal apply by p062_step11_body c pb R hpa_in hsa_in ?_
    · dsimp only [R]; rw [← hslEmp]; simp only [hpr]; ipm frame
    simp only [hpr]
    intro paN saN hpaN hsaN
    dsimp only [R]
    ipm enter as [hsp11, [hpBuf, [hpLen, [ha56', [ha64', [ha72', [h736, [h744U, [hheap', [hsret, [hpCap, [hpRest, [hcurr, [hbk, [ha80, [ha400, ha1080]]]]]]]]]]]]]]]]
    have hrec_ent := p062_pack_rec_gen c pb c.prev pb.hpLe
    rw [hpr, List.length_nil] at hrec_ent
    ipm have hrec consuming [hpCap, hpBuf, hpLen, hpRest, hcurr] by hrec_ent
    rw [← hpr]
    ipm goal apply by p062_exhausted_12 c pb _
      (p062_forget_ab56_iter c pb.bufPtr (pb.bufPtr + BitVec.ofNat 64 0) 0#64 prevIterNoneWord)
      paN saN (by dsimp only [prevNextPhys] at hpaN; omega)
      (by dsimp only [prevNextSlots] at hsaN; omega) hpm_nil
    ipm frame
  | cons raw0 rem0 =>
    have hp_cap_ne0 : pCap ≠ 0 := by rw [hpr] at hpLe; simp at hpLe; omega
    simp only [hp_cap_ne0, ↓reduceIte]
    ipm have [hsl, [hpU, hpBlk]] from hyp hpRest
    let R : SepProp :=
      c.sretSlot ∗ ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
      m.Block bufPtr (24 * pCap) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗
      ptsToUninit (c.ab 0 + 80#64) 320 ∗ ptsToUninit (c.ab 0 + 400#64) 336 ∗
      ptsToUninit (c.ab 0 + 1080#64) 8
    ipm goal apply by p062_step11_body c pb R hpa_in hsa_in ?_
    · dsimp only [R, pb]; simp only [hpr]; ipm frame
    simp only [hpr]
    intro paN saN headWord0 hpaN hsaN
    dsimp only [R]
    ipm enter as [hsp11, [hpBuf, [hpLen, [ha56', [ha64', [ha72', [hstep0, [hraw0, [hslRem, [hheap', [hsret, [hpCap, [hpU, [hpBlk, [hcurr, [hbk, [ha80, [ha400, ha1080]]]]]]]]]]]]]]]]]]
    have htake1 : c.prev.take 1 = [raw0] := by rw [hpr]; rfl
    have hprev_eq0 : c.prev = c.prev.take 1 ++ rem0 := by rw [htake1, hpr]; rfl
    have hlen_gt0 : 0 < c.prev.length := by rw [hpr]; simp
    have hpn_c := c.hpn; have hsln_c := c.hsln
    rw [hpr] at hpn_c hsln_c
    dsimp only [promoteMatchLoopPhys, promoteMatchLoopSlots] at hpn_c hsln_c
    dsimp only [prevNextPhys, prevNextSlots] at hpaN hsaN
    have hslTake1 : RustVecU8Own m.Block pb.bufPtr .full raw0 ⊢
        RustVecU8SliceOwn m.Block pb.bufPtr .full (c.prev.take 1) := by
      rw [htake1]; dsimp only [RustVecU8SliceOwn]; rw [AtomSep.sepConj_emp]; exact Entails.rfl
    ipm have hsl1 consuming hraw0 by hslTake1
    ipm goal apply by p062_iter_loop c pb rem0 raw0 0 paN saN headWord0
      hprev_eq0 hlen_gt0 (by omega) (by omega) (by omega) (by omega) (by rw [← hpr]; exact hpm_loop)
    dsimp only [P062Ctx.iterStk, P062Ctx.recTail, pb]; simp only [hp_cap_ne0, ↓reduceIte, hpr]
    ipm frame

private theorem p062_pack_rec_raw :
    (RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr) ⊢
    SessionRecordRawOwn m.Block c.recPtr .full c.prev c.curr := by
  dsimp only [SessionRecordRawOwn]; ipm enter as [h1, h2]; ipm goal split; · exact c.hrec368
  ipm frame

private theorem p062_ret_b9 (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, c.prev, c.curr)) :
    (c.sretSlot ∗ SessionRecordRawOwn m.Block c.recPtr .full c.prev c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗
      c.spillsB0 ∗ ptsToUninit (c.ab 0 + 56#64) 1032) ⊢
    c.wp 9 [.int .w64 c.sretPtr] := by
  ipm enter as [[hs0, [hs8, hs9]], [hrec, [hbk, [hheap, [hsp0, hab56]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm update u56 consuming hsp0 by p062_forget_spillsB0 c
  ipm have hab0 consuming [u56, hab56] by p062_join_ab0_56_1032 c
  ipm goal apply by p062_ret_bool c true c.prev c.curr c.pa c.sa (by omega) (by omega) hpm
  ipm frame

private theorem p062_curr_check_1 (sd : ProtoSessionData) (hcurr : c.curr = some sd)
    (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa) :
    (c.sretSlot ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      SessionStructureOwn m.Block (c.recPtr + 0x18#64) .full sd ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗
      c.spillsB0 ∗ ptsToUninit (c.ab 0 + 56#64) 1032) ⊢
    c.wp 1 [.int .w64 c.recPtr, .int .w64 (BitVec.ofNat 64 c.bkBs.length), .int .w64 c.sretPtr,
            .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
            .int .w64 (c.recPtr + 24#64)] := by
  ipm enter as [hsret, [hprevVec, [hsd, [hbk, [hheap, [hsp0, hab56]]]]]]
  have hsd_split := sessionStructure_eq_head_tail320 m.Block (c.recPtr + 0x18#64) .full sd
  have htail_focus := sessionTail320_focus_abk_ver m.Block ((c.recPtr + 0x18#64) + 0x18#64) .full sd
  ipm have [pure hsd344, [hli, htail]] consuming hsd by Entails.of_eq hsd_split
  ipm have [habk, [hver, htailRest]] consuming htail by Entails.of_eq htail_focus
  have hpack_curr :
      (RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full sd.aliceBaseKey ∗
        ptsTo (c.recPtr + 352#64) .full (leBytes32 sd.sessionVersion) ∗
        P062SessionTailRest m.Block ((c.recPtr + 0x18#64) + 0x18#64) .full sd) ⊢
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr := by
    rw [hcurr]; dsimp only [OptSessionStructureOwn]
    ipm enter as [xli, [xabk, [xver, xrest]]]
    rw [hsd_split, htail_focus, show ((c.recPtr + 0x18#64) + 0x18#64) + 0x130#64 = c.recPtr + 352#64 by bv_omega]
    dsimp only [ptsToU32]; ipm goal split; · exact hsd344
    ipm frame
  dsimp only [ptsToU32]
  rw [show ((c.recPtr + 0x18#64) + 0x18#64) + 0x130#64 = c.recPtr + 352#64 by bv_omega]
  v5_ipm_do (prog_enter; prog_steps_block)
  rw [p062_effVer_ne_eq sd c.ver]
  by_cases hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true
  · simp only [hv_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    ipm have ⟨pure aCap, pure aBuf, pure haPure, haCap, haBuf, haLen, haRest⟩ consuming habk by
      unpack_vec_u8 m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) sd.aliceBaseKey
    obtain ⟨ha24, haLe, ha63, haNe, haBnd⟩ := haPure
    have hpack_abk :
        (ptsTo (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
          ptsTo (c.recPtr + 128#64) .full (leBytes64 aBuf) ∗
          ptsTo (c.recPtr + 136#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
          (if aCap = 0 then emp
           else ptsTo aBuf .full sd.aliceBaseKey ∗
             ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
             m.Block aBuf aCap)) ⊢
        RustVecU8Own m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full sd.aliceBaseKey := by
      have h := p062_pack_vec m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) aBuf aCap sd.aliceBaseKey
        ⟨ha24, haLe, ha63, haNe, haBnd⟩
      rw [show (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) + 8#64 = c.recPtr + 128#64 by bv_omega,
          show (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) + 16#64 = c.recPtr + 136#64 by bv_omega] at h
      exact h
    rw [show (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) + 8#64 = c.recPtr + 128#64 by bv_omega,
        show (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) + 16#64 = c.recPtr + 136#64 by bv_omega]
    v5_ipm_do (prog_enter; prog_steps_block)
    by_cases hlen_eq : sd.aliceBaseKey.length = c.bkBs.length
    · have hne_f : (BitVec.ofNat 64 c.bkBs.length != BitVec.ofNat 64 sd.aliceBaseKey.length) = false := by
        rw [hlen_eq]; simp
      simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      by_cases hlen0 : c.bkBs.length = 0
      · have h0_t : (BitVec.ofNat 64 c.bkBs.length == 0#64) = true := by rw [hlen0]; rfl
        simp only [h0_t, ↓reduceIte]
        have hbt : (sd.aliceBaseKey == c.bkBs) = true := by
          rw [beq_iff_eq, List.eq_nil_of_length_eq_zero (show sd.aliceBaseKey.length = 0 by omega),
              List.eq_nil_of_length_eq_zero hlen0]
        have hpm_t : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, c.prev, c.curr) := by
          rw [hcurr]; simp only [promoteMatch, sessionMatches, hv_t, hbt]; rfl
        v5_ipm_do (prog_enter; prog_steps_block)
        v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => rbb)
        ipm have pure hrbb from hyp H; dsimp only [List.headD] at hrbb
        v5_ipm_do prog_steps_block
        rw [hrbb]
        simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 1#64)) &&& 255#32 != 0#32) = true by decide +kernel, ↓reduceIte]
        ipm have habk consuming [haCap, haBuf, haLen, haRest] by hpack_abk
        ipm have hopt consuming [hli, habk, hver, htailRest] by hpack_curr
        ipm have hrec consuming [hprevVec, hopt] by p062_pack_rec_raw c
        ipm goal apply by p062_ret_b9 c hpa_in hsa_in hpm_t
        ipm frame
      · have h0_f : (BitVec.ofNat 64 c.bkBs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; have := c.hbk63; bv_omega
        have ha_cap_ne0 : aCap ≠ 0 := by omega
        simp only [h0_f, Bool.false_eq_true, ha_cap_ne0, ↓reduceIte]
        ipm have [h0s, [h8_40, h48]] from hyp hsp0
        ipm have [haData, [haU, haBlk]] from hyp haRest
        v5_ipm_do (prog_enter; prog_steps_block)
        let R5 : SepProp :=
          c.sretSlot ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
          RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
          ptsTo (c.recPtr + 352#64) .full (leBytes32 sd.sessionVersion) ∗
          P062SessionTailRest m.Block ((c.recPtr + 0x18#64) + 0x18#64) .full sd ∗
          m.Heap c.pa c.sa ∗ ptsToUninit (c.ab 0 + 56#64) 1032 ∗
          ptsTo (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
          ptsTo (c.recPtr + 128#64) .full (leBytes64 aBuf) ∗
          ptsTo (c.recPtr + 136#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
          ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
          m.Block aBuf aCap ∗ c.spillsB0
        ipm goal apply by p062_ct_loop_b5 c
          (.int .w64 (BitVec.ofNat 64 c.bkBs.length)) (.int .w64 c.sretPtr)
          (.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))))
          (.int .w64 (c.recPtr + 24#64)) (.int .w64 c.recPtr) R5
          c.bkBs sd.aliceBaseKey c.bkPtr aBuf true
          (fun h => hlen0 (by simp [h])) hlen_eq (by have := c.hbk63; omega) c.hbk_bnd (by omega) ?_
        · dsimp only [R5, P062Ctx.spillsB0]; ipm frame
        ipm enter as [hbk, [haData, hR]]
        v5_ipm_do (prog_enter; prog_steps_block)
        have hpack_haRest :
            (ptsTo aBuf .full sd.aliceBaseKey ∗
              ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
              m.Block aBuf aCap) ⊢
            (if aCap = 0 then emp
             else ptsTo aBuf .full sd.aliceBaseKey ∗
               ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
               m.Block aBuf aCap) := by
          simp only [ha_cap_ne0, ↓reduceIte]; exact Entails.rfl
        rw [list_beq_symm c.bkBs sd.aliceBaseKey]
        by_cases hbeq : (sd.aliceBaseKey == c.bkBs) = true
        · simp only [Bool.true_and, hbeq, ↓reduceIte,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
          v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => rbb)
          ipm have pure hrbb from hyp H; dsimp only [List.headD] at hrbb
          v5_ipm_do prog_steps_block
          rw [hrbb]
          simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 1#64)) &&& 255#32 == 0#32) = false by decide +kernel, Bool.false_eq_true, ↓reduceIte]
          have hpm_t : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, c.prev, c.curr) := by
            rw [hcurr]; simp only [promoteMatch, sessionMatches, hv_t, hbeq]; rfl
          dsimp only [R5]
          ipm have [hsret, [hprevVec, [hli, [hver, [htailRest, [hheap, [hab56, [haCap, [haBuf, [haLen, [haU, [haBlk, hsp0]]]]]]]]]]]] from hyp hR
          ipm have haRest consuming [haData, haU, haBlk] by hpack_haRest
          ipm have habk consuming [haCap, haBuf, haLen, haRest] by hpack_abk
          ipm have hopt consuming [hli, habk, hver, htailRest] by hpack_curr
          ipm have hrec consuming [hprevVec, hopt] by p062_pack_rec_raw c
          ipm goal apply by p062_ret_b9 c hpa_in hsa_in hpm_t
          ipm frame
        · have hbf : (sd.aliceBaseKey == c.bkBs) = false := Bool.eq_false_iff.mpr hbeq
          simp only [Bool.true_and, hbf, Bool.false_eq_true, ↓reduceIte,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl]
          v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => rbb)
          ipm have pure hrbb from hyp H; dsimp only [List.headD] at hrbb
          v5_ipm_do prog_steps_block
          rw [hrbb]
          simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 0#64)) &&& 255#32 == 0#32) = true by decide +kernel, ↓reduceIte]
          have hpm_f : promoteMatch c.prev c.curr c.ver c.bkBs =
              promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev := by
            rw [hcurr]; simp only [promoteMatch, sessionMatches, hv_t, hbf]; rfl
          dsimp only [R5]
          ipm have [hsret, [hprevVec, [hli, [hver, [htailRest, [hheap, [hab56, [haCap, [haBuf, [haLen, [haU, [haBlk, hsp0]]]]]]]]]]]] from hyp hR
          ipm have haRest consuming [haData, haU, haBlk] by hpack_haRest
          ipm have habk consuming [haCap, haBuf, haLen, haRest] by hpack_abk
          ipm have hopt consuming [hli, habk, hver, htailRest] by hpack_curr
          ipm goal apply by p062_start_iter_11 c hpa_in hsa_in hpm_f
          ipm frame
    · have hne_t : (BitVec.ofNat 64 c.bkBs.length != BitVec.ofNat 64 sd.aliceBaseKey.length) = true := by
        rw [bne_iff_ne]; have := c.hbk63; bv_omega
      have hbf : (sd.aliceBaseKey == c.bkBs) = false := beq_false_of_ne fun h => hlen_eq (congrArg List.length h)
      have hpm_f : promoteMatch c.prev c.curr c.ver c.bkBs =
          promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev := by
        rw [hcurr]; simp only [promoteMatch, sessionMatches, hv_t, hbf]; rfl
      simp only [hne_t, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      v5_ipm_do (prog_enter; prog_steps_block)
      v5_ipm_do (prog_ext_call! (p062Ext_call_bb m c.recPtr) => rbb)
      ipm have pure hrbb from hyp H; dsimp only [List.headD] at hrbb
      v5_ipm_do prog_steps_block
      rw [hrbb]
      simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 0#64)) &&& 255#32 == 0#32) = true by decide +kernel, ↓reduceIte]
      ipm have habk consuming [haCap, haBuf, haLen, haRest] by hpack_abk
      ipm have hopt consuming [hli, habk, hver, htailRest] by hpack_curr
      ipm goal apply by p062_start_iter_11 c hpa_in hsa_in hpm_f
      ipm frame
  · have hv_f : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = false := Bool.eq_false_iff.mpr hv_t
    simp only [hv_f, Bool.not_false, ↓reduceIte]
    have hpm_f : promoteMatch c.prev c.curr c.ver c.bkBs =
        promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev := by
      rw [hcurr]; simp only [promoteMatch, sessionMatches, hv_f]; rfl
    ipm have hopt consuming [hli, habk, hver, htailRest] by hpack_curr
    ipm goal apply by p062_start_iter_11 c hpa_in hsa_in hpm_f
    ipm frame

private theorem p062_entry_wp (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa) :
    (c.sretSlot ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.ab 0) 1088) ⊢
    c.wp 0 [.int .w64 c.sretPtr, .int .w64 c.recPtr, .int .w64 (BitVec.ofNat 64 c.ver),
            .int .w64 c.bkPtr, .int .w64 (BitVec.ofNat 64 c.bkBs.length)] := by
  ipm enter as [hsret, [hprevVec, [hcurr, [hbk, [hheap, hab0]]]]]
  ipm have [u0, [u8_40, [u48, u56_1032]]] consuming hab0 by p062_split_ab0 (c.ab 0)
  cases hcurr_eq : c.curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    ipm have ⟨pure tail, pure htail, h24, h32⟩ from hyp hcurr
    v5_ipm_do (prog_enter; prog_steps_block)
    rw [decodeLE64_leBytes64]
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide +kernel, ↓reduceDIte, ↓reduceIte]
    have hpm_none : promoteMatch c.prev c.curr c.ver c.bkBs =
        promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev := by rw [hcurr_eq]; rfl
    have hpack_none :
        (ptsTo (c.recPtr + 24#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo (c.recPtr + 24#64 + 8#64) .full tail) ⊢
        OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr := by
      rw [hcurr_eq]; dsimp only [OptSessionStructureOwn, ptsToU64]
      ipm enter as [x1, x2]; ipm goal exists tail; ipm goal split; · exact htail
      ipm frame
    ipm have hopt consuming [h24, h32] by hpack_none
    ipm goal apply by p062_start_iter_11 c hpa_in hsa_in hpm_none
    dsimp only [P062Ctx.spillsB0]; ipm frame
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    ipm have [pure hsd344, [hli, htail]] consuming hcurr by
      Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.recPtr + 0x18#64) .full sd)
    ipm have ⟨pure cCap, pure cBuf, pure hcPure, hcCap, hcBuf, hcLen, hcRest⟩ consuming hli by
      unpack_vec_u8 m.Block (c.recPtr + 0x18#64) sd.localIdentityPublic
    obtain ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    v5_ipm_do (prog_enter; prog_steps_block)
    simp only [ofNat64_add_one_ne_zero hc63, Bool.false_eq_true, ↓reduceIte]
    ipm have hli' consuming [hcCap, hcBuf, hcLen, hcRest] by
      p062_pack_vec m.Block (c.recPtr + 0x18#64) cBuf cCap sd.localIdentityPublic ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩
    have hpack_sd : (RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
        SessionTail320Own m.Block ((c.recPtr + 0x18#64) + 0x18#64) .full sd) ⊢
        SessionStructureOwn m.Block (c.recPtr + 0x18#64) .full sd := by
      rw [sessionStructure_eq_head_tail320]
      ipm enter as [x1, x2]; ipm goal split; · exact hsd344
      ipm frame
    ipm have hsd consuming [hli', htail] by hpack_sd
    ipm goal apply by p062_curr_check_1 c sd hcurr_eq hpa_in hsa_in
    dsimp only [P062Ctx.spillsB0]; ipm frame

end P062Proofs

public section

section PromoteMatchingExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
  (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
  (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
  (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
  (ver : Nat) (bkBs : List (BitVec 8))
  (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
  (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
  (hbnd_all : PromoteMatchingBounded prev curr)
  (hpn : promoteMatchLoopPhys curr prev ≤ physNeed)
  (hsln : promoteMatchLoopSlots curr prev ≤ slotsNeed)
  (hsn : promoteMatchStackNeed m ≤ stackNeed)
include codecs hmemmove hbb hrec_nz hrec_al hbnd_all hpn hsln hsn

theorem session_record_promote_matching_atom_ok
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr promoteMatchingSessionAtom.id) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hmcs_ge : promoteMatchSubStack m ≤ stackNeed - 1184 := by unfold promoteMatchStackNeed at hsn; omega
  have hprev_le : prevNextStackNeed m ≤ stackNeed - 1184 := Nat.le_trans (Nat.le_max_left _ _) hmcs_ge
  have harch_le : archiveStackNeed m ≤ stackNeed - 1184 := Nat.le_trans (Nat.le_max_right _ _) hmcs_ge
  have hExt := p062Ext_sound m codecs hmemmove hbb recPtr (stackNeed - 1184)
    hrec_nz hrec_al hprev_le harch_le h169_nz hpl halloc hsess hro hfmt hrt hm
  have hLinked := p062Prog_linked m recPtr (stackNeed - 1184) hpl hsess hExt
  let abiSpec := sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
    prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed
  refine abiCallOk_of_wpProgCall_sret_first (sym := 11) (ccId := 0) (tp := 0#64) (nArgs := 4)
    hLinked (by rfl)
    (by change 1184 + (stackNeed - 1184) ≤ stackNeed; unfold promoteMatchStackNeed at hsn; omega)
    (fun s xs => abiSpec.pre (sretRegs s xs))
    (fun s xs => abiSpec.post (sretRegs s xs) {})
    (fun rb => by dsimp only [aapcs64GprVals, sretRegs, abiSpec, sessionRecordPromoteMatchingSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [aapcs64GprVals, sretRegs, abiSpec, sessionRecordPromoteMatchingSpec]; exact Entails.rfl)
    ?_ (by rfl)
  intro sretA xs hLen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hLen
  dsimp only [abiSpec, sretRegs, sessionRecordPromoteMatchingSpec]
  ipm enter as [pers hctx, [pure hpre, [hsret, [hrec, [hbk, hheap]]]]]
  obtain ⟨hx8, hx0, hx1, hx2, hx3, _hver63, hbk63, _hsret_al, hsret16, hbk_bnd, hpa_in, hsa_in⟩ := hpre
  subst sretA a0 a1 a2 a3
  ipm have [hs0, [hs8, hs9]] consuming hsret by split_sret16 sretPtr
  ipm update exists pad7, [pure hpad7, hs9Mem] from hyp hs9
  v5_ipm_do prog_inline
  intro ab _habPred
  rw [p062_l2_allocas]
  dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  ipm enter as [[pers hctx, [[[[[hrec, hbk], hheap], hs0], hs8], hs9Mem]], [pure hab0, [hab0Mem, hemp]]]
  ipm ctx clear [hemp]
  dsimp only [SessionRecordRawOwn]
  ipm have [pure hrec368, [hprevVec, hcurr]] from hyp hrec
  let c : P062Ctx m :=
    { ab, sretPtr, pad7, recPtr, bkPtr, dqBk, prev, curr, ver, bkBs,
      pa := physAvail, sa := slotsAvail, pn := physNeed, sln := slotsNeed, sn := stackNeed,
      hpad7, hrec_nz, hrec_al, hrec368, hsret16, hbk63, hbk_bnd, hab0, hbnd_all, hpn, hsln, hsn }
  ipm goal apply by p062_entry_wp c hpa_in hsa_in
  dsimp only [P062Ctx.sretSlot]
  ipm frame

theorem session_record_promote_matching_sym_ok
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteMatchingSym; rw [hpl.sym_33]
  exact session_record_promote_matching_atom_ok m codecs hmemmove hbb sretPtr recPtr bkPtr dqBk
    prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_all hpn hsln hsn h169_nz hpl halloc hsess hro hfmt hrt hm

end PromoteMatchingExports

end

end LibsignalBinary.Proofs.Protocol.SessionRecord5
