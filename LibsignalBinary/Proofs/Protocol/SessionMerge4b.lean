/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P029` (`SessionStructure::merge_field`) Scalar & Bytes Arms (`SessionMerge4b`)

Proves the 4 `int32::merge` arms (`tags = 1, 5, 10, 11`) and 5 `bytes::merge` arms
(`tags = 2, 3, 4, 13, 15`) of `<SessionStructure as Message>::merge_field` parameterized by
`ProtoMergeEnv`, for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU64
  ptsToUninit regsOwn Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP mergeInt32
  mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (prostDecodeErrLe_of_err0)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (reaches_err0_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_post_call SsSavedArea
  pack_session_structure ss_uninit160_8_8_144 add_off_bound
  reaches_ss_err_from_tier ss_ok_ret_at_760 ss_err_push_le2_at_758)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)
open LibsignalBinary.Generated.Protocol (
  cst16_off6d0Atom cst16_off640Atom cst16_off6e0Atom cst8_off110Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_152Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_153Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_158Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_159Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_160Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_162Atom)

attribute [local simp]
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  mov_w_trunc8 mov_w_trunc32

private theorem ss_arm_err_push_at_758 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hpa : physOut + E.errPushP ≤ errPIn) (hsa : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = rb.sp - 240#64 + 8#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen) (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x758#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs none physOut slotsOut rb) := by
  refine reaches_ss_err_from_tier E 0 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs none
    errPIn errSIn physOut slotsOut rb (by decide) rfl hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ hpaE hsaE => ?_
  refine Reaches.mono_pre ?_
    (ss_err_push_le2_at_758 (r := r) mErr depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      msgPtr msgLen fieldPtr fieldLen dq sd bs none paE saE paFloorE saFloorE rb
      hsp (by rw [hCh]; exact hsp512) hd2 rfl (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext hs hx0 hx1 hx2 hx3 hx4)
  dsimp only [SsSavedArea, ptsToU64]; rw [hSub, hBlk]
  sep_rw [prostDecodeErrLe_of_err0 E.Block 2 errPtr]; sep_frame

private theorem ss_arm_regs_eq {rb r : MachineRegs} {selfPtr bufPtrPtr : BitVec 64}
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr) (hx3 : r.x3 = bufPtrPtr) :
    r = { r with
        x0 := selfPtr, x3 := bufPtrPtr,
        x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
  have h1 := hs.1; have h2 := hs.2.1
  cases r; dsimp at h1 h2 hx0 hx3; subst h1 h2 hx0 hx3; rfl

private theorem ss_cur0 (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs =
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
  simp

/-! ## 1. `int32::merge` Arms (`tags = 1, 5, 10, 11`) -/

section Int32Arms

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
  (E : ProtoMergeEnv onExit pl ctx) (depth : Nat) (wt : WireType)
  (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (sd : ProtoSessionData) (bs : List (BitVec 8))
  (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
  (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
  (hd2 : 2 ≤ depth) (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
  (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
  (hpa_in : E.errP ≤ paCur) (hsa_in : E.errS ≤ saCur)
  (hpa_out : physOut ≤ paCur - E.errP) (hsa_out : slotsOut ≤ saCur - E.errS)
  (hpl : ProtocolPlacementCore pl)
  (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
  (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
  (hx2 : r.x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx3 : r.x3 = bufPtrPtr)

include hsp hsp512 hd2 hbs_cap hbnd hpa_in hsa_in hpa_out hsa_out hpl hcode hs hx0 hx2 hx3

/-- `tag = 1` (`+0x040`, `session_version : i32` at `+0x148`). -/
theorem ss_arm_tag1_at_040 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x040#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 1 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.1; have hsum := E.err_sum_eq
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x04c
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps
  have hval4 := add_off_bound h344 (off := 0x148) (sz := 4) (by decide)
  rw [ss_cur0]
  sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x148#64) bufPtrPtr slicePtr dataPtr dq
    sd.sessionVersion bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeInt32 wt bs with
  | some p =>
    rcases p with ⟨val, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with sessionVersion := val } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with sessionVersion := val }
        bs bs' _ paCur saCur physOut slotsOut rb hsp hsp512 rfl (by omega) (by omega) hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_152Atom.id) 15#64
          dq sd bs (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega)
          hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 5` (`+0x0a4`, `previous_counter : i32` at `+0x14c`). -/
theorem ss_arm_tag5_at_0a4 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x0a4#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 5 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.1; have hsum := E.err_sum_eq
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x0b0
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps
  have hval4 := add_off_bound h344 (off := 0x14c) (sz := 4) (by decide)
  rw [ss_cur0]
  sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x14c#64) bufPtrPtr slicePtr dataPtr dq
    sd.previousCounter bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeInt32 wt bs with
  | some p =>
    rcases p with ⟨val, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with previousCounter := val } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with previousCounter := val }
        bs bs' _ paCur saCur physOut slotsOut rb hsp hsp512 rfl (by omega) (by omega) hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr cst16_off640Atom.id) 16#64
          dq sd bs (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega)
          hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 10` (`+0x3a0`, `remote_registration_id : i32` at `+0x150`). -/
theorem ss_arm_tag10_at_3a0 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x3a0#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 10 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.1; have hsum := E.err_sum_eq
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x3ac
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps
  have hval4 := add_off_bound h344 (off := 0x150) (sz := 4) (by decide)
  rw [ss_cur0]
  sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x150#64) bufPtrPtr slicePtr dataPtr dq
    sd.remoteRegistrationId bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeInt32 wt bs with
  | some p =>
    rcases p with ⟨val, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with remoteRegistrationId := val } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with remoteRegistrationId := val }
        bs bs' _ paCur saCur physOut slotsOut rb hsp hsp512 rfl (by omega) (by omega) hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_158Atom.id) 22#64
          dq sd bs (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega)
          hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 11` (`+0x374`, `local_registration_id : i32` at `+0x154`). -/
theorem ss_arm_tag11_at_374 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x374#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 11 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.1; have hsum := E.err_sum_eq
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x380
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps
  have hval4 := add_off_bound h344 (off := 0x154) (sz := 4) (by decide)
  rw [ss_cur0]
  sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x154#64) bufPtrPtr slicePtr dataPtr dq
    sd.localRegistrationId bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeInt32 wt bs with
  | some p =>
    rcases p with ⟨val, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with localRegistrationId := val } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with localRegistrationId := val }
        bs bs' _ paCur saCur physOut slotsOut rb hsp hsp512 rfl (by omega) (by omega) hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_159Atom.id) 21#64
          dq sd bs (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega)
          hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

end Int32Arms

/-! ## 2. `bytes::merge` Arms (`tags = 2, 3, 4, 13, 15`) -/

section BytesArms

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
  (E : ProtoMergeEnv onExit pl ctx) (depth : Nat) (wt : WireType)
  (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (sd : ProtoSessionData) (bs : List (BitVec 8))
  (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
  (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
  (hd2 : 2 ≤ depth) (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
  (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
  (hpa_in : E.bytesP wt bs ≤ paCur) (hsa_in : E.bytesS wt bs ≤ saCur)
  (hpa_out : physOut ≤ paCur - E.bytesP wt bs) (hsa_out : slotsOut ≤ saCur - E.bytesS wt bs)
  (hpl : ProtocolPlacementCore pl)
  (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
  (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
  (hx2 : r.x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx3 : r.x3 = bufPtrPtr)

include hsp hsp512 hd2 hbs_cap hbnd hpa_in hsa_in hpa_out hsa_out hpl hcode hs hx0 hx2 hx3

/-- `tag = 2` (`+0x24c`, `local_identity_public : Vec<u8>` at `+0x00`). -/
theorem ss_arm_tag2_at_24c :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x24c#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 2 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.1
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x258
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps; rw [ss_cur0]
  sym_call (E.sub_bytes_merge_ok wt selfPtr bufPtrPtr slicePtr dataPtr dq sd.localIdentityPublic bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeBytes wt bs with
  | some p =>
    rcases p with ⟨valBs, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with localIdentityPublic := valBs } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with localIdentityPublic := valBs }
        bs bs' _ (paCur - E.bytesP wt bs) (saCur - E.bytesS wt bs) physOut slotsOut rb hsp hsp512 rfl hpa_out hsa_out hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_162Atom.id) 21#64
          dq sd bs ((paCur - E.bytesP wt bs) + E.errPushP) ((saCur - E.bytesS wt bs) + E.errPushS)
          physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 3` (`+0x220`, `remote_identity_public : Vec<u8>` at `+0x18`). -/
theorem ss_arm_tag3_at_220 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x220#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 3 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.1
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x22c
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps; rw [ss_cur0]
  sym_call (E.sub_bytes_merge_ok wt (selfPtr + 0x18#64) bufPtrPtr slicePtr dataPtr dq sd.remoteIdentityPublic bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeBytes wt bs with
  | some p =>
    rcases p with ⟨valBs, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with remoteIdentityPublic := valBs } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with remoteIdentityPublic := valBs }
        bs bs' _ (paCur - E.bytesP wt bs) (saCur - E.bytesS wt bs) physOut slotsOut rb hsp hsp512 rfl hpa_out hsa_out hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_153Atom.id) 22#64
          dq sd bs ((paCur - E.bytesP wt bs) + E.errPushP) ((saCur - E.bytesS wt bs) + E.errPushS)
          physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 4` (`+0x1c0`, `root_key : Vec<u8>` at `+0x30`). -/
theorem ss_arm_tag4_at_1c0 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x1c0#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 4 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.1
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x1cc
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps; rw [ss_cur0]
  sym_call (E.sub_bytes_merge_ok wt (selfPtr + 0x30#64) bufPtrPtr slicePtr dataPtr dq sd.rootKey bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeBytes wt bs with
  | some p =>
    rcases p with ⟨valBs, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with rootKey := valBs } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with rootKey := valBs }
        bs bs' _ (paCur - E.bytesP wt bs) (saCur - E.bytesS wt bs) physOut slotsOut rb hsp hsp512 rfl hpa_out hsa_out hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr cst8_off110Atom.id) 8#64
          dq sd bs ((paCur - E.bytesP wt bs) + E.errPushP) ((saCur - E.bytesS wt bs) + E.errPushS)
          physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 13` (`+0x06c`, `alice_base_key : Vec<u8>` at `+0x60`). -/
theorem ss_arm_tag13_at_06c :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x06c#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 13 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.1
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x078
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps; rw [ss_cur0]
  sym_call (E.sub_bytes_merge_ok wt (selfPtr + 0x60#64) bufPtrPtr slicePtr dataPtr dq sd.aliceBaseKey bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeBytes wt bs with
  | some p =>
    rcases p with ⟨valBs, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with aliceBaseKey := valBs } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with aliceBaseKey := valBs }
        bs bs' _ (paCur - E.bytesP wt bs) (saCur - E.bytesS wt bs) physOut slotsOut rb hsp hsp512 rfl hpa_out hsa_out hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_160Atom.id) 14#64
          dq sd bs ((paCur - E.bytesP wt bs) + E.errPushP) ((saCur - E.bytesS wt bs) + E.errPushS)
          physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

/-- `tag = 15` (`+0x0d0`, `pq_ratchet_state : Vec<u8>` at `+0x78`). -/
theorem ss_arm_tag15_at_0d0 :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x0d0#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 15 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.1
  have hv := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x0dc
  sym_open_inv [SessionStructureOwn] as ⟨h344⟩
  rw [ss_arm_regs_eq hs hx0 hx3]; dsimp only [SsSavedArea]; sym_steps; rw [ss_cur0]
  sym_call (E.sub_bytes_merge_ok wt (selfPtr + 0x78#64) bufPtrPtr slicePtr dataPtr dq sd.pqRatchetState bs bs paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›; dsimp only [mergeSessionStructureField]
  cases mergeBytes wt bs with
  | some p =>
    rcases p with ⟨valBs, bs'⟩; dsimp only [Option.map]; sym_open_inv as ⟨hx0_0, _, _⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [pack_session_structure E.Block selfPtr { sd with pqRatchetState := valBs } h344]; sep_frame)
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq { sd with pqRatchetState := valBs }
        bs bs' _ (paCur - E.bytesP wt bs) (saCur - E.bytesS wt bs) physOut slotsOut rb hsp hsp512 rfl hpa_out hsa_out hcode (ssSavedRegs_post_call rOk hs hcall_cs) rfl)
  | none =>
    dsimp only [Option.map]
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exact absurd (by simpa using hcbz) herr_nz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0x758; sym_bind_regs rErr
      refine Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_rw [pack_session_structure E.Block selfPtr sd h344]; sep_frame)
        (ss_arm_err_push_at_758 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr cst16_off6e0Atom.id) 16#64
          dq sd bs ((paCur - E.bytesP wt bs) + E.errPushP) ((saCur - E.bytesS wt bs) + E.errPushS)
          physOut slotsOut rb hsp hsp512 hd2 (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

end BytesArms

end LibsignalBinary.Proofs.Protocol.SessionMerge4b
