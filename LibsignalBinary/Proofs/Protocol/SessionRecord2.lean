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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMutators1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionRecord::archive_current_state_inner` (`P065`, `Protocol.SessionRecord2`)

Proves the `0-sorry` `AbiCallOk` contract (`archive_current_state_inner_atom_ok`) for
`SessionRecord::archive_current_state_inner` (`103` instructions, `archiveCurrentStateInnerAtom`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append ptsToUninit_zero ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepImp_intro sepImp_mp sepImp_mp_symm
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx MuslAllocDepsCtx
  memcpyUninitSpec memcpy_uninit_sym_ok memmoveInBufSpec memmove_in_buf_sym_ok
)
open LibsignalBinary.Proofs.Runtime.Defs (
  growOneVecU8Sym rawVecGrowOne24Cap rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  grow_one_vec_u8_fresh_in_runtime_ctx grow_one_vec_u8_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingPreKeyData ProtoPendingKyberData
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  sessionStructureEncodedLen sessionStructureEncodedLenSpec session_structure_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_pure_4th
  reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  max_malloc_req_lt_pow63 alloc_u8_pure
  RelocAt reloc_hdr24 reloc_ppk_tail reloc_sessionStructure reaches_forget_reloc
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx
  slt_one_eq_true_iff ofNat64_sub_one cmn3_hi_false leBytes128_pair64
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  archiveCurrentStateInnerAtom
  clearPending promotePrev
  ProtocolSessionRecordCodecs
  encodeSessionStructure_length encode_raw_zero_atom_ok
  reloc_vecU8Slice rustVecU8SliceOwn_append rustVecU8SliceOwn_split_at writeSlice_prepend_24
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)

/-! ## 1. `memmove` Discharge, `prev`-Independent Archive Budgets, & `P065` `AbiSpec` -/

/-- Discharges `memmoveInBufSpec` at `pl.symAddr "memmove"` from `MuslRustLeavesPlacement` and
`MuslRustLeavesCtx`. -/
theorem memmove_in_buf_of_musl {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hmusl : MuslRustLeavesPlacement pl) (hmctx : ctx ⊢ MuslRustLeavesCtx pl)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx
    (Entails.trans hmctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff
      hmusl.sym_memmove hmusl.sym_memcpy hmusl.ndef_memcpy hmusl.ven_memmove_memcpy)

/-- Allocation-size non-OOM condition on `curr` for `archive_current_state_inner` (`0` condition on
`prev`: when `40 ≤ prev.length`, `prev.dropLast.length < cap` skips `grow_one`; when
`prev.length ≤ 39`, `24 * rawVecGrowOne24Cap cap ≤ 1872 ≤ MAX_MALLOC_REQ`). -/
@[expose] def ArchiveCurrBounded : Option ProtoSessionData → Prop
  | none => True
  | some sd => sessionStructureEncodedLen (clearPending sd) ≤ MAX_MALLOC_REQ

/-- `prev`-independent physical-memory ceiling for `archive_current_state_inner`. -/
@[expose] def archiveCurrPhys : Option ProtoSessionData → Nat
  | none => 0
  | some sd =>
    mallocPhysCost (Nat.max 1 (sessionStructureEncodedLen (clearPending sd))) +
      Nat.max (mallocPhysCost 96) (reallocPhysCost 1872)

/-- `prev`-independent `vaSlots` ceiling for `archive_current_state_inner`. -/
@[expose] def archiveCurrSlots : Option ProtoSessionData → Nat
  | none => 0
  | some sd =>
    mallocSlotsCost (Nat.max 1 (sessionStructureEncodedLen (clearPending sd))) +
      Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872)

/-- Stack budget for `P065` `archive_current_state_inner` (`464` B frame + max callee stack). -/
@[expose] def archiveStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  464 + Nat.max 320
    (Nat.max (128 + m.freeStackNeed)
      (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))

/-- `AbiSpec` for `P065` `SessionRecord::archive_current_state_inner(recPtr @ x0) -> bool @ w0`. -/
@[expose] def archiveCurrentStateInnerSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := archiveStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ ArchiveCurrBounded curr ∧
      archiveCurrPhys curr ≤ physAvail ∧ archiveCurrSlots curr ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn m.Block recPtr .full prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ pa sa : Nat,
      ⌜rb'.x0 = (if curr.isSome then 1#64 else 0#64) ∧
        physAvail - archiveCurrPhys curr ≤ pa ∧
        slotsAvail - archiveCurrSlots curr ≤ sa⌝ ∗
      SessionRecordRawOwn m.Block recPtr .full (promotePrev prev curr) none ∗
      m.Heap pa sa

@[simp] theorem archiveCurrentStateInnerSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (recPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    (archiveCurrentStateInnerSpec m recPtr prev curr pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem archiveCurrentStateInnerSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (recPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    (archiveCurrentStateInnerSpec m recPtr prev curr pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Arithmetic & Callee-Saved Helpers -/

theorem grow24_le39_bounds {oldCap : Nat} (hle : oldCap ≤ 39) :
    24 * rawVecGrowOne24Cap oldCap ≤ MAX_MALLOC_REQ ∧
    reallocPhysCost (24 * rawVecGrowOne24Cap oldCap) ≤ reallocPhysCost 1872 ∧
    reallocSlotsCost (24 * rawVecGrowOne24Cap oldCap) ≤ reallocSlotsCost 1872 := by
  match oldCap with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37
  | 38 | 39 => decide
  | n + 40 => omega

theorem ule_39_iff {n : Nat} (h : n < 2 ^ 63) :
    decide (BitVec.ofNat 64 n ≤ 39#64) = true ↔ n ≤ 39 := by
  have htn : (BitVec.ofNat 64 n).toNat = n := ofNat64_toNat (by omega)
  rw [decide_eq_true_eq, BitVec.le_def, htn, show (39#64 : BitVec 64).toNat = 39 from rfl]

theorem mul24_madd_eq (base : BitVec 64) {n : Nat} (h : 24 * n < 2 ^ 63) :
    base + BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) =
      base + BitVec.ofNat 64 (24 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 from rfl,
    BitVec.toNat_mul, ofNat64_toNat (by omega), show (24#64 : BitVec 64).toNat = 24 from rfl,
    ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem mul24_shl_eq {n : Nat} (h : 24 * n < 2 ^ 63) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3).toNat = 24 * n := by
  have h1 : (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (2 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : BitVec.ofNat 64 n + BitVec.ofNat 64 (2 * n) = BitVec.ofNat 64 (3 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1, h2, BitVec.toNat_shiftLeft, ofNat64_toNat (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-- Callee-saved registers NOT saved in `P065`'s frame (`x24..x27` and `d8..d15`). -/
@[expose] def CsP065 (rb0 rb : MachineRegs) : Prop :=
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem csP065_refl (r : MachineRegs) : CsP065 r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem csP065_merge {r0 rx rs r2 : MachineRegs} (hx : CsP065 r0 rx) (hs : CsP065 r0 rs)
    (h24 : r2.x24 = rx.x24 := by rfl) (h25 : r2.x25 = rx.x25 := by rfl)
    (h26 : r2.x26 = rx.x26 := by rfl) (h27 : r2.x27 = rx.x27 := by rfl)
    (vd8 : r2.simd.v8 = rs.simd.v8 := by rfl) (vd9 : r2.simd.v9 = rs.simd.v9 := by rfl)
    (vd10 : r2.simd.v10 = rs.simd.v10 := by rfl) (vd11 : r2.simd.v11 = rs.simd.v11 := by rfl)
    (vd12 : r2.simd.v12 = rs.simd.v12 := by rfl) (vd13 : r2.simd.v13 = rs.simd.v13 := by rfl)
    (vd14 : r2.simd.v14 = rs.simd.v14 := by rfl) (vd15 : r2.simd.v15 = rs.simd.v15 := by rfl) :
    CsP065 r0 r2 := by
  rcases hx with ⟨a24, a25, a26, a27, _, _, _, _, _, _, _, _⟩
  rcases hs with ⟨_, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨h24.trans a24, h25.trans a25, h26.trans a26, h27.trans a27,
    by rw [vd8]; exact d8, by rw [vd9]; exact d9, by rw [vd10]; exact d10, by rw [vd11]; exact d11,
    by rw [vd12]; exact d12, by rw [vd13]; exact d13, by rw [vd14]; exact d14, by rw [vd15]; exact d15⟩

theorem csP065_upd {r0 r1 r2 : MachineRegs} (h : CsP065 r0 r1)
    (h24 : r2.x24 = r1.x24 := by rfl) (h25 : r2.x25 = r1.x25 := by rfl)
    (h26 : r2.x26 = r1.x26 := by rfl) (h27 : r2.x27 = r1.x27 := by rfl)
    (vd8 : r2.simd.v8 = r1.simd.v8 := by rfl) (vd9 : r2.simd.v9 = r1.simd.v9 := by rfl)
    (vd10 : r2.simd.v10 = r1.simd.v10 := by rfl) (vd11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (vd12 : r2.simd.v12 = r1.simd.v12 := by rfl) (vd13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (vd14 : r2.simd.v14 = r1.simd.v14 := by rfl) (vd15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    CsP065 r0 r2 :=
  csP065_merge h h h24 h25 h26 h27 vd8 vd9 vd10 vd11 vd12 vd13 vd14 vd15

theorem csP065_call {r0 rx rs r1' r2 : MachineRegs} (hx : CsP065 r0 rx) (hs : CsP065 r0 rs)
    (h2 : CalleeSavedPreserved r1' r2)
    (h24 : r1'.x24 = rx.x24 := by rfl) (h25 : r1'.x25 = rx.x25 := by rfl)
    (h26 : r1'.x26 = rx.x26 := by rfl) (h27 : r1'.x27 = rx.x27 := by rfl)
    (hvd8 : r1'.simd.v8 = rs.simd.v8 := by rfl) (hvd9 : r1'.simd.v9 = rs.simd.v9 := by rfl)
    (hvd10 : r1'.simd.v10 = rs.simd.v10 := by rfl) (hvd11 : r1'.simd.v11 = rs.simd.v11 := by rfl)
    (hvd12 : r1'.simd.v12 = rs.simd.v12 := by rfl) (hvd13 : r1'.simd.v13 = rs.simd.v13 := by rfl)
    (hvd14 : r1'.simd.v14 = rs.simd.v14 := by rfl) (hvd15 : r1'.simd.v15 = rs.simd.v15 := by rfl) :
    CsP065 r0 r2 := by
  rcases hx with ⟨a24, a25, a26, a27, _, _, _, _, _, _, _, _⟩
  rcases hs with ⟨_, _, _, _, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rcases h2 with ⟨_, _, _, _, _, b24, b25, b26, b27, _, _, _, b8, b9, b10, b11, b12, b13, b14, b15⟩
  rw [hvd8] at b8; rw [hvd9] at b9; rw [hvd10] at b10; rw [hvd11] at b11
  rw [hvd12] at b12; rw [hvd13] at b13; rw [hvd14] at b14; rw [hvd15] at b15
  exact ⟨b24.trans (h24.trans a24), b25.trans (h25.trans a25),
    b26.trans (h26.trans a26), b27.trans (h27.trans a27),
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11,
    b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15⟩

/-! ## 3. Stage 1 (`+0x048..+0x084`): Cap-40 Pop on `previous_sessions` -/

@[expose] def PoppedVecVecU8Own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vs : List (List (BitVec 8))) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      vs.length ≤ cap ∧ (vs.length < cap ∨ cap ≤ 39) ∧
      cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vs.length) ∗
    (if cap = 0 then emp
     else RustVecU8SliceOwn block bufPtr .full vs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length)) ∗
       block bufPtr (24 * cap))

theorem p065_pop_prev_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF recPtr : BitVec 64) (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hst : m.freeStackNeed ≤ stRem)
    (prev : List (List (BitVec 8)))
    (hsp : rb.sp = spF) (hx19 : rb.x19 = recPtr) (hcs0 : CsP065 rb0 rb) :
    let prev1 := if 40 ≤ prev.length then prev.dropLast else prev
    ReachesAt onExit
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x048#64)
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x084#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
        RustVecVecU8Own m.Block recPtr .full prev ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = recPtr ∧
          rb1.x22 = rb.x22 ∧ rb1.x23 = BitVec.ofNat 64 prev1.length ∧
          rb1.x28 = rb.x28 ∧ CsP065 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF stRem ∗
        PoppedVecVecU8Own m.Block recPtr prev1 ∗ m.Heap pa sa) := by
  have hven := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x080
  unfold ReachesAt
  have hr : rb = { rb with sp := spF, x19 := recPtr } := by
    cases rb; dsimp only at hsp hx19 ⊢; rw [hsp, hx19]
  rw [hr]
  dsimp only [RustVecVecU8Own, PoppedVecVecU8Own]
  simp only [↓reduceIte]
  sym_open_inv as ⟨cap, bufPtr, hhdr24, hle, hc63, h24c, hne, hal, hbnd⟩
  sym_steps to 0x050
  sym_branch hls39
  · have hle39 : prev.length ≤ 39 := (ule_39_iff (by omega)).mp hls39
    have hprev1 : (if 40 ≤ prev.length then prev.dropLast else prev) = prev :=
      SessionClone0.ite_false_of (by omega)
    rw [hprev1]
    have hcs1 := csP065_upd hcs0
    sym_bind_regs rb1
    sym_pack_post [rb1, cap, bufPtr]
  · have hge40 : 40 ≤ prev.length := by
      by_contra h
      exact Bool.eq_false_iff.mp hls39 ((ule_39_iff (n := prev.length) (by omega)).mpr (by omega))
    have hprev1 : (if 40 ≤ prev.length then prev.dropLast else prev) = prev.dropLast :=
      SessionClone0.ite_true_of hge40
    rw [hprev1]
    have hdl_len : prev.dropLast.length = prev.length - 1 := List.length_dropLast
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]
    have hidx : prev.length - 1 < prev.length := by omega
    rw [rustVecU8SliceOwn_split_at m.Block .full prev hidx bufPtr (by omega),
      show prev.length - 1 + 1 = prev.length by omega, List.drop_length,
      show RustVecU8SliceOwn m.Block (bufPtr + BitVec.ofNat 64 (24 * prev.length)) .full [] = emp from rfl,
      sepConj_emp, ← List.dropLast_eq_take]
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * (prev.length - 1))
    sym_open_inv [RustVecU8Own]
    have heHdr24 : elemPtr.toNat + 24 ≤ 2 ^ 64 := ‹_›
    have heLe : prev[prev.length - 1].length ≤ cap_1 := ‹_›
    have he63 : cap_1 < 2 ^ 63 := ‹_›
    sym_steps to 0x064
    rw [ofNat64_sub_one (by omega) (by omega), mul24_madd_eq bufPtr (by omega)]
    sym_steps to 0x074
    sym_branch hbhi
    · have he0 : cap_1 = 0 := by
        by_cases hz : cap_1 = 0
        · exact hz
        · exfalso; rw [cmn3_hi_false (by omega) he63] at hbhi; cases hbhi
      subst he0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) elemPtr heHdr24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit elemPtr 24 (24 * (cap - prev.length)) (by omega)
        (by rw [show elemPtr + BitVec.ofNat 64 24 = bufPtr + BitVec.ofNat 64 (24 * prev.length) by
              dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega]
            sep_frame; exact Entails.rfl) ?_
      rw [show 24 + 24 * (cap - prev.length) = 24 * (cap - prev.dropLast.length) by omega,
        show elemPtr = bufPtr + BitVec.ofNat 64 (24 * prev.dropLast.length) by
          dsimp only [elemPtr]; rw [hdl_len]]
      sym_bind_regs rb1
      have hcs_rb1 : CsP065 rb0 rb1 := csP065_upd hcs0
      have hx23_rb1 : rb1.x23 = BitVec.ofNat 64 prev.dropLast.length := by
        dsimp only [rb1]; rw [hdl_len]
      have hlt_cap : prev.dropLast.length < cap ∨ cap ≤ 39 := Or.inl (by omega)
      sym_pack_post [rb1, cap, bufPtr]
      simp only [hc_ne0, ↓reduceIte]; refine Entails.trans ?_ (bupd_intro _); sep_frame
    · have he_pos : 1 ≤ cap_1 := by
        by_cases hz : cap_1 = 0
        · subst hz; exact absurd hbhi (by decide)
        · omega
      have he_ne : cap_1 ≠ 0 := by omega
      have he8 : elemPtr + 8#64 = bufPtr + BitVec.ofNat 64 (24 * (prev.length - 1) + 8) := by
        dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
      simp only [he_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr_1 cap_1 prev[prev.length - 1] heLe (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [he8]; sym_steps to 0x080
      sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr_1 cap_1 pa sa hpl hrt hm)
      have hcs1 := csP065_call hcs0 hcs0 ‹CalleeSavedPreserved _ rb_ret›
      rw [← he8]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) elemPtr heHdr24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit elemPtr 24 (24 * (cap - prev.length)) (by omega)
        (by rw [show elemPtr + BitVec.ofNat 64 24 = bufPtr + BitVec.ofNat 64 (24 * prev.length) by
              dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega]
            sep_frame; exact Entails.rfl) ?_
      rw [show 24 + 24 * (cap - prev.length) = 24 * (cap - prev.dropLast.length) by omega,
        show elemPtr = bufPtr + BitVec.ofNat 64 (24 * prev.dropLast.length) by
          dsimp only [elemPtr]; rw [hdl_len]]
      sym_bind_regs rb1
      have hcs_rb1 : CsP065 rb0 rb1 := csP065_merge hcs0 hcs1
      have hx23_rb1 : rb1.x23 = BitVec.ofNat 64 prev.dropLast.length := by
        dsimp only [rb1]; rw [hdl_len]
      have hlt_cap : prev.dropLast.length < cap ∨ cap ≤ 39 := Or.inl (by omega)
      sym_pack_post [rb1, cap, bufPtr]
      simp only [hc_ne0, ↓reduceIte]; refine Entails.trans ?_ (bupd_intro _); sep_frame

/-! ## 4. Stage 2 (`+0x084..+0x0c4`): Clear Unacknowledged PreKey & Kyber Fields -/

private theorem p065_clear_ppk_substep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF : BitVec 64) (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hst : m.freeStackNeed ≤ stRem)
    (hp48 : ((spF + 8#64) + 0xf8#64).toNat + 48 ≤ 2 ^ 64)
    (oldPpk : Option ProtoPendingPreKeyData)
    (hsp : rb.sp = spF) (hcs0 : CsP065 rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x084#64)
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x09c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
        OptPendingPreKeyOwn m.Block ((spF + 8#64) + 0xf8#64) .full oldPpk ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x22 = rb.x22 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ CsP065 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF stRem ∗
        ptsToUninit ((spF + 8#64) + 0xf8#64) 48 ∗ m.Heap pa sa) := by
  have hven := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x098
  unfold ReachesAt
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]
  have hp256 : (spF + 8#64) + 0xf8#64 = spF + 256#64 := by bv_omega
  have hp264 : (spF + 256#64) + 8#64 = spF + 264#64 := by bv_omega
  rw [hp256] at hp48 ⊢
  cases oldPpk with
  | none =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0x08c; sym_branch hlt
    refine reaches_forget_ptsTo (spF + 256#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((spF + 256#64) + 8#64) 40 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (spF + 256#64) 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    have hcs_rb1 : CsP065 rb0 rb1 := csP065_upd hcs0
    sym_pack_post [rb1]
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv [RustVecU8Own]
    have hp24 : (spF + 256#64).toNat + 24 ≤ 2 ^ 64 := by omega
    have hpt24 : ((spF + 256#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have htail_rel := reloc_ppk_tail .full ppk padEnd ‹padEnd.length = 4›
    sym_steps to 0x08c; sym_branch hlt
    · have hc0 : cap = 0 := (slt_one_eq_true_iff ‹cap < 2 ^ 63›).mp hlt
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (spF + 256#64) hp24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_reloc htail_rel ((spF + 256#64) + 24#64) hpt24
        (by cases ppk.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; (try exact Entails.rfl))) ?_
      refine reaches_merge_uninit (spF + 256#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      have hcs_rb1 : CsP065 rb0 rb1 := csP065_upd hcs0
      sym_pack_post [rb1]
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap ppk.baseKey ‹ppk.baseKey.length ≤ cap› (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [hp264]; sym_steps to 0x098
      sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm)
      have hcs1 := csP065_call hcs0 hcs0 ‹CalleeSavedPreserved _ rb_ret›
      rw [← hp264]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (spF + 256#64) hp24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_reloc htail_rel ((spF + 256#64) + 24#64) hpt24
        (by cases ppk.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; (try exact Entails.rfl))) ?_
      refine reaches_merge_uninit (spF + 256#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      have hcs_rb1 : CsP065 rb0 rb1 := csP065_merge hcs0 hcs1
      sym_pack_post [rb1]

theorem p065_clear_pending_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF : BitVec 64) (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hst : m.freeStackNeed ≤ stRem)
    (hsd344 : (spF + 8#64).toNat + 344 ≤ 2 ^ 64)
    (oldPpk : Option ProtoPendingPreKeyData) (oldPkp : Option ProtoPendingKyberData)
    (hsp : rb.sp = spF) (hcs0 : CsP065 rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x084#64)
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x0c4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
        OptPendingPreKeyOwn m.Block ((spF + 8#64) + 0xf8#64) .full oldPpk ∗
        OptPendingKyberOwn m.Block ((spF + 8#64) + 0x128#64) .full oldPkp ∗ m.Heap pa sa)
      (∃ₛ rb2 : MachineRegs,
        ⌜rb2.sp = spF ∧ rb2.x29 = rb.x29 ∧ rb2.x19 = rb.x19 ∧
          rb2.x22 = rb.x22 ∧ rb2.x23 = rb.x23 ∧ rb2.x28 = rb.x28 ∧
          rb2.x0 = spF + 8#64 ∧ CsP065 rb0 rb2⌝ ∗
        regsOwn rb2 ∗ StackBelow spF stRem ∗
        OptPendingPreKeyOwn m.Block ((spF + 8#64) + 0xf8#64) .full none ∗
        OptPendingKyberOwn m.Block ((spF + 8#64) + 0x128#64) .full none ∗ m.Heap pa sa) := by
  have hven := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x0b8
  have hp48 : ((spF + 8#64) + 0xf8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0xf8#64 : BitVec 64).toNat = 248 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hq32 : ((spF + 8#64) + 0x128#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x128#64 : BitVec 64).toNat = 296 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  unfold ReachesAt
  have hs1 := p065_clear_ppk_substep m pa sa stRem hpl hcode hrt hm spF rb0 rb hsp_al hst hp48 oldPpk hsp hcs0
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
  sym_open_inv as ⟨rb1, hsp1, hx29_1, hx19_1, hx22_1, hx23_1, hx28_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spF, x29 := rb.x29, x19 := rb.x19, x22 := rb.x22, x23 := rb.x23, x28 := rb.x28 } := by
    cases rb1; dsimp only at *; rw [hsp1, hx29_1, hx19_1, hx22_1, hx23_1, hx28_1]
  rw [hr1]
  have hp256 : (spF + 8#64) + 0xf8#64 = spF + 256#64 := by bv_omega
  have hp304 : (spF + 8#64) + 0x128#64 = spF + 304#64 := by bv_omega
  have hp312 : (spF + 304#64) + 8#64 = spF + 312#64 := by bv_omega
  rw [hp256] at hp48 ⊢; rw [hp304] at hq32 ⊢
  have hq24 : (spF + 304#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hfinish : ∀ (rb2 : MachineRegs),
      rb2.sp = spF → rb2.x29 = rb.x29 → rb2.x19 = rb.x19 →
      rb2.x22 = rb.x22 → rb2.x23 = rb.x23 → rb2.x28 = rb.x28 →
      rb2.x20 = vecNoneNicheWord → CsP065 rb0 rb2 →
      Reaches onExit (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x0bc#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow spF stRem ∗
          ptsTo (spF + 256#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsToUninit ((spF + 256#64) + 8#64) 40 ∗
          ptsToUninit (spF + 304#64) 32 ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pl.atomAddr archiveCurrentStateInnerAtom.id + 0x0c4#64⌝ ∗
          ∃ₛ rb3 : MachineRegs,
            ⌜rb3.sp = spF ∧ rb3.x29 = rb.x29 ∧ rb3.x19 = rb.x19 ∧
              rb3.x22 = rb.x22 ∧ rb3.x23 = rb.x23 ∧ rb3.x28 = rb.x28 ∧
              rb3.x0 = spF + 8#64 ∧ CsP065 rb0 rb3⌝ ∗
            regsOwn rb3 ∗ StackBelow spF stRem ∗
            OptPendingPreKeyOwn m.Block (spF + 256#64) .full none ∗
            OptPendingKyberOwn m.Block (spF + 304#64) .full none ∗ m.Heap pa sa) := by
    intro rb2 hs2 h29_2 h19_2 h22_2 h23_2 h28_2 h20_2 hcs2
    have hr2 : rb2 = { rb2 with sp := spF, x29 := rb.x29, x19 := rb.x19, x22 := rb.x22, x23 := rb.x23, x28 := rb.x28, x20 := vecNoneNicheWord } := by
      cases rb2; dsimp only at *; rw [hs2, h29_2, h19_2, h22_2, h23_2, h28_2, h20_2]
    rw [hr2]; sym_steps to 0x0c4
    refine reaches_mat_uninit ((spF + 256#64) + 8#64) 40 (by sep_frame; exact Entails.rfl) fun tail40 ht40 => ?_
    refine reaches_mat_uninit ((spF + 304#64) + 8#64) 24 (by sep_frame; exact Entails.rfl) fun tail24 ht24 => ?_
    sym_bind_regs rb3
    have hcs_rb3 : CsP065 rb0 rb3 := csP065_upd hcs2
    dsimp only [OptPendingPreKeyOwn, OptPendingKyberOwn]
    sym_pack_post [rb3, tail40, tail24]
  cases oldPkp with
  | none =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0x0ac; sym_branch hlt
    refine reaches_forget_ptsTo (spF + 304#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((spF + 304#64) + 8#64) 24 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (spF + 304#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb2
    exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
      (hfinish rb2 rfl rfl rfl rfl rfl rfl rfl (csP065_upd hcs1))
  | some pkp =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv [RustVecU8Own]
    sym_steps to 0x0ac; sym_branch hlt
    · have hc0 : cap = 0 := (slt_one_eq_true_iff ‹cap < 2 ^ 63›).mp hlt
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (spF + 304#64) hq24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((spF + 304#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((spF + 304#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      refine reaches_merge_uninit (spF + 304#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 304#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb2
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
        (hfinish rb2 rfl rfl rfl rfl rfl rfl rfl (csP065_upd hcs1))
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap pkp.ciphertext ‹pkp.ciphertext.length ≤ cap› (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [hp312]; sym_steps to 0x0b8
      sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm)
      have hcs2 := csP065_call hcs1 hcs1 ‹CalleeSavedPreserved _ rb_ret›
      rw [← hp312]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (spF + 304#64) hq24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((spF + 304#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((spF + 304#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      refine reaches_merge_uninit (spF + 304#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 304#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb2
      exact Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
        (hfinish rb2 rfl rfl rfl rfl rfl rfl rfl (csP065_merge hcs1 hcs2))

/-! ## 5. Stage 3 (`+0x0c4..+0x11c`): `encoded_len` + Allocate + `encode_raw` -/

@[expose] def EncVecPayload (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  if cap = 0 then emp
  else ptsTo bufPtr .full bs ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap

theorem pack_encVecPayload {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr) ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      EncVecPayload block cap bufPtr bs) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [EncVecPayload]; rw [← ptsToU64_pair_eq, sepConj_assoc]
  have hp : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        if cap = 0 then emp
        else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) =
      (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          if cap = 0 then emp
          else ptsTo bufPtr .full bs ∗
            if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp)) := by simp only [↓reduceIte]; sep_perm
  rw [hp]
  exact pure_sepConj_elim_left fun ⟨hle, hc63, hne, hbnd⟩ =>
    SessionClone0.pack_rustVecU8Src ⟨hhdr, hle, hc63, hne, hbnd⟩

private theorem ofNat64_bit63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false ∧
    (BitVec.ofNat 64 n >>> 63) &&& 1#64 = 0#64 := by
  refine ⟨by rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow h], ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, ofNat64_toNat (by omega),
    Nat.shiftRight_eq_div_pow, show n / 2 ^ 63 = 0 from Nat.div_eq_of_lt h]; rfl

theorem p065_encode_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF : BitVec 64) (rb0 rb : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hst : Nat.max 320 m.mallocStackNeed ≤ stRem)
    (hf400 : spF.toNat + 400 ≤ 2 ^ 64)
    (sd1 : ProtoSessionData) (hp_none : sd1.pendingPreKey = none)
    (hmax : sessionStructureEncodedLen sd1 ≤ MAX_MALLOC_REQ)
    (hpa : mallocPhysCost (Nat.max 1 (sessionStructureEncodedLen sd1)) ≤ pa)
    (hsa : mallocSlotsCost (Nat.max 1 (sessionStructureEncodedLen sd1)) ≤ sa)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 400#64) (hx0 : rb.x0 = spF + 8#64)
    (hcs0 : CsP065 rb0 rb) :
    let encLen := sessionStructureEncodedLen sd1
    ReachesAt onExit
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x0c4#64)
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x11c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
        SessionStructureOwn m.Block (spF + 8#64) .full sd1 ∗
        ptsToUninit (spF + 376#64) 24 ∗ m.Heap pa sa)
      (∃ₛ rb3 : MachineRegs, ∃ₛ encCap : Nat, ∃ₛ encBuf : BitVec 64, ∃ₛ pa1 sa1 : Nat,
        ⌜rb3.sp = spF ∧ rb3.x29 = spF + 400#64 ∧ rb3.x19 = rb.x19 ∧
          rb3.x21 = spF + 352#64 ∧ rb3.x22 = rb.x22 ∧ rb3.x23 = rb.x23 ∧
          rb3.x28 = rb.x28 ∧ CsP065 rb0 rb3 ∧
          pa - mallocPhysCost (Nat.max 1 encLen) ≤ pa1 ∧
          sa - mallocSlotsCost (Nat.max 1 encLen) ≤ sa1⌝ ∗
        regsOwn rb3 ∗ StackBelow spF stRem ∗
        SessionStructureOwn m.Block (spF + 8#64) .full sd1 ∗
        ptsTo (spF + 376#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
        ptsToU64 (spF + 392#64) .full (BitVec.ofNat 64 (encodeSessionStructure sd1).length) ∗
        EncVecPayload m.Block encCap encBuf (encodeSessionStructure sd1) ∗
        m.Heap pa1 sa1) := by
  have hven_len := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x0c4
  have hven_shim := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x0e4
  have hven_alloc := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x0f4
  have hven_enc := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x118
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm
  have hlt63 : sessionStructureEncodedLen sd1 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
  have hpNone : ∀ p, sd1.pendingPreKey = some p → p.preKeyId = none := fun p hp => by
    rw [hp_none] at hp; cases hp
  have ho_sub24 : (spF + 400#64) - 24#64 = spF + 376#64 := by bv_omega
  have ho_sub8 : (spF + 400#64) - 8#64 = spF + 392#64 := by bv_omega
  have ho_sub48 : (spF + 400#64) - 48#64 = spF + 352#64 := by bv_omega
  have ho_376_16 : (spF + 376#64) + 16#64 = spF + 392#64 := by bv_omega
  have h376_24 : (spF + 376#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (376#64 : BitVec 64).toNat = 376 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only; unfold ReachesAt
  have hr : rb = { rb with sp := spF, x29 := spF + 400#64, x0 := spF + 8#64 } := by
    cases rb; dsimp only at hsp hx29 hx0 ⊢; rw [hsp, hx29, hx0]
  rw [hr]
  have hpure_len : spF + 8#64 = spF + 8#64 ∧ sessionStructureEncodedLen sd1 < 2 ^ 64 := ⟨rfl, by omega⟩
  sym_call (session_structure_encoded_len_ctx_ok m.Block (spF + 8#64) .full sd1 hpl hsess)
  have hcs1 := csP065_call hcs0 hcs0 ‹CalleeSavedPreserved _ rb_ret›
  sym_open_inv as ⟨hx0_len⟩
  rw [hx0_len]
  obtain ⟨hb63_1, hb63_2⟩ := ofNat64_bit63_false hlt63
  sym_steps to 0x0cc; sym_branch htbz
  sym_branch hcbz
  · have hz0 : sessionStructureEncodedLen sd1 = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    have henc_nil : encodeSessionStructure sd1 = [] :=
      List.eq_nil_of_length_eq_zero (by rw [encodeSessionStructure_length]; exact hz0)
    rw [Carbon.ptsToUninit_add (addr := spF + 376#64) (m := 16) (n := 8) (by decide), ho_376_16]
    sym_steps to 0x118; rw [ho_sub48]
    sym_call (encode_raw_zero_atom_ok m.Block (spF + 8#64) (spF + 376#64) .full sd1 hsess)
    have hcs2 := csP065_call hcs0 hcs1 ‹CalleeSavedPreserved _ _›
    sym_bind_regs rb3
    have hcs_rb3 : CsP065 rb0 rb3 := csP065_merge hcs0 hcs2
    dsimp only [EncVecPayload]; rw [hz0, henc_nil, List.length_nil]
    have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have h1bnd : (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 := by decide
    sym_pack_post [rb3, (0 : Nat), 1#64, pa, sa]
    simp only [↓reduceIte]; refine Entails.trans ?_ (bupd_intro _); sep_frame
  · have hpos : 1 ≤ sessionStructureEncodedLen sd1 := by
      by_contra h0; exact Bool.eq_false_iff.mp hcbz ((ofNat64_eq_zero_iff (by omega)).mpr (by omega))
    have hmax1 : Nat.max 1 (sessionStructureEncodedLen sd1) = sessionStructureEncodedLen sd1 :=
      Nat.max_eq_right hpos
    rw [hmax1] at hpa hsa ⊢
    sym_call hshim
    have hcs2 := csP065_call hcs0 hcs1 ‹CalleeSavedPreserved _ _›
    sym_steps to 0x0f4
    have hpure_alloc := alloc_u8_pure hpos hmax hpa hsa
    sym_call halloc
    have hcs3 := csP065_call hcs0 hcs2 ‹CalleeSavedPreserved _ _›
    sym_branch hbr_oom
    · let newBuf := rb_ret.x0
      rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := newBuf) (n := sessionStructureEncodedLen sd1)
        (by sep_frame; exact Entails.rfl) fun hnewNe _ hnewBnd => ?_
      rw [Carbon.ptsToUninit_add (addr := spF + 376#64) (m := 16) (n := 8) (by decide), ho_376_16]
      sym_steps to 0x118; rw [ho_sub48]
      have hpack_cap :
          (ptsTo (spF + 376#64) .full (leBytes64 (BitVec.ofNat 64 (sessionStructureEncodedLen sd1)) ++ leBytes64 newBuf) ∗
            ptsTo (spF + 392#64) .full (leBytes64 0#64) ∗
            ptsToUninit newBuf (sessionStructureEncodedLen sd1)) ⊢
          VecU8CapOwn (spF + 376#64) newBuf (sessionStructureEncodedLen sd1) [] := by
        dsimp only [VecU8CapOwn, List.length_nil]
        rw [← ptsToU64_pair_eq, pure_eq_emp ⟨h376_24, Nat.zero_le _, hpos, hlt63, hnewNe, hnewBnd⟩,
          emp_sepConj, Carbon.ptsTo_nil, emp_sepConj, Nat.sub_zero, BitVec.add_zero, ho_376_16]
        sep_frame
      sep_rw [hpack_cap]
      have hpure_enc : spF + 8#64 = spF + 8#64 ∧ spF + 376#64 = spF + 376#64 ∧
          ([] : List (BitVec 8)).length + (encodeSessionStructure sd1).length ≤ sessionStructureEncodedLen sd1 ∧
          (∀ p, sd1.pendingPreKey = some p → p.preKeyId = none) :=
        ⟨rfl, rfl, by simp [encodeSessionStructure_length], hpNone⟩
      sym_call (codecs.encode_raw_ok (spF + 8#64) (spF + 376#64) newBuf .full (sessionStructureEncodedLen sd1) sd1 [])
      have hcs4 := csP065_call hcs0 hcs3 ‹CalleeSavedPreserved _ _›
      dsimp only [VecU8CapOwn, EncVecPayload]
      sym_open_inv as ⟨_, hle_enc, _, _, _, _⟩
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 376#64) (BitVec.ofNat 64 (sessionStructureEncodedLen sd1)) newBuf)]
      rw [ho_376_16]
      have henc_ne0 : sessionStructureEncodedLen sd1 ≠ 0 := by omega
      sym_bind_regs rb3
      have hcs_rb3 : CsP065 rb0 rb3 := csP065_merge hcs0 hcs4
      sym_pack_post [rb3, sessionStructureEncodedLen sd1, newBuf,
        pa - mallocPhysCost (sessionStructureEncodedLen sd1),
        sa - mallocSlotsCost (sessionStructureEncodedLen sd1)]
      simp only [henc_ne0, ↓reduceIte]; refine Entails.trans ?_ (bupd_intro _); sep_frame
    · have hzero : rb_ret.x0 = 0#64 := by simpa [bne_eq_false_iff_eq] using hbr_oom
      exact reaches_contradict_false (by rw [hzero]; simp only [ne_eq, not_true_eq_false, false_and]; sep_cancel)

end LibsignalBinary.Proofs.Protocol.SessionRecord2
