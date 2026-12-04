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
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4c
import LibsignalBinary.Proofs.Protocol.SessionMerge4f
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P029` (`SessionStructure::merge_field`) `PendingPreKey` Field & Key Dispatch (`SessionMerge4g`)

Proves `ppk_inner_field_at_820` (`tags = 1, 2, 3, 4, >= 5`) and `ppk_key_validate_at_804`
parameterized by `ProtoMergeEnv`, for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord
  ProtoPendingPreKeyData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP mergeInt32 mergeUint64
  skipUnknownAt decodeSubmessageLoop mergePendingPreKeyField varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (false_of_slt32_false
  false_of_beq32_true false_of_bne32_false reaches_err0_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (reaches_forget_cursor
  uninit160_16_8_136 uninit160_8_16_32_104 ptsTo_join_16_32)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea
  ss_uninit160_8_8_144 add_off_bound reaches_ss_err_from_heap)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (ubfm_self ubfm_self_and wt_trunc8 mov_w_wt_trunc8)
open LibsignalBinary.Proofs.Protocol.SessionMerge4f (SsWithoutPpkOwn unpack_session_ppk
  ssWithoutPpkOwn_upd OptPpkIdOwn unpack_opt_ppk_some pack_session_with_ppk d8_after_call
  ppk_err_from_at_72c ppk_err_push_u_at_738 ppk_err_word_u_at_728 ppk_err_field_push_u_at_a94
  split_le64_one ppk_tag1_merge_at_8b4)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubUint64MergeSpec_frameX16 uSubUint64MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)
open LibsignalBinary.Generated.Protocol (cst8_off100Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_99Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_100Atom)

attribute [local simp]
  ubfm_self ubfm_self_and wt_trunc8 mov_w_wt_trunc8 mov_w_trunc8 mov_w_trunc32
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubUint64MergeSpec_frameX16 uSubUint64MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30

attribute [local irreducible] SsWithoutPpkOwn

/-! ## 1. `PendingPreKey` Field Dispatch (`+0x820..+0x900`) -/

private theorem ppkField_unk_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {d : Nat} {ppk : ProtoPendingPreKeyData} {tag : Nat} {wt : WireType} {bs1 : List (BitVec 8)} (hge5 : 5 ≤ tag) :
    mergePendingPreKeyField d ppk tag wt bs1 = (skipUnknownAt d tag wt bs1).map (fun r => (ppk, r)) ∧
    E.ppkFieldP ppk tag wt bs1 = E.errP ∧ E.ppkFieldS ppk tag wt bs1 = E.errS := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 5 => exact ⟨rfl, rfl, rfl⟩

section PpkField
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev PpkFieldCont (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb r : MachineRegs) : Prop :=
  ∀ (rNext : MachineRegs) (ppk' : ProtoPendingPreKeyData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
    mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = some (ppk', bs2) →
    bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
    rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19 = selfPtr + 0xf8#64 →
    rNext.x20 = r.x20 → rNext.x21 = r.x21 → rNext.simd.v8.truncate 64 = 1#64 →
    paCur - E.ppkFieldP ppk tag wt bs1 ≤ paNext → saCur - E.ppkFieldS ppk tag wt bs1 ≤ saNext →
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x788#64)
      (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk' } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)

private abbrev PpkFieldGoal (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb r : MachineRegs) : Prop :=
  Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x820#64)
    (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
      SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk } ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
      ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
    (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)

set_option maxHeartbeats 400000 in
private theorem ppk_inner_field_12 {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (h12 : tag = 1 ∨ tag = 2)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.ppkFieldP ppk tag wt bs1 ≤ paCur) (hsa_f : E.ppkFieldS ppk tag wt bs1 ≤ saCur)
    (herr_none : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → res = none)
    (herr_pa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → physOut ≤ paCur - E.ppkFieldP ppk tag wt bs1)
    (herr_sa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → slotsOut ≤ saCur - E.ppkFieldS ppk tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx3 : r.x3 = bufPtrPtr) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hx19 : r.x19 = selfPtr + 0xf8#64) (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_ok : PpkFieldCont E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb r) :
    PpkFieldGoal E depth selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb r := by
  dsimp only [PpkFieldGoal]; dsimp only [PpkFieldCont] at hk_ok
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bytes := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.1
  have hv84c := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x84c
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag), x3 := bufPtrPtr,
      x8 := BitVec.ofNat 64 wt.toNat, x19 := selfPtr + 0xf8#64,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx3 hx8 hx19; subst hsp_r hx29_r hx0 hx1 hx3 hx8 hx19; rfl
  rw [hr_eq]
  have hunpack := unpack_session_ppk E.Block selfPtr { sd with pendingPreKey := some ppk }
  rw [ssWithoutPpkOwn_upd] at hunpack; sep_rw [hunpack]; sym_open_inv as ⟨h344⟩
  sep_rw [unpack_opt_ppk_some E.Block selfPtr ppk]; sym_open_inv as ⟨padEnd, _, hpadEnd⟩; dsimp only [SsSavedArea]
  rcases h12 with rfl | rfl
  · have _hopt8 := add_off_bound h344 (off := 0x110) (sz := 8) (by decide)
    dsimp only [OptPpkIdOwn]
    let htag1_go := fun (rMid : MachineRegs) (curId : BitVec 32) (hsM : SsSavedRegs rb rMid)
      (hx0M : rMid.x0 = selfPtr) (hx3M : rMid.x3 = bufPtrPtr) (hx8M : rMid.x8 = BitVec.ofNat 64 wt.toNat)
      (hx19M : rMid.x19 = selfPtr + 0xf8#64) (hx20M : rMid.x20 = r.x20) (hx21M : rMid.x21 = r.x21)
      (hd8M : rMid.simd.v8.truncate 64 = 1#64) =>
      ppk_tag1_merge_at_8b4 (r := rMid) E depth wt selfPtr bufPtrPtr slicePtr dataPtr curId
        dq sd ppk padEnd bs bs1 res paCur saCur physOut slotsOut rb hsp hsp512 hd2 h344 hpadEnd
        hbs_cap hbnd hbs1_le hbs1_drop (by simpa [ProtoMergeEnv.ppkFieldP] using hpa_f)
        (by simpa [ProtoMergeEnv.ppkFieldS] using hsa_f) herr_none
        (by simpa [ProtoMergeEnv.ppkFieldP] using herr_pa) (by simpa [ProtoMergeEnv.ppkFieldS] using herr_sa)
        hpl hcode hsM hx0M hx3M hx8M hd8M
        (fun rNext ppk' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN hx0N hx3N h19N h20N h21N hd8N hpaN hsaN =>
          hk_ok rNext ppk' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN hx0N hx3N (h19N.trans hx19M)
            (h20N.trans hx20M) (h21N.trans hx21M) hd8N hpaN hsaN)
    cases ppk.preKeyId with
    | none =>
      dsimp only; sym_open_inv as ⟨padId, hpadId⟩; sym_steps to 0x8b4; sym_bind_regs rMid
      have hwslice : Carbon.Pure.writeSlice (leBytes32 0#32) 0 (Carbon.Pure.readSlice (leBytes64 1#64) 0 4) ++
          Carbon.Pure.writeSlice padId 0 (Carbon.Pure.readSlice (leBytes64 1#64) 4 4) = leBytes64 1#64 := by
        have h1 : Carbon.Pure.writeSlice (leBytes32 0#32) 0 (Carbon.Pure.readSlice (leBytes64 1#64) 0 4) = leBytes32 1#32 := by decide
        have h2 : Carbon.Pure.writeSlice padId 0 (Carbon.Pure.readSlice (leBytes64 1#64) 4 4) = leBytes32 0#32 := by
          rw [show Carbon.Pure.readSlice (leBytes64 1#64) 4 4 = leBytes32 0#32 by decide]
          simp [Carbon.Pure.writeSlice, leBytes32, hpadId]
        rw [h1, h2]; decide
      rw [hd8, hwslice, split_le64_one (selfPtr + 0x110#64)]
      simp only [show (selfPtr + 0x110#64) + 4#64 = selfPtr + 0x114#64 by bv_omega]
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
        (htag1_go rMid 0#32 (ssSavedRegs_upd rMid hs) rfl rfl rfl rfl rfl rfl (by dsimp only [rMid]; exact hd8))
    | some oldId =>
      dsimp only; sym_steps to 0x8b4; sym_bind_regs rMid
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
        (htag1_go rMid oldId (ssSavedRegs_upd rMid hs) rfl rfl rfl rfl rfl rfl (by dsimp only [rMid]; exact hd8))
  · simp only [mergePendingPreKeyField, ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
    sym_steps
    sym_call (E.sub_bytes_merge_ok wt (selfPtr + 0xf8#64) bufPtrPtr slicePtr dataPtr dq ppk.baseKey bs bs1 paCur saCur)
    have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
    cases hres_m : mergeBytes wt bs1 with
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x788; sym_bind_regs rNext
      have hpack := pack_session_with_ppk E.Block selfPtr sd { ppk with baseKey := valBs } padEnd h344 hpadEnd
      dsimp only at hpack
      exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea]; sep_frame)
        (hk_ok rNext { ppk with baseKey := valBs } bs2 (paCur - E.bytesP wt bs1) (saCur - E.bytesS wt bs1)
          (by rw [hres_m]; rfl) hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs)
          rfl rfl rfl rfl rfl (d8_after_call rNext hd8 hcall_cs) (Nat.le_refl _) (Nat.le_refl _))
    | none =>
      dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
      have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbz
      · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
      · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0xa94; sym_bind_regs rErr
        have hpack := pack_session_with_ppk E.Block selfPtr sd ppk padEnd h344 hpadEnd
        exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea, ptsToU64]; sep_frame)
          (ppk_err_field_push_u_at_a94 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
            (pl.atomAddr cst8_off100Atom.id) 8#64 dq { sd with pendingPreKey := some ppk } bs res
            ((paCur - E.bytesP wt bs1) + E.errPushP) ((saCur - E.bytesS wt bs1) + E.errPushS)
            physOut slotsOut rb hsp hsp512 hd2 hres_n (by omega) (by omega) hpl hcode
            (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

set_option maxHeartbeats 400000 in
private theorem ppk_inner_field_34 {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (h34 : tag = 3 ∨ tag = 4)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.ppkFieldP ppk tag wt bs1 ≤ paCur) (hsa_f : E.ppkFieldS ppk tag wt bs1 ≤ saCur)
    (herr_none : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → res = none)
    (herr_pa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → physOut ≤ paCur - E.ppkFieldP ppk tag wt bs1)
    (herr_sa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → slotsOut ≤ saCur - E.ppkFieldS ppk tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx3 : r.x3 = bufPtrPtr) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hx19 : r.x19 = selfPtr + 0xf8#64) (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_ok : PpkFieldCont E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb r) :
    PpkFieldGoal E depth selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb r := by
  dsimp only [PpkFieldGoal]; dsimp only [PpkFieldCont] at hk_ok
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_int := (E.ssSubStack_bounds depth hd2).2.2.2.2.1
  have hv87c := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x87c
  have hv8e8 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x8e8
  have hsum := E.err_sum_eq; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag), x3 := bufPtrPtr,
      x8 := BitVec.ofNat 64 wt.toNat, x19 := selfPtr + 0xf8#64,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx3 hx8 hx19; subst hsp_r hx29_r hx0 hx1 hx3 hx8 hx19; rfl
  rw [hr_eq]
  have hunpack := unpack_session_ppk E.Block selfPtr { sd with pendingPreKey := some ppk }
  rw [ssWithoutPpkOwn_upd] at hunpack; sep_rw [hunpack]; sym_open_inv as ⟨h344⟩
  sep_rw [unpack_opt_ppk_some E.Block selfPtr ppk]; sym_open_inv as ⟨padEnd, _, hpadEnd⟩
  have hu160_s := ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd; dsimp only [SsSavedArea]
  rcases h34 with rfl | rfl
  · simp only [mergePendingPreKeyField, ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
    sym_steps; have hval4 := add_off_bound h344 (off := 0x120) (sz := 4) (by decide)
    sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x120#64) bufPtrPtr slicePtr dataPtr dq ppk.signedPreKeyId bs bs1 paCur saCur)
    have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
    cases hres_m : mergeInt32 wt bs1 with
    | some p =>
      rcases p with ⟨val, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x788; sym_bind_regs rNext
      have hpack := pack_session_with_ppk E.Block selfPtr sd { ppk with signedPreKeyId := val } padEnd h344 hpadEnd
      dsimp only at hpack
      exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea]; sep_frame)
        (hk_ok rNext { ppk with signedPreKeyId := val } bs2 paCur saCur (by rw [hres_m]; rfl)
          hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs) rfl rfl rfl rfl rfl
          (d8_after_call rNext hd8 hcall_cs) (Nat.sub_le _ _) (Nat.sub_le _ _))
    | none =>
      dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
      have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [hu160_s]; sym_steps to 0xa94; sym_bind_regs rErr
        have hpack := pack_session_with_ppk E.Block selfPtr sd ppk padEnd h344 hpadEnd
        exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea, ptsToU64]; sep_frame)
          (ppk_err_field_push_u_at_a94 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_99Atom.id) 17#64 dq { sd with pendingPreKey := some ppk } bs res
            (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 hres_n (by omega) (by omega)
            hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)
      · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz
  · simp only [mergePendingPreKeyField, ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
    sym_steps; have hval8 := add_off_bound h344 (off := 0x118) (sz := 8) (by decide)
    sym_call (E.sub_uint64_merge_ok wt (selfPtr + 0x118#64) bufPtrPtr slicePtr dataPtr dq ppk.timestamp bs bs1 paCur saCur)
    have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
    cases hres_m : mergeUint64 wt bs1 with
    | some p =>
      rcases p with ⟨val, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x788; sym_bind_regs rNext
      have hpack := pack_session_with_ppk E.Block selfPtr sd { ppk with timestamp := val } padEnd h344 hpadEnd
      dsimp only at hpack
      exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea]; sep_frame)
        (hk_ok rNext { ppk with timestamp := val } bs2 paCur saCur (by rw [hres_m]; rfl)
          hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs) rfl rfl rfl rfl rfl
          (d8_after_call rNext hd8 hcall_cs) (Nat.sub_le _ _) (Nat.sub_le _ _))
    | none =>
      dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
      have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbz
      · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
      · rw [hu160_s]; sym_steps to 0xa94; sym_bind_regs rErr
        have hpack := pack_session_with_ppk E.Block selfPtr sd ppk padEnd h344 hpadEnd
        exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea, ptsToU64]; sep_frame)
          (ppk_err_field_push_u_at_a94 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_100Atom.id) 9#64 dq { sd with pendingPreKey := some ppk } bs res
            (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 hres_n (by omega) (by omega)
            hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

private theorem ppk_inner_field_ge5 {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hge5 : 5 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.ppkFieldP ppk tag wt bs1 ≤ paCur) (hsa_f : E.ppkFieldS ppk tag wt bs1 ≤ saCur)
    (herr_none : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → res = none)
    (herr_pa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → physOut ≤ paCur - E.ppkFieldP ppk tag wt bs1)
    (herr_sa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → slotsOut ≤ saCur - E.ppkFieldS ppk tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx3 : r.x3 = bufPtrPtr) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hx19 : r.x19 = selfPtr + 0xf8#64) (hx20 : r.x20.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_ok : PpkFieldCont E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb r) :
    PpkFieldGoal E depth selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb r := by
  dsimp only [PpkFieldGoal]; dsimp only [PpkFieldCont] at hk_ok
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have _hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_skip := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.2.1
  have hv89c := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x89c
  have hsum := E.err_sum_eq; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag), x3 := bufPtrPtr,
      x8 := BitVec.ofNat 64 wt.toNat, x19 := selfPtr + 0xf8#64,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx3 hx8 hx19; subst hsp_r hx29_r hx0 hx1 hx3 hx8 hx19; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]
  obtain ⟨hunk_m, hunk_p, hunk_s⟩ := ppkField_unk_eq E (d := depth - 1) (ppk := ppk) (tag := tag) (wt := wt) (bs1 := bs1) hge5
  rw [hunk_p] at hpa_f herr_pa hk_ok; rw [hunk_s] at hsa_f herr_sa hk_ok
  sym_steps; sym_branch hsgt2
  · sym_steps; sym_branch heq3
    · exact False.elim (false_of_beq32_true (show tag ≠ 3 by omega) htag29 (by decide) heq3)
    · sym_steps; sym_branch hne4
      · sym_steps; have hw3 : r.x20.truncate 32 = BitVec.ofNat 32 (depth - 1) := hx20
        have hd_lt : depth - 1 < 2 ^ 32 := by omega
        sym_call (E.sub_skip_field_ok wt tag (depth - 1) bufPtrPtr slicePtr dataPtr dq bs bs1 paCur saCur)
        have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
        cases hres_m : skipUnknownAt (depth - 1) tag wt bs1 with
        | some bs2 =>
          dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
          rw [hx0_0]; sym_steps to 0x788; sym_bind_regs rNext
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
            (hk_ok rNext ppk bs2 paCur saCur (by rw [hunk_m, hres_m]; rfl) hbs2_le hbs2_drop
              (ssSavedRegs_post_call rNext hs hcall_cs) rfl rfl rfl rfl rfl (d8_after_call rNext hd8 hcall_cs)
              (Nat.sub_le _ _) (Nat.sub_le _ _))
        | none =>
          dsimp only; have hres_n := herr_none (by rw [hunk_m, hres_m]; rfl)
          have hpa_o := herr_pa (by rw [hunk_m, hres_m]; rfl); have hsa_o := herr_sa (by rw [hunk_m, hres_m]; rfl)
          refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
          sym_steps; sym_branch hcbz
          · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
          · sym_steps to 0x738; sym_bind_regs rErr
            exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
              (ppk_err_push_u_at_738 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
                dq { sd with pendingPreKey := some ppk } bs res (paCur - E.err72P) (saCur - E.err72S)
                physOut slotsOut rb hsp hsp512 hd2 hres_n (by omega) (by omega)
                hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl)
      · exact False.elim (false_of_bne32_false (show tag ≠ 4 by omega) htag29 (by decide) hne4)
  · exact False.elim (false_of_slt32_false (k := 2) (by omega) htag29 (by decide) (by simpa using hsgt2))

end PpkField

theorem ppk_inner_field_at_820 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32) (htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.ppkFieldP ppk tag wt bs1 ≤ paCur) (hsa_f : E.ppkFieldS ppk tag wt bs1 ≤ saCur)
    (herr_none : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → res = none)
    (herr_pa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → physOut ≤ paCur - E.ppkFieldP ppk tag wt bs1)
    (herr_sa : mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = none → slotsOut ≤ saCur - E.ppkFieldS ppk tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx3 : r.x3 = bufPtrPtr) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hx19 : r.x19 = selfPtr + 0xf8#64) (hx20 : r.x20.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_ok : ∀ (rNext : MachineRegs) (ppk' : ProtoPendingPreKeyData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = some (ppk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19 = selfPtr + 0xf8#64 →
      rNext.x20 = r.x20 → rNext.x21 = r.x21 → rNext.simd.v8.truncate 64 = 1#64 →
      paCur - E.ppkFieldP ppk tag wt bs1 ≤ paNext → saCur - E.ppkFieldS ppk tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x788#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x820#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  by_cases h12 : tag = 1 ∨ tag = 2
  · exact ppk_inner_field_12 E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res
      paCur saCur physOut slotsOut rb h12 hsp hsp512 hd2 hbs_cap hbnd hbs1_le hbs1_drop
      hpa_f hsa_f herr_none herr_pa herr_sa hpl hcode hs hx0 hx1 hx3 hx8 hx19 hd8 hk_ok
  · by_cases h34 : tag = 3 ∨ tag = 4
    · exact ppk_inner_field_34 E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res
        paCur saCur physOut slotsOut rb h34 hsp hsp512 hd2 hbs_cap hbnd hbs1_le hbs1_drop
        hpa_f hsa_f herr_none herr_pa herr_sa hpl hcode hs hx0 hx1 hx3 hx8 hx19 hd8 hk_ok
    · exact ppk_inner_field_ge5 E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res
        paCur saCur physOut slotsOut rb (by omega) htag29 hsp hsp512 hd2 hd32 hbs_cap hbnd
        hbs1_le hbs1_drop hpa_f hsa_f herr_none herr_pa herr_sa hpl hcode hs
        hx0 hx1 hx3 hx8 hx19 hx20 hd8 hk_ok

/-! ## 2. `PendingPreKey` Key Validation (`+0x804`) -/

set_option maxHeartbeats 400000 in
theorem ppk_key_validate_at_804 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth targetRem fuel : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr key : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (bs cur bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hgt_rem : targetRem < cur.length) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk cur ≤ paCur)
    (hsa_in : genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem (fuel + 1) ppk cur = none → res = none)
    (herr_pa : decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem (fuel + 1) ppk cur = none →
      physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldP E.errP targetRem (fuel + 1) ppk cur)
    (herr_sa : decodeSubmessageLoop (mergePendingPreKeyField (depth - 1)) targetRem (fuel + 1) ppk cur = none →
      slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (depth - 1)) E.ppkFieldS E.errS targetRem (fuel + 1) ppk cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx3 : r.x3 = bufPtrPtr) (hx9 : r.x9 = key) (hx19 : r.x19 = selfPtr + 0xf8#64)
    (hx20 : r.x20.truncate 32 = BitVec.ofNat 32 (depth - 1)) (hx21 : r.x21 = BitVec.ofNat 64 targetRem)
    (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_step : ∀ (rNext : MachineRegs) (ppk' : ProtoPendingPreKeyData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) → mergePendingPreKeyField (depth - 1) ppk tag wt bs1 = some (ppk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19 = selfPtr + 0xf8#64 →
      rNext.x20.truncate 32 = BitVec.ofNat 32 (depth - 1) → rNext.x21 = BitVec.ofNat 64 targetRem →
      rNext.simd.v8.truncate 64 = 1#64 →
      paCur - E.ppkFieldP ppk tag wt bs1 ≤ paNext → saCur - E.ppkFieldS ppk tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x788#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x804#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x3 := bufPtrPtr, x9 := key, x19 := selfPtr + 0xf8#64,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx3 hx9 hx19; subst hsp_r hx29_r hx0 hx3 hx9 hx19; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    have hu160 := uninit160_16_8_136 (rb.sp - 240#64) (by omega)
    rw [hu160]; sym_steps to 0x728; sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (rb.sp - 240#64 + 16#64) (leBytes64 key) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [hu160]; sep_frame)
      (ppk_err_word_u_at_728 (r := rErr) E depth 4 selfPtr bufPtrPtr slicePtr dataPtr
        (speTagBaseWord + BitVec.ofNat 64 4) dq { sd with pendingPreKey := some ppk } bs res
        paCur saCur physOut slotsOut rb hsp hsp512 hd2 herr_none (by decide) rfl
        (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs) rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      rw [uninit160_8_16_32_104 (rb.sp - 240#64) (by omega)]; sym_steps to 0x72c; sym_bind_regs rErr
      refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_materialize_any (rb.sp - 240#64 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 htail32 => ?_
      let kw := 0x8000000000000003#64; let tail40 := leBytes64 (key &&& 0x7#64) ++ tail32
      have hcomb := ptsTo_join_16_32 (rb.sp - 240#64 + 8#64) kw (key &&& 0x7#64) tail32 htail32
      rw [show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega] at hcomb
      refine reaches_ss_err_from_heap E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
        paCur saCur physOut slotsOut rb herr_none (by omega) (by omega) (by sep_frame; exact Entails.rfl)
        fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
      refine Reaches.mono_pre ?_
        (ppk_err_from_at_72c (r := rErr) mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq
          (leBytes64 kw ++ tail40) { sd with pendingPreKey := some ppk } bs res
          paE saE paFloorE saFloorE rb hsp (by rw [hCh]; exact hsp512) hd2 herr_none
          (prostKindNonOwning_of_word tail40 (by simp [tail40, leBytes64, htail32]) (k := 3) (by decide) rfl)
          (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
          (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
          hpl hcode hext (ssSavedRegs_upd rErr hs))
      dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_rw [Entails.of_eq hcomb]; sep_frame
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x728; sym_bind_regs rErr
        refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (ppk_err_word_u_at_728 (r := rErr) E depth 5 selfPtr bufPtrPtr slicePtr dataPtr
            (speTagBaseWord + BitVec.ofNat 64 5) dq { sd with pendingPreKey := some ppk } bs res
            paCur saCur physOut slotsOut rb hsp hsp512 hd2 herr_none (by decide) rfl
            (by omega) (by omega) hpl hcode (ssSavedRegs_upd rErr hs) rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_s] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_bind_regs rFld
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
          (ppk_inner_field_at_820 (r := rFld) E depth (key.toNat / 8) wt
            selfPtr bufPtrPtr slicePtr dataPtr dq sd ppk bs bs1 res paCur saCur physOut slotsOut rb
            hsp hsp512 hd2 hd32 htag1 htag29 hbs_cap hbnd hbs1_le hbs1_drop (by omega) (by omega)
            (fun hm_n => herr_none (by rw [hm_n]))
            (fun hm_n => by have hp := herr_pa (by rw [hm_n]); rw [hm_n] at hp; dsimp at hp; omega)
            (fun hm_n => by have hs0 := herr_sa (by rw [hm_n]); rw [hm_n] at hs0; dsimp at hs0; omega)
            hpl hcode (ssSavedRegs_upd rFld hs) rfl
            (by dsimp only [rFld]; clear *- htag_eq; simp [← htag_eq]; bv_omega)
            rfl hwt_eq rfl hx20 (by dsimp only [rFld]; exact hd8)
            (fun rNext ppk' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN hx0N hx3N h19N h20N h21N hd8N hpaN hsaN =>
              hk_step rNext ppk' bs2 (key.toNat / 8) wt paN saN hdk_s hm_ok hbs2_le hbs2_drop hsN
                hx0N hx3N h19N (by rw [h20N]; exact hx20) (h21N.trans hx21) hd8N hpaN hsaN))

end LibsignalBinary.Proofs.Protocol.SessionMerge4g
