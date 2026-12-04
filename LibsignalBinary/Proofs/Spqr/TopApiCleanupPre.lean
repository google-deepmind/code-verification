/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiCleanupBase

/-!
# SPQR v1.6.0 `spqr::recv` `pre` Drop Sequence Proofs (`TopApiCleanupPre`)

Machine-code proofs of `forget_optVnWord_no_alloc` and the `pre` drop join-point contracts
(`RecvAt9f4`, `RecvAt3c0`, `RecvAt3b0`, `RecvAt3a8`) for **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiCleanupPre

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs Reaches regsOwn
  ptsTo ptsToU32 ptsToU64 ptsToUninit emp
  Entails sepConj_assoc emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainEpochPB ChainPB VersionNegotiationPB PqRatchetState
  recv spqrDeps spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord OptChainParamsPBOwn ChainPBOwn OptChainPBOwn SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok regs_with_sp regs_with_sp_x20
  reaches_merge_uninit lsl7_sub_lsl4 ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  uninit_of_vecHdr24
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (
  dropSliceEpochPbSpec_frameX16 dropSliceEpochPbSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SimdD8To15Eq sp_off_props ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv OptVnWordOwn reaches_with_pers
  PreInnerSomeOwn RecvAt9f4 RecvAt3c0 RecvAt3b0 RecvAt3a8
)
open LibsignalBinary.Proofs.Spqr.TopApiCleanupBase (
  reaches_drop_1st reaches_bupd_in reaches_bupd_after2 reaches_merge_after2
  slt_one_of_pos deallocSN_le_frame dropSliceSN_le_frame
  spF_align16 simd_of_steps simd_of_sym_call
  uninit_of_u64_tail uninit_of_vn_shell
  recv_at_40c recv_at_404 recv_at_3f0
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropSliceEpochPbSpec_frameX16 dropSliceEpochPbSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

attribute [local irreducible] recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv

/-! ## 1. `OptVnWordOwn` Helpers & `RecvAt9f4` (`+0x9f4..+0xa0c -> +0x40c`) -/

private theorem reaches_optVn_slt_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ptr w : BitVec 64} {vn : VersionNegotiationPB}
    {A B C R : SepProp} {post : BitVec 64 → SepProp}
    (hw_nz : w ≠ 0#64)
    (hk : BitVec.slt w 1#64 = false →
      Reaches onExit pc (A ∗ B ∗ C ∗ OptVnWordOwn block ptr w (some vn) ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ OptVnWordOwn block ptr w (some vn) ∗ R) post := by
  have hpure : OptVnWordOwn block ptr w (some vn) ⊢
      ⌜BitVec.slt w 1#64 = false⌝ ∗ OptVnWordOwn block ptr w (some vn) := by
    dsimp only [OptVnWordOwn]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun hp => ?_
    have ⟨_, _, hw, _, hcap63, _, _⟩ := hp
    have hcap0 : cap ≠ 0 := by rintro rfl; exact hw_nz hw
    refine pure_sepConj_intro_left (by rw [hw]; exact slt_one_of_pos (by omega) hcap63) ?_
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left hp Entails.rfl
  refine Reaches.mono_pre
    (Entails.trans
      (Carbon.sepConj_mono_right A (Carbon.sepConj_mono_right B
        (Carbon.sepConj_mono_right C (Carbon.sepConj_mono_left R hpure))))
      (by sep_perm :
        (A ∗ B ∗ C ∗ (⌜BitVec.slt w 1#64 = false⌝ ∗ OptVnWordOwn block ptr w (some vn)) ∗ R) ⊢
        (⌜BitVec.slt w 1#64 = false⌝ ∗ (A ∗ B ∗ C ∗ OptVnWordOwn block ptr w (some vn) ∗ R)))) ?_
  exact Reaches.pure_left hk

theorem forget_optVnWord_no_alloc_pre (block : BitVec 64 → Nat → SepProp)
    (ptr w : BitVec 64) (preVn : Option VersionNegotiationPB)
    (h : preVn = none ∨ w = 0#64) :
    OptVnWordOwn block ptr w preVn ⊢ |==> ptsToUninit ptr 0x30 := by
  cases preVn with
  | none =>
    dsimp only [OptVnWordOwn]
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htail, _⟩ => ?_
    exact uninit_of_u64_tail ptr vecNoneNicheWord 0x30 (by omega)
  | some vn =>
    have hw : w = 0#64 := h.resolve_left (by simp)
    dsimp only [OptVnWordOwn]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun ⟨_, hpad, hw_eq, _, hcap63, _, _⟩ => ?_
    have hcap0 : cap = 0 := by
      apply (ofNat64_eq_zero_iff (n := cap) (by omega)).mp
      rw [← hw_eq, hw]; rfl
    subst hcap0
    simp only [↓reduceIte, emp_sepConj]
    exact uninit_of_vn_shell ptr (BitVec.ofNat 64 0) bufPtr
      (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad

theorem recv_at_9f4_pre {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) :
    RecvAt9f4 e cur preVn preInner pa sa := by
  unfold RecvAt9f4
  intro hsp hsimd hpa hsa
  cases preInner with
  | none =>
    dsimp only [PreInnerSomeOwn]
    exact Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel)
      (Reaches.pure_left False.elim)
  | some inn =>
    cases inn with
    | v1 pb =>
      dsimp only [PreInnerSomeOwn]
      cases preVn with
      | none =>
        dsimp only [OptVnWordOwn]
        sym_open_inv as ⟨tail, _, htail, hx20⟩
        refine reaches_with_pers e.hcode ?_
        conv in regsOwn _ => rw [regs_with_sp_x20 hsp hx20]
        sym_steps to 0x40c
        refine reaches_drop_1st ?_
        sym_bind_regs rbCur
        refine reaches_bupd_in
          (A := ptsToU64 e.spF .full vecNoneNicheWord ∗ ptsTo (e.spF + 8#64) .full tail)
          (by sep_frame; exact Entails.rfl)
          (uninit_of_u64_tail e.spF vecNoneNicheWord 0x30 (by omega)) ?_
        refine reaches_merge_uninit e.spF 0x30 0x50 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_pre ?_
          (recv_at_40c e rbCur pb pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
        sep_perm
      | some vn =>
        dsimp only [OptVnWordOwn]
        sym_open_inv as ⟨cap, bufPtr, pad, _, hpad, hx20, hlen, hcap63, hbuf_nz, hbuf_bnd⟩
        by_cases hcap0 : cap = 0
        · subst hcap0
          simp only [↓reduceIte, emp_sepConj]
          refine reaches_with_pers e.hcode ?_
          conv in regsOwn _ => rw [regs_with_sp_x20 hsp hx20]
          sym_steps to 0x40c
          refine reaches_drop_1st ?_
          sym_bind_regs rbCur
          refine reaches_bupd_in
            (A := ptsToU64 e.spF .full (BitVec.ofNat 64 0) ∗
              ptsToU64 (e.spF + 8#64) .full bufPtr ∗
              ptsToU64 (e.spF + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
              OptChainParamsPBOwn (e.spF + 24#64) .full vn.chainParams ∗
              ptsToU32 (e.spF + 36#64) .full vn.direction ∗
              ptsToU32 (e.spF + 40#64) .full vn.minVersion ∗
              ptsTo (e.spF + 44#64) .full pad)
            (by sep_frame; exact Entails.rfl)
            (uninit_of_vn_shell e.spF (BitVec.ofNat 64 0) bufPtr
              (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
          refine reaches_merge_uninit e.spF 0x30 0x50 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          refine Reaches.mono_pre ?_
            (recv_at_40c e rbCur pb pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
          sep_perm
        · simp only [hcap0, ↓reduceIte]
          have hslt : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false :=
            slt_one_of_pos (by omega) hcap63
          obtain ⟨_, hsp8_al, hsp8_bnd⟩ :=
            sp_off_props e.rb.sp 0x1380 0x08 8 e.hsp e.hsp_bound (by decide) (by decide)
              (by decide) (by decide) (by decide)
          have hsp_al := spF_align16 e
          have hsn := deallocSN_le_frame d
          have hven := e.hpl.ven_0xa08
          refine reaches_with_pers e.hcode ?_
          conv in regsOwn _ => rw [regs_with_sp_x20 hsp hx20]
          dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
          simp only [sepConj_assoc]
          sym_steps
          refine reaches_bupd_after2 (A := ptsTo bufPtr .full vn.authKey)
            (by sep_frame; exact Entails.rfl)
            (ptsTo_uninit_of_full bufPtr vn.authKey) ?_
          refine reaches_merge_after2 bufPtr vn.authKey.length (cap - vn.authKey.length) (by omega)
            (by sep_frame; exact Entails.rfl) ?_
          rw [show vn.authKey.length + (cap - vn.authKey.length) = cap from by omega]
          have hdealloc := dealloc_no_refund_ok m bufPtr cap pa sa d.deallocSN d.dealloc_ok
          sym_call hdealloc
          sym_steps to 0x40c
          refine reaches_drop_1st ?_
          sym_bind_regs rbCur
          refine reaches_bupd_in
            (A := ptsToU64 (e.rb.sp - 0x1380#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 ((e.rb.sp - 0x1380#64) + 8#64) .full bufPtr ∗
              ptsToU64 ((e.rb.sp - 0x1380#64) + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
              OptChainParamsPBOwn ((e.rb.sp - 0x1380#64) + 24#64) .full vn.chainParams ∗
              ptsToU32 ((e.rb.sp - 0x1380#64) + 36#64) .full vn.direction ∗
              ptsToU32 ((e.rb.sp - 0x1380#64) + 40#64) .full vn.minVersion ∗
              ptsTo ((e.rb.sp - 0x1380#64) + 44#64) .full pad)
            (by sep_frame; exact Entails.rfl)
            (uninit_of_vn_shell (e.rb.sp - 0x1380#64) (BitVec.ofNat 64 cap) bufPtr
              (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
          refine reaches_merge_uninit (e.rb.sp - 0x1380#64) 0x30 0x50 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
          refine Reaches.mono_pre ?_
            (recv_at_40c e rbCur pb pa sa rfl hsimdCur hpa hsa)
          dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
          sep_perm

/-! ## 2. Full `pre` Drop Sequence (`+0x3c0`, `+0x3b0`, `+0x3a8`) -/

theorem recv_at_3c0_pre {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preChain : Option ChainPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) :
    RecvAt3c0 e cur preChain preInner pa sa := by
  unfold RecvAt3c0
  intro hsp hsimd hx26 hpa hsa
  have hsp_al := spF_align16 e
  obtain ⟨_, h30_al, h30_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x30 8 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨_, h38_al, h38_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x38 16 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  cases preChain with
  | none =>
    dsimp only [OptChainPBOwn]
    sym_open_inv as ⟨tail, _, htail⟩
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp hsp]
    dsimp only [RecvEnv.spF] at *
    sym_steps to 0x404
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_bupd_in
      (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x30#64) .full vecNoneNicheWord ∗
        ptsTo (((e.rb.sp - 0x1380#64) + 0x30#64) + 8#64) .full tail)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_u64_tail ((e.rb.sp - 0x1380#64) + 0x30#64) vecNoneNicheWord 0x50 (by omega)) ?_
    refine reaches_merge_uninit (e.rb.sp - 0x1380#64) 0x30 0x50 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_404 e rbCur preInner pa sa rfl (simd_of_steps rbCur hsimd) hx26 hpa hsa)
    dsimp only [RecvEnv.spF]
    sep_perm
  | some pb =>
    dsimp only [OptChainPBOwn, ChainPBOwn]
    sym_open_inv as ⟨cap, bufPtr, _, hlen_le, hcap112, hbuf_nz, hbuf_al, hbuf_bnd⟩
    have ha38 : (e.spF + 0x30#64) + 8#64 = e.spF + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have ha40 : (e.spF + 0x30#64) + 0x10#64 = (e.spF + 0x38#64) + 8#64 := by
      simp only [BitVec.add_assoc]; rfl
    have hpair :
        (ptsToU64 ((e.spF + 0x30#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((e.spF + 0x30#64) + 0x10#64) .full (BitVec.ofNat 64 pb.links.length)) =
        ptsTo (e.spF + 0x38#64) .full
          (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 pb.links.length)) := by
      rw [ha38, ha40]
      exact ptsToU64_pair_eq (e.spF + 0x38#64) bufPtr (BitVec.ofNat 64 pb.links.length)
    have hne_neg1 : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
      ofNat64_add_one_ne_zero (n := cap) (by omega)
    have hsn_sl := dropSliceSN_le_frame d
    have hven_sl := e.hpl.ven_0x3d4
    by_cases hcap0 : cap = 0
    · have hnil : pb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hcap0
      simp only [↓reduceIte]
      rw [show (emp : SepProp) = Defs.ChainEpochPBSliceOwn m.Block bufPtr .full [] from rfl]
      rw [hnil] at hpair ⊢
      have hcall_sl := d.drop_slice_epoch_pb_ok bufPtr [] pa sa
      have hnil_bnd : bufPtr.toNat + ([] : List ChainEpochPB).length * 112 ≤ 2 ^ 64 := by
        simpa using hbuf_bnd
      have hnil_lt : ([] : List ChainEpochPB).length < 2 ^ 63 := by decide
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp hsp]
      sep_rw [Entails.of_eq hpair]
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at *
      simp only [sepConj_assoc]
      sym_steps
      sym_call hcall_sl
      sym_steps to 0x3f0
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      sep_rw [Entails.of_eq hpair.symm]
      refine reaches_bupd_in
        (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x30#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 8#64) .full bufPtr ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x10#64) .full
            (BitVec.ofNat 64 ([] : List ChainEpochPB).length))
        (by sep_frame; exact Entails.rfl)
        (uninit_of_vecHdr24 ((e.rb.sp - 0x1380#64) + 0x30#64) (BitVec.ofNat 64 0) bufPtr
          (BitVec.ofNat 64 ([] : List ChainEpochPB).length)) ?_
      have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
      refine Reaches.mono_pre ?_
        (recv_at_3f0 e rbCur pb preInner pa sa rfl hsimdCur hx26 hpa hsa)
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
      sep_cancel
    · simp only [hcap0, ↓reduceIte]
      have hlinks_lt : pb.links.length < 2 ^ 63 := by omega
      have hlinks_bnd : bufPtr.toNat + pb.links.length * 112 ≤ 2 ^ 64 := by omega
      have hcap_nz : (BitVec.ofNat 64 cap == 0#64) = false :=
        Bool.eq_false_iff.mpr (mt (ofNat64_eq_zero_iff (by omega)).mp hcap0)
      have hlsl := lsl7_sub_lsl4 hcap112
      have hsn_dl := deallocSN_le_frame d
      have hven_dl := e.hpl.ven_0x3ec
      have hcall_sl := d.drop_slice_epoch_pb_ok bufPtr pb.links pa sa
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp hsp]
      sep_rw [Entails.of_eq hpair]
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at *
      simp only [sepConj_assoc]
      sym_steps
      sym_call hcall_sl
      have hsimd1 : SimdD8To15Eq e.rb ‹_› := simd_of_sym_call _ hsimd ‹_›
      sym_steps
      refine reaches_merge_after2 bufPtr (pb.links.length * 112)
        ((cap - pb.links.length) * 112) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 from by omega]
      have hdealloc := dealloc_no_refund_ok m bufPtr (cap * 112) pa sa d.deallocSN d.dealloc_ok
      sym_call hdealloc
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      sep_rw [Entails.of_eq hpair.symm]
      refine reaches_bupd_in
        (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 8#64) .full bufPtr ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x10#64) .full
            (BitVec.ofNat 64 pb.links.length))
        (by sep_frame; exact Entails.rfl)
        (uninit_of_vecHdr24 ((e.rb.sp - 0x1380#64) + 0x30#64) (BitVec.ofNat 64 cap) bufPtr
          (BitVec.ofNat 64 pb.links.length)) ?_
      have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd1 ‹_›
      refine Reaches.mono_pre ?_
        (recv_at_3f0 e rbCur pb preInner pa sa rfl hsimdCur hx26 hpa hsa)
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
      sep_perm

theorem recv_at_3b0_pre {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (vn : VersionNegotiationPB) (preChain : Option ChainPB)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat) :
    RecvAt3b0 e cur vn preChain preInner pa sa := by
  unfold RecvAt3b0
  intro hsp hsimd hx20_nz hx26 hpa hsa
  dsimp only [OptVnWordOwn]
  sym_open_inv as ⟨cap, bufPtr, pad, _, hpad, hx20, hlen, hcap63, hbuf_nz, hbuf_bnd⟩
  have hcap0 : cap ≠ 0 := by rintro rfl; exact hx20_nz hx20
  simp only [hcap0, ↓reduceIte]
  obtain ⟨_, hsp8_al, hsp8_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x08 8 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hsp_al := spF_align16 e
  have hsn := deallocSN_le_frame d
  have hven := e.hpl.ven_0x3bc
  refine reaches_with_pers e.hcode ?_
  conv in regsOwn _ => rw [regs_with_sp_x20 hsp hx20]
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
  simp only [sepConj_assoc]
  sym_steps
  refine reaches_bupd_after2 (A := ptsTo bufPtr .full vn.authKey)
    (by sep_frame; exact Entails.rfl)
    (ptsTo_uninit_of_full bufPtr vn.authKey) ?_
  refine reaches_merge_after2 bufPtr vn.authKey.length (cap - vn.authKey.length) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show vn.authKey.length + (cap - vn.authKey.length) = cap from by omega]
  have hdealloc := dealloc_no_refund_ok m bufPtr cap pa sa d.deallocSN d.dealloc_ok
  sym_call hdealloc
  refine reaches_drop_1st ?_
  sym_bind_regs rbCur
  refine reaches_bupd_in
    (A := ptsToU64 (e.rb.sp - 0x1380#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 ((e.rb.sp - 0x1380#64) + 8#64) .full bufPtr ∗
      ptsToU64 ((e.rb.sp - 0x1380#64) + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      OptChainParamsPBOwn ((e.rb.sp - 0x1380#64) + 24#64) .full vn.chainParams ∗
      ptsToU32 ((e.rb.sp - 0x1380#64) + 36#64) .full vn.direction ∗
      ptsToU32 ((e.rb.sp - 0x1380#64) + 40#64) .full vn.minVersion ∗
      ptsTo ((e.rb.sp - 0x1380#64) + 44#64) .full pad)
    (by sep_frame; exact Entails.rfl)
    (uninit_of_vn_shell (e.rb.sp - 0x1380#64) (BitVec.ofNat 64 cap) bufPtr
      (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
  have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
  refine Reaches.mono_pre ?_
    (recv_at_3c0_pre e rbCur preChain preInner pa sa rfl hsimdCur hx26 hpa hsa)
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
  sep_perm

theorem recv_at_3a8_pre {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preVn : Option VersionNegotiationPB) (preChain : Option ChainPB)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat) :
    RecvAt3a8 e cur preVn preChain preInner pa sa := by
  unfold RecvAt3a8
  intro hsp hsimd hx26 hpa hsa
  cases preVn with
  | none =>
    dsimp only [OptVnWordOwn]
    sym_open_inv as ⟨tail, _, htail, hx20⟩
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp_x20 hsp hx20]
    sym_steps to 0x3c0
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_bupd_in
      (A := ptsToU64 e.spF .full vecNoneNicheWord ∗ ptsTo (e.spF + 8#64) .full tail)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_u64_tail e.spF vecNoneNicheWord 0x30 (by omega)) ?_
    refine Reaches.mono_pre ?_
      (recv_at_3c0_pre e rbCur preChain preInner pa sa rfl (simd_of_steps rbCur hsimd)
        hx26 hpa hsa)
    sep_perm
  | some vn =>
    by_cases hx20_z : cur.x20 = 0#64
    · refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp_x20 hsp hx20_z]
      sym_steps to 0x3c0
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      refine reaches_bupd_in (A := OptVnWordOwn m.Block e.spF cur.x20 (some vn))
        (by sep_frame; exact Entails.rfl)
        (forget_optVnWord_no_alloc_pre m.Block e.spF cur.x20 (some vn) (Or.inr hx20_z)) ?_
      refine Reaches.mono_pre ?_
        (recv_at_3c0_pre e rbCur preChain preInner pa sa rfl (simd_of_steps rbCur hsimd)
          hx26 hpa hsa)
      sep_perm
    · refine reaches_optVn_slt_4th hx20_z fun hslt => ?_
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp hsp]
      sym_steps to 0x3b0
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      refine Reaches.mono_pre ?_
        (recv_at_3b0_pre e rbCur vn preChain preInner pa sa rfl (simd_of_steps rbCur hsimd)
          hx20_z hx26 hpa hsa)
      sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiCleanupPre
