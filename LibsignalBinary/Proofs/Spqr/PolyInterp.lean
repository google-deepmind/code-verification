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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Lagrange Interpolation (`LibsignalBinary.Proofs.Spqr.PolyInterp`)

Pure totality and `0-sorry` `AbiCallOk` contracts for `Poly::lagrange_interpolate_prepare` and
`Poly::lagrange_interpolate_complete` on `SpqrCpuStorageHwReady` and `SpqrOnceStorageInv`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyInterp
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepExists_elim bupd_mono bupd_frame_l bupd_frame_r
  bupd_sepConj ptsTo_uninit_of_full ptsToUninit_add Reaches_ptsTo_va_bound)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMul)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes PolyOwn)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.CpuCheck (initAtom storageAtom forceVtableAtom SpqrCpuInitDeps storage_add16_align4)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (reduceBytesAtom dup_roData_reduceBytes ubfx16_x9_eq zext64_trunc32_xor)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (gf16Mul2UnreducedAtom oncePanicLocAtom SpqrCpuStorageHwReady SpqrOnceStorageInv spqrOnceStorageInv_of_init spqrOnceStorageInv_of_ready
  spqrCpuStorageReadyAt_hw reaches_pure_4th exec_abi_call_norm spqr_once_call_unpacked_sym_ok spqrOnceCallUnpackedSpec_frameX16 spqrOnceCallUnpackedSpec_frameX30 mul2UnreducedOut
  gf16Mul2UnreducedSpec_frameX16 gf16Mul2UnreducedSpec_frameX30 gf16_mul2_unreduced_atom_ok polyReduce_polyMul_comm lsr56_unred_eq lsr32_unred_eq eor_reduce_final_eq)
open LibsignalBinary.Proofs.Spqr.Gf16 (Gf16CodeCtx gf16DivImplReadySpec_frameX16 gf16DivImplReadySpec_frameX30
  gf16DivImplOnceInvSpec_frameX16 gf16DivImplOnceInvSpec_frameX30 gf16_div_impl_ready_atom_ok gf16_div_impl_atom_ok)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyLagrangePrepAtom polyLagrangeCompAtom SpqrPolyExtDeps gf16ListLeBytes_cons)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (multXdiffTrailingPure multXdiffTrailingPure_length lagrangePrepLoopPure polyLagrangePrepVal polyLagrangePrepVal_length lagrangeInterpolatePrepare_eq_ok
  SpqrPolyInterpPlacement SpqrPolyInterpCodeCtx ptsTo_ptListLeBytes_focus ptsTo_gf16ListLeBytes_focus_pair reaches_unfocus_pt reaches_unpack_ready reaches_unpack_init reaches_unpack_once
  PolyLagrangePrepRawPostGen PolyLagrangePrepRawPost polyLagrangePrepRaw_to_polyOwn
  polyLagrangePrepRawReadyUnifiedSpec polyLagrangePrepRawOnceInvUnifiedSpec
  polyLagrangePrepRawReadySpec polyLagrangePrepReadySpec polyLagrangePrepRawOnceInvSpec polyLagrangePrepOnceInvSpec
  polyLagrangePrepRawReadySpec_frameX16 polyLagrangePrepRawReadySpec_frameX30 polyLagrangePrepReadySpec_frameX16 polyLagrangePrepReadySpec_frameX30
  polyLagrangePrepRawOnceInvSpec_frameX16 polyLagrangePrepRawOnceInvSpec_frameX30 polyLagrangePrepOnceInvSpec_frameX16 polyLagrangePrepOnceInvSpec_frameX30
  lsl1_ofNat_eq lsl2_ofNat_eq SimdCalleeSaved apply_with_regs drop_ro_u16_at trunc16_zext16 trunc16_mov_w resolveTarget_atom_0 resolveTarget_atom_8 resolveTarget_atom_16 pack_storage_hw_ready reaches_pts_va5 PrepLoopSlots
  prep_outer_simd_pre_step prep_inner_step_from_1b8 prep_outer_tail_step prep_outer_loop_ready PrepMidState prep_with_mid_alloc poly_lagrange_prep_raw_ready_unified_atom_ok poly_lagrange_prep_raw_ready_atom_ok prep_wrap_polyOwn poly_lagrange_prep_ready_atom_ok
  unpack_interp_ctx finish_abi_call_post)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_0AtomId lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId)
export LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepVal polyLagrangePrepVal_length lagrangeInterpolatePrepare_eq_ok SpqrPolyInterpPlacement SpqrPolyInterpCodeCtx)
export LibsignalBinary.Proofs.Spqr.PolyInterpPrep (PolyLagrangePrepRawPost polyLagrangePrepRaw_to_polyOwn polyLagrangePrepRawReadySpec polyLagrangePrepReadySpec)
export LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepRawOnceInvSpec polyLagrangePrepOnceInvSpec poly_lagrange_prep_raw_ready_atom_ok poly_lagrange_prep_ready_atom_ok)
export LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepRawReadySpec_frameX16 polyLagrangePrepRawReadySpec_frameX30 polyLagrangePrepReadySpec_frameX16 polyLagrangePrepReadySpec_frameX30)
export LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepRawOnceInvSpec_frameX16 polyLagrangePrepRawOnceInvSpec_frameX30 polyLagrangePrepOnceInvSpec_frameX16 polyLagrangePrepOnceInvSpec_frameX30)
attribute [local simp] gf16Mul2UnreducedSpec_frameX16 gf16Mul2UnreducedSpec_frameX30 spqrOnceCallUnpackedSpec_frameX16 spqrOnceCallUnpackedSpec_frameX30 gf16DivImplReadySpec_frameX16 gf16DivImplReadySpec_frameX30
  gf16DivImplOnceInvSpec_frameX16 gf16DivImplOnceInvSpec_frameX30

/-! ## 1. `Poly::lagrange_interpolate_prepare` `OnceInv` Contracts -/
private theorem abi_post_mono {rb0 : MachineRegs} {s1 s2 : Nat} {P Q : SepProp} (hs : s1 = s2) (hPQ : P ⊢ Q) (pc : BitVec 64) :
    (⌜pc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp s1 ∗ P) ⊢
    (⌜pc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp s2 ∗ Q) := by
  subst hs; refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hPQ)))
    (sepExists_intro (fun y => ⌜CalleeSavedPreserved rb0 y⌝ ∗ regsOwn y ∗ StackBelow rb0.sp s1 ∗ Q) rb'))
private theorem reclaim_prep_once {onExit : ProcessOutcome → Prop} {pc sp' : BitVec 64} {P A B rest : SepProp} [SepPersistent A] {w4 : List (BitVec 8)} {v1 v2 : BitVec 64} {post : BitVec 64 → SepProp}
    (hpre : P ⊢ A ∗ B ∗ ptsToUninit sp' 4 ∗ ptsTo (sp' + 4#64) .full w4 ∗ ptsToUninit (sp' + 208#64) 8 ∗ ptsTo (sp' + 216#64) .full (leBytes64 v1) ∗
      ptsTo (sp' + 224#64) .full (leBytes64 v2) ∗ ptsToUninit (sp' + 232#64) 8 ∗ rest) (hw4 : w4.length = 4)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 208#64) 32 ∗ rest) post) : Reaches onExit pc P post := by
  have hb1 : (ptsToUninit sp' 4 ∗ ptsTo (sp' + 4#64) .full w4) ⊢ |==> ptsToUninit sp' 8 := by
    refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [hw4, ptsToUninit_add (m := 4) (n := 4) (by decide)]; exact Entails.rfl
  have hb2 : (ptsToUninit (sp' + 208#64) 8 ∗ (ptsTo (sp' + 216#64) .full (leBytes64 v1) ∗ ptsTo (sp' + 224#64) .full (leBytes64 v2)) ∗ ptsToUninit (sp' + 232#64) 8) ⊢ |==> ptsToUninit (sp' + 208#64) 32 := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    change (ptsToUninit (sp' + 208#64) 8 ∗ ((ptsToUninit (sp' + 216#64) 8 ∗ ptsToUninit (sp' + 224#64) 8) ∗ ptsToUninit (sp' + 232#64) 8)) ⊢ _
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by decide, ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show (sp' + 208#64) + BitVec.ofNat 64 8 = sp' + 216#64 by rw [BitVec.add_assoc]; rfl, show (sp' + 216#64) + BitVec.ofNat 64 8 = sp' + 224#64 by rw [BitVec.add_assoc]; rfl,
      show (sp' + 224#64) + BitVec.ofNat 64 8 = sp' + 232#64 by rw [BitVec.add_assoc]; rfl]
    sep_perm
  have hb := Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hb1 hb2) (bupd_sepConj _ _))) (bupd_frame_r _ (A ∗ B ∗ rest))
  exact Reaches.mono_pre (hpre.trans (by sep_perm)) (Reaches.bupd_left hb (Reaches.mono_pre (by sep_perm) hk))
set_option maxHeartbeats 400000 in
theorem poly_lagrange_prep_raw_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
      (polyLagrangePrepRawOnceInvUnifiedSpec pl A.Heap A.Block A.maxReq A.allocPhys A.allocSlots sretPtr ptsPtr dq pts physAvail slotsAvail A.allocStackNeed lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  have hready := poly_lagrange_prep_raw_ready_unified_atom_ok A hshim hmemset hpl hctx sretPtr ptsPtr dq pts physAvail slotsAvail; rcases unpack_interp_ctx hctx with ⟨hcode, _, _, _, _, _, _, _, _, hcode_unred, hroRed, hroPanic⟩
  have hroVtab : ctx ⊢ RODataAtomLoaded forceVtableAtom pl := Entails.trans hcpu.code_cpu (by unfold CpuCheck.SpqrCpuCodeCtx; sep_cancel)
  have hven1b4 := hpl.ven_prep 0x1b4 (by simp); have hven1f0 := hpl.ven_prep 0x1f0 (by simp); have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred (hcpu.pmull_ok rfl)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [polyLagrangePrepRawOnceInvUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hreqMax, hphys, hslots⟩ =>
    reaches_unpack_once pl (ctx := ctx) (regs := regsOwn rb0) (by sep_cancel; exact Entails.rfl) ?_ ?_
  · let subCap := 128 + A.allocStackNeed + hwcapStackNeed
    refine Reaches.mono_pre (by rw [show 464 + A.allocStackNeed + hwcapStackNeed = 336 + subCap by omega]; sep_perm)
      (Reaches.mono_post (abi_post_mono (by omega) (by sep_perm)) (prep_with_mid_alloc A hshim hmemset hpl hctx sretPtr ptsPtr dq pts physAvail slotsAvail subCap
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrWritableInit pl ∗ hwcapInv) (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)
        (by omega) (sepConj_mono_right _ (sepConj_mono_left _ (spqrOnceStorageInv_of_init pl))) hsp0 hx0 hx1 hx2 hreqMax hphys hslots
        fun pt0 ptsRest bufPtr q20 q30 frameR rb1 hpts hbnd_pts hoff_lt hsp_align hsimd1 hc1 hx11 hx21 hx22 hcont => ?_))
    dsimp only [PrepMidState]; let sp' := rb0.sp - 336#64; let n := (pt0 :: ptsRest).length; let coeffs0 := List.replicate n GF16.ZERO ++ [GF16.ONE]; have hlen_pos : 1 ≤ n := by simp [n]
    have hlen0 : coeffs0.length = n + 1 := by simp [coeffs0, n]
    have hbnd_c : 2 * coeffs0.length ≤ 2 ^ 64 := by rw [hlen0]; dsimp [n] at *; omega
    refine reaches_unpack_init pl hpl.gf16.storage_align (by sep_cancel; exact Entails.rfl) fun halign hbnd_st => ?_
    have halign4 := storage_add16_align4 halign hbnd_st
    refine Reaches.mono_pre (by sep_perm) (prep_outer_simd_pre_step (rb0 := rb0) (rb := rb1) (sp' := sp') (ptsPtr := ptsPtr) (dq := dq) (pts := pt0 :: ptsRest) (q20 := q20) (q30 := q30) (i := 0)
      (R := StackBelow sp' subCap ∗ ptsTo bufPtr .full (gf16ListLeBytes coeffs0) ∗ ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 208#64) 32 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv ∗
        ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗ ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ frameR)
      hcode (by simp) hbnd_pts hsp_align hsimd1 hc1 hx11 fun rb2 hsimd2 hc2 hx19_2 hx21_2 hx22_2 hx25_2 hx27_2 hx28_2 => ?_)
    rcases hc2 with ⟨hsp2, hx20_2, hx23_2, hx24_2, hx26_2, hx29_2⟩
    have hstor_id : storageAtom.id = rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId := rfl
    have hsp208_s : ptsToUninit (sp' + 208#64) 32 = (ptsToUninit (sp' + 208#64) 8 ∗ ptsToUninit (sp' + 216#64) 16 ∗ ptsToUninit (sp' + 232#64) 8) := by
      rw [show (32 : Nat) = 8 + (16 + 8) by decide, ptsToUninit_add (by decide), ptsToUninit_add (by decide), show (sp' + 208#64) + BitVec.ofNat 64 8 = sp' + 216#64 by rw [BitVec.add_assoc]; rfl,
        show (sp' + 216#64) + BitVec.ofNat 64 16 = sp' + 232#64 by rw [BitVec.add_assoc]; rfl]
    rw [ptsTo_gf16ListLeBytes_focus_pair (coeffs := coeffs0) (idx := n) hlen_pos (by omega) hbnd_c, ptsToUninit_add (addr := sp') (m := 4) (n := 4) (by decide), hsp208_s]
    have hrb2_eq : rb2 = { rb2 with
        sp := sp', x19 := bufPtr + BitVec.ofNat 64 (2 * (n - 1)), x20 := BitVec.ofNat 64 n, x21 := -1#64, x22 := bufPtr + BitVec.ofNat 64 (2 * (n - 1)),
        x23 := pl.atomAddr storageAtom.id + 16#64, x24 := Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0), x25 := BitVec.zeroExtend 64 pt0.x.value, x26 := pl.atomAddr reduceBytesAtom.id,
        x27 := bufPtr + BitVec.ofNat 64 (2 * (n - 1)), x28 := -1#64, x29 := sp' + 240#64 } := by
      have := hx19_2.trans hx22; have := hx21_2.trans hx21; have := hx22_2.trans hx22; have := hx27_2.trans hx22; have := hx28_2.trans hx21; clear hsimd2; cases rb2; simp_all [sp', n]
    have hn2_eq : 2 * n = 2 * (n - 1) + 2 := by omega
    rw [hrb2_eq]; clear hrb2_eq; rw [hn2_eq]
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE]
    rw [hstor_id] at halign4 ⊢; sym_steps to 0x198; rw [← hn2_eq]; sym_steps to 0x1f0
    rw [resolveTarget_atom_8]
    rw [show (sp' + 240#64) - 24#64 = sp' + 216#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    rw [show (sp' + 240#64) - 16#64 = sp' + 224#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    rw [show (pl.atomAddr rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64 by rw [hstor_id, BitVec.add_assoc]; rfl]
    rw [← ptsToU64_pair_eq]; rw [show (sp' + 216#64) + 8#64 = sp' + 224#64 by rw [BitVec.add_assoc]; rfl]
    rw [← hstor_id]
    have honce := spqr_once_call_unpacked_sym_ok (sp' + 224#64) (sp' + 216#64) lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu
    have hpure_once : pl.atomAddr storageAtom.id + 16#64 = pl.atomAddr storageAtom.id + 16#64 ∧ sp' + 224#64 = sp' + 224#64 ∧
        pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_0AtomId = pl.atomAddr forceVtableAtom.id ∧
        (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 := ⟨rfl, rfl, rfl, halign, hbnd_st⟩
    conv => arg 3; simp only [show (3#32 : BitVec 32) = VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE from rfl]
    sym_call honce; have hcs_o := ‹CalleeSavedPreserved _ _›; rw [spqrCpuStorageReadyAt_hw pl]; refine reaches_unpack_ready pl (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
    rw [hstor_id]; sym_steps to 0x1b4; sym_call hunred_ok; have hcs_u := ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_
    rw [trunc16_zext16, trunc16_mov_w, show (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 16 = 0#16 from rfl] at hx0_u
    rw [← hstor_id]; refine reclaim_prep_once (A := ctx) (B := regsOwn _) (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) rfl (apply_with_regs fun rb_u hrb_u => ?_)
    have hsimd_ou := SimdCalleeSaved.step_cs (rb4 := rb_u) (SimdCalleeSaved.step_cs hsimd2 hcs_o (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _)) hcs_u (SimdCalleeSaved.refl _) (by rw [hrb_u]; exact SimdCalleeSaved.refl _)
    let storRest := ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 208#64) 32 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv ∗ ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
      ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
      ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ frameR
    refine Reaches.mono_pre (by dsimp only [ptsToU64, storRest]; sep_perm) (prep_inner_step_from_1b8 (rb0 := rb0) (rb := rb_u) (sp' := sp') (bufPtr := bufPtr) (coeffs := coeffs0) (pix := pt0.x) (offset := n) (idx := n) (rem := 0)
      (R := StackBelow sp' subCap ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗ ptsToU64 (sp' + 72#64) .full (BitVec.ofNat 64 1) ∗
        ptsTo ptsPtr dq (ptListLeBytes (pt0 :: ptsRest)) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full 0#32 ∗ storRest)
      hcode hroRed hsimd_ou
      ⟨by rw [hrb_u], by rw [hrb_u], by rw [hrb_u, hstor_id], by rw [hrb_u, hstor_id], by rw [hrb_u], by rw [hrb_u]⟩
      hlen_pos (Nat.add_zero _) hlen0 hoff_lt (by rw [hrb_u]; exact hx0_u)
      (by rw [hrb_u]) (by rw [hrb_u]) (by rw [hrb_u])
      (fun _ rb3 hsimd3 hc3 hx21_3 hx22_3 => ?_) (fun _ h => nomatch h))
    let coeffs1 := multXdiffTrailingPure pt0.x n 1 coeffs0
    rw [show coeffs0.set (n - 1) (GF16.sub (coeffs0[n - 1]'(by omega)) (GF16.mul (coeffs0[n]'(by omega)) pt0.x)) = coeffs1 by
      conv_rhs => unfold coeffs1 multXdiffTrailingPure
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show n < coeffs0.length by omega),
        List.getElem?_eq_getElem (show n - 1 < coeffs0.length by omega),
        Option.getD_some, Option.getD_some]; rfl]
    have htail0 := prep_outer_tail_step (rb0 := rb0) (rb := rb3) (sp' := sp') (bufPtr := bufPtr) (i := 0) (offset := n)
      (R := StackBelow sp' subCap ∗ PrepLoopSlots sp' ptsPtr q20 q30 ∗ ptsTo ptsPtr dq (ptListLeBytes (pt0 :: ptsRest)) ∗
        ptsTo bufPtr .full (gf16ListLeBytes coeffs1) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full 0#32 ∗ storRest)
      hcode hoff_lt hsp_align hsimd3 hc3 (hx21_3.trans (by rw [hrb_u])) (by rw [hx22_3, hrb_u, Nat.sub_zero]) hlen_pos
      (fun hn1 rb4 hsimd4 hsp4 hx29_4 => by
        have hnil : ptsRest = [] := List.eq_nil_of_length_eq_zero (by dsimp [n] at hn1; omega)
        subst hnil
        rw [show coeffs1 = (polyLagrangePrepVal [pt0]).coefficients by
          unfold polyLagrangePrepVal; conv_rhs => unfold lagrangePrepLoopPure
          rfl]
        dsimp only [storRest]
        sep_rw [Gf16Aux.ctx_dup_pmull (hcpu.pmull_ok rfl)]
        sep_rw [pack_storage_hw_ready pl halign hbnd_st]; sep_rw [spqrOnceStorageInv_of_ready pl]
        exact Reaches.mono_pre (by dsimp only [PrepMidState]; sep_perm) (hcont rb4 hsimd4 hsp4 hx29_4))
      (fun hgt1 rb4 hsimd4 hc4 hx11_4 hx21_4 hx22_4 => by
        have hloop := prep_outer_loop_ready (rb0 := rb0) (sp' := sp') (bufPtr := bufPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pt0 :: ptsRest) (q20 := q20) (q30 := q30) (stackRem := subCap)
          (R := storRest) hcode hcode_unred (hcpu.pmull_ok rfl) hroRed hven1b4 halign4 hbnd_pts hoff_lt hsp_align (n - 2) 1 coeffs1 rb4 (by omega) (by dsimp [coeffs1]; rw [multXdiffTrailingPure_length]; exact hlen0)
          hsimd4 hc4 hx11_4 hx21_4 hx22_4 (fun rb5 hsimd5 hsp5 hx29_5 => by
            have hn_eq : (pt0 :: ptsRest).length = (n - 2 + 1) + 1 := by dsimp [n] at hgt1 ⊢; omega
            have hval_gt : lagrangePrepLoopPure (pt0 :: ptsRest) n 1 (n - 2 + 1) coeffs1 = (polyLagrangePrepVal (pt0 :: ptsRest)).coefficients := by
              unfold polyLagrangePrepVal; dsimp only; conv_rhs => rw [hn_eq]; unfold lagrangePrepLoopPure
              rw [← hn_eq]; rfl
            rw [hval_gt]; dsimp only [storRest, VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
            sep_rw [Gf16Aux.ctx_dup_pmull (hcpu.pmull_ok rfl)]
            sep_rw [pack_storage_hw_ready pl halign hbnd_st]; sep_rw [spqrOnceStorageInv_of_ready pl]
            exact Reaches.mono_pre (by dsimp only [PrepMidState]; sep_perm) (hcont rb5 hsimd5 hsp5 hx29_5))
        dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hloop
        exact Reaches.mono_pre (by sep_perm) hloop)
    exact Reaches.mono_pre (by sep_perm) htail0
  · apply exec_abi_call_norm (R := ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv) (464 + A.allocStackNeed + hwcapStackNeed) hready hsp0 (by dsimp [polyLagrangePrepRawReadyUnifiedSpec]; omega)
    · dsimp only [polyLagrangePrepRawReadyUnifiedSpec]
      exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left (And.intro hx0 (And.intro hx1 (And.intro hx2 (And.intro hreqMax (And.intro hphys hslots))))) Entails.rfl)) (by sep_perm)
    · intro rb' hcs
      exact finish_abi_call_post rb0 rb' hcs (by dsimp only [polyLagrangePrepRawReadyUnifiedSpec]; sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm)
theorem poly_lagrange_prep_raw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
      (polyLagrangePrepRawOnceInvSpec pl m sretPtr ptsPtr dq pts physAvail slotsAvail allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) :=
  poly_lagrange_prep_raw_unified_atom_ok hdeps.toAllocIface hdeps.shim_ok hdeps.memset_ok hpl hctx
    sretPtr ptsPtr dq pts physAvail slotsAvail lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu
theorem poly_lagrange_prep_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (physAvail slotsAvail : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) : AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
      (polyLagrangePrepOnceInvSpec pl m sretPtr ptsPtr dq pts physAvail slotsAvail allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) :=
  prep_wrap_polyOwn (poly_lagrange_prep_raw_atom_ok hpl hctx hdeps sretPtr ptsPtr dq pts physAvail slotsAvail lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu) rfl rfl rfl rfl rfl rfl

/-! ## 2. Pure Totality for `Poly.lagrangeInterpolateComplete` -/
@[expose] def lagrangeDivLoopPure (pix scale : GF16) (len : Nat) : Nat → Nat → List GF16 → List GF16
  | _, 0, coeffs => coeffs
  | j, rem + 1, coeffs =>
    let idx := len - j; let cIdx := coeffs.getD idx GF16.ZERO; let cPrev := coeffs.getD (idx - 1) GF16.ZERO
    lagrangeDivLoopPure pix scale len (j + 1) rem ((coeffs.set idx (GF16.mul cIdx scale)).set (idx - 1) (GF16.add cPrev (GF16.mul cIdx pix)))
theorem lagrangeDivLoopPure_length (pix scale : GF16) (len : Nat) : ∀ j rem coeffs, (lagrangeDivLoopPure pix scale len j rem coeffs).length = coeffs.length
  | _, 0, _ => rfl
  | j, rem + 1, _ => by simp only [lagrangeDivLoopPure, lagrangeDivLoopPure_length pix scale len (j + 1) rem, List.length_set]
theorem lagrangeCompleteDivLoop_eq_ok (pix scale : GF16) (len : Nat) : ∀ j rem coeffs, 1 ≤ j → j + rem = len → coeffs.length = len →
      Poly.lagrangeCompleteDivLoop pix scale len j rem coeffs = .ok (lagrangeDivLoopPure pix scale len j rem coeffs)
  | _, 0, _, _, _, _ => rfl
  | j, rem + 1, coeffs, hj1, hsum, hlen => by
    have hgi : coeffs[len - j]? = some (coeffs[len - j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hgp : coeffs[len - j - 1]? = some (coeffs[len - j - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [Poly.lagrangeCompleteDivLoop, lagrangeDivLoopPure, show ¬ (j > len) by omega, ↓reduceIte,
      beq_false_of_ne (show len - j ≠ 0 by omega), Bool.false_eq_true, List.getD_eq_getElem?_getD, hgi, hgp, Option.getD_some]
    exact lagrangeCompleteDivLoop_eq_ok pix scale len (j + 1) rem _ (by omega) (by omega) (by simp [hlen])
@[expose] def polyLagrangeCompVal (self : Poly) (pts : List Pt) (i : Nat) : Poly :=
  let pi := pts.getD i { x := GF16.ZERO, y := GF16.ZERO }; let scale := GF16.div pi.y (Poly.lagrangeDenominator pi.x pts); let len := self.coefficients.length
  if len ≤ 1 then self else { coefficients := lagrangeDivLoopPure pi.x scale len 1 (len - 1) self.coefficients }
theorem polyLagrangeCompVal_length (self : Poly) (pts : List Pt) (i : Nat) : (polyLagrangeCompVal self pts i).coefficients.length = self.coefficients.length := by
  dsimp only [polyLagrangeCompVal]; split <;> simp [lagrangeDivLoopPure_length]
theorem lagrangeInterpolateComplete_eq_ok {self : Poly} {pts : List Pt} {i : Nat} (hi : i < pts.length) : Poly.lagrangeInterpolateComplete self pts i = .ok (polyLagrangeCompVal self pts i) := by
  simp only [Poly.lagrangeInterpolateComplete, polyLagrangeCompVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, bind, Except.bind, pure, Except.pure]
  by_cases hle : self.coefficients.length ≤ 1
  · simp [hle]
  · simp only [hle, ↓reduceIte, lagrangeCompleteDivLoop_eq_ok pts[i].x _ self.coefficients.length 1 (self.coefficients.length - 1) self.coefficients (Nat.le_refl _) (by omega) rfl]

/-! ## 3. `Poly::lagrange_interpolate_complete` Specifications & Helpers -/
@[expose] def polyLagrangeCompReadySpec (pl : LinkPlacement) (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i : Nat) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 self.coefficients.length ∧ rb.x2 = ptsPtr ∧ rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 i ∧ i < pts.length⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes self.coefficients) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ SpqrCpuStorageHwReady pl
  post := fun _ _ =>
    ptsTo coeffsPtr .full (gf16ListLeBytes (polyLagrangeCompVal self pts i).coefficients) ∗
    ptsTo ptsPtr dq (ptListLeBytes pts) ∗ SpqrCpuStorageHwReady pl
@[expose] def polyLagrangeCompOnceInvSpec (pl : LinkPlacement) (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 304 + hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 self.coefficients.length ∧ rb.x2 = ptsPtr ∧ rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 i ∧ i < pts.length⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes self.coefficients) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
  post := fun _ _ =>
    ptsTo coeffsPtr .full (gf16ListLeBytes (polyLagrangeCompVal self pts i).coefficients) ∗
    ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv
#derive_abi_frames polyLagrangeCompOnceInvSpec
private theorem lsr56_unred_eq' (a b1 b2 : BitVec 16) : mul2UnreducedOut a b1 b2 >>> 56 = BitVec.zeroExtend 64 (((polyMul b1 a) >>> 24).truncate 8) := lsr56_unred_eq a b1 b2
private theorem lsr32_unred_eq' (a b1 b2 : BitVec 16) : mul2UnreducedOut a b1 b2 >>> 32 = BitVec.zeroExtend 64 (polyMul b1 a) := lsr32_unred_eq a b1 b2
private theorem comp_mul1_reduce_eq (a b : GF16) :
    let p := polyMul b.value a.value; let v1 := p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (reduceByteEntry ((v1 >>> 16).truncate 8)) ^^^ BitVec.zeroExtend 64 v1))).truncate 16 = (GF16.mul a b).value := by
  cases a; cases b; exact (eor_reduce_final_eq _).trans (polyReduce_polyMul_comm _ _)
private theorem trunc32_zext16_eq_iff (a b : GF16) : BitVec.truncate 32 (BitVec.zeroExtend 64 a.value) = BitVec.truncate 32 (BitVec.zeroExtend 64 b.value) ↔ a = b := by
  cases a; cases b; simp only [GF16.mk.injEq]
  exact ⟨fun h => by simpa [BitVec.truncate_eq_setWidth] using congrArg (BitVec.truncate 16) h, fun h => by rw [h]⟩
private theorem trunc16_eor_zext16_sub (pix pjx : GF16) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 pjx.value ^^^ BitVec.zeroExtend 64 pix.value))).truncate 16 = (GF16.sub pix pjx).value := by
  change _ = pix.value ^^^ pjx.value; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hk, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and]
  exact Bool.xor_comm _ _
private theorem trunc16_mov_reg (v : BitVec 64) : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v)))).truncate 16 = v.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]
private theorem trunc16_eor_cprev_eq (cPrev delta : GF16) {w : BitVec 64} (hw : (BitVec.zeroExtend 64 (BitVec.truncate 32 w)).truncate 16 = delta.value) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 cPrev.value ^^^ BitVec.zeroExtend 64 (BitVec.truncate 32 w)))).truncate 16 = (GF16.add cPrev delta).value := by
  change _ = cPrev.value ^^^ delta.value; rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]
private theorem reaches_coeffs_va4 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64} {coeffs : List GF16} {A B C rest : SepProp} {Q : BitVec 64 → SepProp}
    (hk : 2 * coeffs.length ≤ USER_VA_LIMIT → Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo ptr .full (gf16ListLeBytes coeffs) ∗ rest) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo ptr .full (gf16ListLeBytes coeffs) ∗ rest) Q := by
  cases coeffs with
  | nil => exact hk (by dsimp [USER_VA_LIMIT]; omega)
  | cons c cs =>
    have hne : gf16ListLeBytes (c :: cs) ≠ [] := by simp [gf16ListLeBytes_cons, leBytes16]
    refine Reaches.mono_pre (P' := ptsTo ptr .full (gf16ListLeBytes (c :: cs)) ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches_ptsTo_va_bound hne fun hva => ?_)
    rw [gf16ListLeBytes_length] at hva; exact Reaches.mono_pre (by sep_perm) (hk (by omega))
private theorem ptsTo_gf16ListLeBytes_unfocus_set2 {base : BitVec 64} {coeffs : List GF16} {idx : Nat} (vPrev vIdx : GF16) (h1 : 1 ≤ idx) (hidx : idx < coeffs.length) (hbnd : 2 * coeffs.length ≤ 2 ^ 64) :
    (ptsTo base .full (gf16ListLeBytes (coeffs.take (idx - 1))) ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * (idx - 1))) .full vPrev.value ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * idx)) .full vIdx.value ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (coeffs.drop (idx + 1)))) = ptsTo base .full (gf16ListLeBytes ((coeffs.set idx vIdx).set (idx - 1) vPrev)) := by
  let c2 := (coeffs.set idx vIdx).set (idx - 1) vPrev; rw [ptsTo_gf16ListLeBytes_focus_pair (coeffs := c2) h1 (by simp [c2, hidx]) (by simpa [c2] using hbnd)]
  simp only [c2, List.take_set_of_le (by omega : idx - 1 ≤ idx - 1), List.take_set_of_le (by omega : idx - 1 ≤ idx),
    List.drop_set_of_lt (by omega : idx - 1 < idx + 1), List.drop_set_of_lt (by omega : idx < idx + 1)]
  rw [List.getElem_set_self, List.getElem_set_ne (by omega : idx - 1 ≠ idx), List.getElem_set_self]
private theorem reclaim_sp32_once {onExit : ProcessOutcome → Prop} {pc sp' : BitVec 64} {P A B rest : SepProp} [SepPersistent A]
    {w : List (BitVec 8)} {v16 v24 : BitVec 64} {post : BitVec 64 → SepProp}
    (hpre : P ⊢ A ∗ B ∗ ptsToUninit sp' 12 ∗ ptsTo (sp' + 12#64) .full w ∗ ptsTo (sp' + 16#64) .full (leBytes64 v16) ∗ ptsTo (sp' + 24#64) .full (leBytes64 v24) ∗ rest)
    (hw : w.length = 4) (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit sp' 32 ∗ rest) post) : Reaches onExit pc P post := by
  have hb32 : (ptsToUninit sp' 12 ∗ ptsTo (sp' + 12#64) .full w ∗ ptsTo (sp' + 16#64) .full (leBytes64 v16) ∗ ptsTo (sp' + 24#64) .full (leBytes64 v24)) ⊢ |==> ptsToUninit sp' 32 := by
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)))
      (bupd_sepConj _ _))) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [hw]; change (ptsToUninit sp' 12 ∗ ptsToUninit (sp' + 12#64) 4 ∗ ptsToUninit (sp' + 16#64) 8 ∗ ptsToUninit (sp' + 24#64) 8) ⊢ _
    rw [show (32 : Nat) = 12 + (4 + (8 + 8)) by decide, ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show (sp' + BitVec.ofNat 64 12) + BitVec.ofNat 64 4 = sp' + 16#64 by rw [BitVec.add_assoc]; rfl, show (sp' + 16#64) + BitVec.ofNat 64 8 = sp' + 24#64 by rw [BitVec.add_assoc]; rfl]
    exact Entails.rfl
  exact Reaches.mono_pre (hpre.trans (by sep_perm)) (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hb32) (bupd_frame_r _ (A ∗ B ∗ rest))) (Reaches.mono_pre (by sep_perm) hk))

/-! ## 4. `Poly::lagrange_interpolate_complete` Loop & Contract Proofs -/
private def CompDenomRegs (pl : LinkPlacement) (sp' coeffsPtr ptsPtr : BitVec 64) (len ptsLen i : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = sp' ∧ rb.x20 = coeffsPtr ∧ rb.x22 = BitVec.ofNat 64 len ∧
  rb.x24 = pl.atomAddr storageAtom.id + 16#64 ∧ rb.x25 = pl.atomAddr reduceBytesAtom.id ∧
  rb.x26 = ptsPtr + BitVec.ofNat 64 (4 * i) ∧ rb.x27 = Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0) ∧
  rb.x28 = ptsPtr + BitVec.ofNat 64 (4 * ptsLen) ∧ rb.x29 = sp' + 32#64
private def denomStep (pix d : GF16) (pj : Pt) : GF16 :=
  if pix == pj.x then d else GF16.mul d (GF16.sub pix pj.x)
private theorem comp_denom_head_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs}
    {sp' coeffsPtr ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt} {denom : GF16} {len i j rem : Nat} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded polyLagrangeCompAtom pl)
    (hi : i < pts.length) (hpts_va : ptsPtr.toNat + 4 * pts.length ≤ 2 ^ 48) (hsum : j + rem = pts.length) (hsimd : SimdCalleeSaved rb0 rb) (hc : CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb)
    (hx0 : rb.x0.truncate 16 = denom.value) (hx19 : rb.x19 = ptsPtr + BitVec.ofNat 64 (4 * j)) (hd0 : rem = 0 → ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 →
      CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb1 → rb1.x0.truncate 16 = denom.value → Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x100#64)
        (ctx ∗ regsOwn rb1 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R) post) (heq : ∀ (rem' : Nat) (hj : j < pts.length), rem = rem' + 1 → pts[i].x = pts[j].x →
      ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb1 → rb1.x0.truncate 16 = denom.value → rb1.x19 = ptsPtr + BitVec.ofNat 64 (4 * (j + 1)) →
      Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x54#64) (ctx ∗ regsOwn rb1 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R) post)
    (hne : ∀ (rem' : Nat) (hj : j < pts.length), rem = rem' + 1 → pts[i].x ≠ pts[j].x → ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb1 →
      rb1.x0 = rb.x0 → rb1.x19 = ptsPtr + BitVec.ofNat 64 (4 * (j + 1)) → rb1.x21 = BitVec.zeroExtend 64 pts[j].x.value → rb1.x23 = BitVec.zeroExtend 64 pts[i].x.value →
      Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x6c#64) (ctx ∗ regsOwn rb1 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R) post) : Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x54#64)
      (ctx ∗ regsOwn rb ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ R) post := by
  rcases hc with ⟨hsp, hx20, hx22, hx24, hx25, hx26, hx27, hx28, hx29⟩; have hbnd64 : 4 * pts.length ≤ 2 ^ 64 := by omega
  have hrb_eq : rb = { rb with
      sp := sp', x19 := ptsPtr + BitVec.ofNat 64 (4 * j), x26 := ptsPtr + BitVec.ofNat 64 (4 * i), x28 := ptsPtr + BitVec.ofNat 64 (4 * pts.length) } := by cases rb; simp_all
  cases rem with
  | zero =>
    have hj_eq : j = pts.length := by omega
    subst hj_eq; rw [hrb_eq]; clear hrb_eq; sym_steps to 0x100
    refine apply_with_regs fun rb_f hrb_f => hd0 rfl rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f], by rw [hrb_f]; exact hx20, by rw [hrb_f]; exact hx22, by rw [hrb_f]; exact hx24,
        by rw [hrb_f]; exact hx25, by rw [hrb_f], by rw [hrb_f]; exact hx27, by rw [hrb_f], by rw [hrb_f]; exact hx29⟩
      (by rw [hrb_f]; exact hx0)
  | succ rem' =>
    have hj : j < pts.length := by omega
    rw [hrb_eq]; clear hrb_eq; sym_steps to 0x58; sym_branch hbr_end
    · exfalso
      have h1 : (ptsPtr + BitVec.ofNat 64 (4 * j)).toNat = ptsPtr.toNat + 4 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (ptsPtr + BitVec.ofNat 64 (4 * pts.length)).toNat = ptsPtr.toNat + 4 * pts.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hne_p : ptsPtr + BitVec.ofNat 64 (4 * j) ≠ ptsPtr + BitVec.ofNat 64 (4 * pts.length) := by
        intro he; have := congrArg BitVec.toNat he; omega
      simp_all
    · rw [ptsTo_ptListLeBytes_focus hj hbnd64]; sym_steps to 0x60
      refine reaches_unfocus_pt ptsPtr dq hj hbnd64 (by sep_cancel; exact Entails.rfl) ?_
      rw [ptsTo_ptListLeBytes_focus hi hbnd64]; sym_steps to 0x64; refine reaches_unfocus_pt ptsPtr dq hi hbnd64 (by sep_cancel; exact Entails.rfl) ?_
      sym_steps to 0x68
      by_cases hp : pts[i].x = pts[j].x
      · rw [congrArg GF16.value hp]; sym_steps to 0x54
        refine apply_with_regs fun rb_f hrb_f => heq rem' hj rfl hp rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f], by rw [hrb_f]; exact hx20, by rw [hrb_f]; exact hx22, by rw [hrb_f]; exact hx24,
            by rw [hrb_f]; exact hx25, by rw [hrb_f], by rw [hrb_f]; exact hx27, by rw [hrb_f], by rw [hrb_f]; exact hx29⟩
          (by rw [hrb_f]; exact hx0) (by rw [hrb_f]; rfl)
      · sym_branch hbr_eq
        · exact False.elim (hp ((trunc32_zext16_eq_iff pts[i].x pts[j].x).mp (by simpa using beq_iff_eq.mp hbr_eq)))
        · refine apply_with_regs fun rb_f hrb_f => hne rem' hj rfl hp rb_f (by rw [hrb_f]; exact hsimd) ⟨by rw [hrb_f], by rw [hrb_f]; exact hx20, by rw [hrb_f]; exact hx22, by rw [hrb_f]; exact hx24,
              by rw [hrb_f]; exact hx25, by rw [hrb_f], by rw [hrb_f]; exact hx27, by rw [hrb_f], by rw [hrb_f]; exact hx29⟩
            (by rw [hrb_f]) (by rw [hrb_f]; rfl) (by rw [hrb_f]) (by rw [hrb_f])
private theorem comp_denom_mul_from_84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs}
    {sp' coeffsPtr ptsPtr : BitVec 64} {len ptsLen i j : Nat} {denom pix pjx : GF16} {stackRem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded polyLagrangeCompAtom pl) (hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl)
    (hpmull : ctx ⊢ AtomSep.cpuPmull)
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) (hven88 : pl.veneerAt polyLagrangeCompAtom.id 0x88 = none) (hsp_align : sp'.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb0 rb)
    (hc : CompDenomRegs pl sp' coeffsPtr ptsPtr len ptsLen i rb) (hx0 : rb.x0.truncate 16 = denom.value) (hx1 : rb.x1.truncate 16 = (GF16.sub pix pjx).value) (hx19 : rb.x19 = ptsPtr + BitVec.ofNat 64 (4 * (j + 1)))
    (hcont : ∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → CompDenomRegs pl sp' coeffsPtr ptsPtr len ptsLen i rb1 →
      rb1.x0.truncate 16 = (GF16.mul denom (GF16.sub pix pjx)).value → rb1.x19 = ptsPtr + BitVec.ofNat 64 (4 * (j + 1)) →
      Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x54#64) (ctx ∗ regsOwn rb1 ∗ StackBelow sp' stackRem ∗ R) post) :
    Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x84#64) (ctx ∗ regsOwn rb ∗ StackBelow sp' stackRem ∗ R) post := by
  rcases hc with ⟨hsp, hx20, hx22, hx24, hx25, hx26, hx27, hx28, hx29⟩; have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred hpmull
  have hred_id : reduceBytesAtom.id = lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId := rfl
  have hrb_eq : rb = { rb with
      sp := sp', x19 := ptsPtr + BitVec.ofNat 64 (4 * (j + 1)), x25 := pl.atomAddr reduceBytesAtom.id } := by cases rb; simp_all
  rw [hrb_eq]; clear hrb_eq; rw [hred_id]; sym_steps to 0x88; sym_call hunred_ok; have hcs_u := ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_
  rw [hx0, hx1, show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 16 = 0#16 from rfl] at hx0_u
  rw [hx0_u]; let diff := GF16.sub pix pjx; let p := polyMul diff.value denom.value; sym_steps to 0x94; rw [lsr56_unred_eq' denom.value diff.value 0#16, lsr32_unred_eq' denom.value diff.value 0#16]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p >>> 24).truncate 8)) ?_
  sym_steps to 0x9c; refine Reaches.mono_pre drop_ro_u16_at ?_
  rw [zext64_trunc32_xor p ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)]; sym_steps to 0xa0; rw [ubfx16_x9_eq]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed (((p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  sym_steps to 0xa8; refine Reaches.mono_pre drop_ro_u16_at ?_; sym_steps to 0x54; have hsimd_u := SimdCalleeSaved.step_cs hsimd hcs_u (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _)
  refine apply_with_regs fun rb_f hrb_f => hcont rb_f (by rw [hrb_f]; exact hsimd_u) ⟨by rw [hrb_f], by rw [hrb_f]; exact hx20, by rw [hrb_f]; exact hx22, by rw [hrb_f]; exact hx24,
      by rw [hrb_f, hred_id], by rw [hrb_f]; exact hx26, by rw [hrb_f]; exact hx27, by rw [hrb_f]; exact hx28, by rw [hrb_f]; exact hx29⟩
    (by rw [hrb_f]; exact comp_mul1_reduce_eq denom diff) (by rw [hrb_f])
private theorem comp_denom_loop_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyLagrangeCompAtom pl) (hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl)
    (hpmull : ctx ⊢ AtomSep.cpuPmull)
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) (hven88 : pl.veneerAt polyLagrangeCompAtom.id 0x88 = none) (halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0)
    {rb0 : MachineRegs} {sp' coeffsPtr ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt}
    {len i stackRem : Nat} (hi : i < pts.length) (hpts_va : ptsPtr.toNat + 4 * pts.length ≤ 2 ^ 48) (hsp_align : sp'.toNat % 16 = 0) : ∀ (rem j : Nat) (denom : GF16) (rb : MachineRegs) {post : BitVec 64 → SepProp},
      j + rem = pts.length → SimdCalleeSaved rb0 rb → CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb → rb.x0.truncate 16 = denom.value → rb.x19 = ptsPtr + BitVec.ofNat 64 (4 * j) →
      (∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb1 → rb1.x0.truncate 16 = ((pts.drop j).foldl (denomStep pts[i].x) denom).value →
        Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x100#64) (ctx ∗ regsOwn rb1 ∗ StackBelow sp' stackRem ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
            ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post) → Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x54#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' stackRem ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro j denom rb post hsum hsimd hc hx0 hx19 hcont
    have hhead := comp_denom_head_step (rb0 := rb0) (rb := rb) (sp' := sp') (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pts) (denom := denom) (len := len) (i := i) (j := j) (rem := rem)
      (R := StackBelow sp' stackRem ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R)
      hcode hi hpts_va hsum hsimd hc hx0 hx19
      (fun hr0 rb1 hs1 hc1 hx0_1 => by
        subst hr0; rw [show j = pts.length by omega, List.drop_length] at hcont
        exact Reaches.mono_pre (by sep_perm) (hcont rb1 hs1 hc1 hx0_1))
      (fun rem' hj hr' hp rb1 hs1 hc1 hx0_1 hx19_1 => by
        have hih := ih rem' (by omega) (j + 1) denom rb1 (by omega) hs1 hc1 hx0_1 hx19_1 fun rb2 hs2 hc2 hx0_2 => by
          have hc' := hcont rb2 hs2 hc2; rw [List.drop_eq_getElem_cons hj, List.foldl_cons] at hc'
          simp only [denomStep, beq_iff_eq.mpr hp, ↓reduceIte] at hc'; exact hc' hx0_2
        exact Reaches.mono_pre (by sep_perm) hih)
      (fun rem' hj hr' hp rb1 hs1 hc1 hx0_1 hx19_1 hx21_1 hx23_1 => ?_)
    · exact Reaches.mono_pre (by sep_perm) hhead
    · rcases hc1 with ⟨hsp1, hx20_1, hx22_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, hx29_1⟩
      have hstor_id : storageAtom.id = rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId := rfl
      have hrb1_eq : rb1 = { rb1 with
          x21 := BitVec.zeroExtend 64 pts[j].x.value, x23 := BitVec.zeroExtend 64 pts[i].x.value, x24 := pl.atomAddr storageAtom.id + 16#64,
          x27 := Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0) } := by cases rb1; simp_all
      rw [hrb1_eq]; clear hrb1_eq
      conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
      rw [hstor_id] at halign4 ⊢; sym_steps to 0x84; rw [← hstor_id]; refine apply_with_regs fun rb_m hrb_m => ?_
      have hm := comp_denom_mul_from_84 (rb0 := rb0) (rb := rb_m) (sp' := sp') (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (len := len) (ptsLen := pts.length) (i := i) (j := j)
        (denom := denom) (pix := pts[i].x) (pjx := pts[j].x) (stackRem := stackRem)
        (R := ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R)
        hcode hcode_unred hpmull hroRed hven88 hsp_align (by rw [hrb_m]; exact hs1)
        ⟨by rw [hrb_m]; exact hsp1, by rw [hrb_m]; exact hx20_1, by rw [hrb_m]; exact hx22_1, by rw [hrb_m, hstor_id], by rw [hrb_m]; exact hx25_1, by rw [hrb_m]; exact hx26_1,
          by rw [hrb_m, hstor_id], by rw [hrb_m]; exact hx28_1, by rw [hrb_m]; exact hx29_1⟩
        (by rw [hrb_m, hx0_1]; exact hx0) (by rw [hrb_m]; exact trunc16_eor_zext16_sub pts[i].x pts[j].x) (by rw [hrb_m]; exact hx19_1)
        (fun rb2 hs2 hc2 hx0_2 hx19_2 => ih rem' (by omega) (j + 1) (GF16.mul denom (GF16.sub pts[i].x pts[j].x)) rb2 (by omega) hs2 hc2 hx0_2 hx19_2 fun rb3 hs3 hc3 hx0_3 => by
              have hc' := hcont rb3 hs3 hc3; rw [List.drop_eq_getElem_cons hj, List.foldl_cons] at hc'
              dsimp only [denomStep] at hc'; rw [beq_false_of_ne hp] at hc'; exact hc' hx0_3)
      dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hm ⊢; exact Reaches.mono_pre (by sep_perm) hm
private theorem comp_denom_loop_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx] (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapStackNeed : Nat} {hwcapInv : SepProp} (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    {rb0 : MachineRegs} {sp' coeffsPtr ptsPtr : BitVec 64} {dq : Dfrac} {pts : List Pt} {len i stackRem : Nat} (hi : i < pts.length) (hcap : 128 + hwcapStackNeed ≤ stackRem)
    (hpts_va : ptsPtr.toNat + 4 * pts.length ≤ 2 ^ 48) (hsp_align : sp'.toNat % 16 = 0) : ∀ (rem j : Nat) (denom : GF16) (rb : MachineRegs) {post : BitVec 64 → SepProp},
      j + rem = pts.length → SimdCalleeSaved rb0 rb → CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb → rb.x0.truncate 16 = denom.value → rb.x19 = ptsPtr + BitVec.ofNat 64 (4 * j) →
      (∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → CompDenomRegs pl sp' coeffsPtr ptsPtr len pts.length i rb1 → rb1.x0.truncate 16 = ((pts.drop j).foldl (denomStep pts[i].x) denom).value →
        Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x100#64) (ctx ∗ regsOwn rb1 ∗ StackBelow sp' stackRem ∗ ptsToUninit sp' 32 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) post) → Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x54#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' stackRem ∗ ptsToUninit sp' 32 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrWritableInit pl ∗ hwcapInv ∗ R) post := by
  rcases unpack_interp_ctx hctx with ⟨_, hcode, _, _, _, _, _, _, _, hcode_unred, hroRed, hroPanic⟩
  have hroVtab : ctx ⊢ RODataAtomLoaded forceVtableAtom pl := Entails.trans hcpu.code_cpu (by unfold CpuCheck.SpqrCpuCodeCtx; sep_cancel)
  have hven88 := hpl.ven_comp 0x88 (by simp); have hvene0 := hpl.ven_comp 0xe0 (by simp)
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro j denom rb post hsum hsimd hc hx0 hx19 hcont
    have hhead := comp_denom_head_step (rb0 := rb0) (rb := rb) (sp' := sp') (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pts) (denom := denom) (len := len) (i := i) (j := j) (rem := rem)
      (R := StackBelow sp' stackRem ∗ ptsToUninit sp' 32 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrWritableInit pl ∗ hwcapInv ∗ R)
      hcode hi hpts_va hsum hsimd hc hx0 hx19
      (fun hr0 rb1 hs1 hc1 hx0_1 => by
        subst hr0; rw [show j = pts.length by omega, List.drop_length] at hcont; sep_rw [spqrOnceStorageInv_of_init pl]
        exact Reaches.mono_pre (by sep_perm) (hcont rb1 hs1 hc1 hx0_1))
      (fun rem' hj hr' hp rb1 hs1 hc1 hx0_1 hx19_1 => by
        have hih := ih rem' (by omega) (j + 1) denom rb1 (by omega) hs1 hc1 hx0_1 hx19_1 fun rb2 hs2 hc2 hx0_2 => by
          have hc' := hcont rb2 hs2 hc2; rw [List.drop_eq_getElem_cons hj, List.foldl_cons] at hc'
          simp only [denomStep, beq_iff_eq.mpr hp, ↓reduceIte] at hc'; exact hc' hx0_2
        exact Reaches.mono_pre (by sep_perm) hih)
      (fun rem' hj hr' hp rb1 hs1 hc1 hx0_1 hx19_1 hx21_1 hx23_1 => ?_)
    · exact Reaches.mono_pre (by sep_perm) hhead
    · rcases hc1 with ⟨hsp1, hx20_1, hx22_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, hx29_1⟩
      refine reaches_unpack_init pl hpl.gf16.storage_align (by sep_cancel; exact Entails.rfl) fun halign hbnd_st => ?_
      have halign4 := storage_add16_align4 halign hbnd_st; have hstor_id : storageAtom.id = rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId := rfl
      have hsp32_s : ptsToUninit sp' 32 = (ptsToUninit sp' 12 ∗ ptsToUninit (sp' + 12#64) 4 ∗ ptsToUninit (sp' + 16#64) 8 ∗ ptsToUninit (sp' + 24#64) 8) := by
        rw [show (32 : Nat) = 12 + (4 + (8 + 8)) by decide, ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          show (sp' + BitVec.ofNat 64 12) + BitVec.ofNat 64 4 = sp' + 16#64 by rw [BitVec.add_assoc]; rfl, show (sp' + 16#64) + BitVec.ofNat 64 8 = sp' + 24#64 by rw [BitVec.add_assoc]; rfl]
      have hrb1_eq : rb1 = { rb1 with
          sp := sp', x0 := rb.x0, x21 := BitVec.zeroExtend 64 pts[j].x.value, x23 := BitVec.zeroExtend 64 pts[i].x.value, x24 := pl.atomAddr storageAtom.id + 16#64,
          x27 := Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0), x29 := sp' + 32#64 } := by cases rb1; simp_all
      rw [hsp32_s, hrb1_eq]; clear hrb1_eq
      conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE]
      rw [hstor_id] at halign4 ⊢; sym_steps to 0xe0
      rw [resolveTarget_atom_8]
      rw [show (sp' + 32#64) - 8#64 = sp' + 24#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      rw [show (pl.atomAddr rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64 by rw [hstor_id, BitVec.add_assoc]; rfl]
      rw [← hstor_id]
      have honce := spqr_once_call_unpacked_sym_ok (sp' + 24#64) (sp' + 16#64) lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu
      have hpure_once : pl.atomAddr storageAtom.id + 16#64 = pl.atomAddr storageAtom.id + 16#64 ∧ sp' + 24#64 = sp' + 24#64 ∧
          pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_0AtomId = pl.atomAddr forceVtableAtom.id ∧
          (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 := ⟨rfl, rfl, rfl, halign, hbnd_st⟩
      conv => arg 3; simp only [show (3#32 : BitVec 32) = VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE from rfl]
      sym_call honce; have hcs_o := ‹CalleeSavedPreserved _ _›; rw [spqrCpuStorageReadyAt_hw pl]; refine reaches_unpack_ready pl (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
      conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
      rw [hstor_id]; sym_steps to 0x84; rw [← hstor_id]
      refine reclaim_sp32_once (A := ctx) (B := regsOwn _) (by dsimp only [ptsToU64]; sep_cancel; exact Entails.rfl) rfl (apply_with_regs fun rb_m hrb_m => ?_)
      have hsimd_o := SimdCalleeSaved.step_cs (rb4 := rb_m) hs1 hcs_o (SimdCalleeSaved.refl _) (by rw [hrb_m]; exact SimdCalleeSaved.refl _)
      have hx0_ldr : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)).truncate 16 = denom.value := by
        rw [← hx0]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]
      have hm := comp_denom_mul_from_84 (rb0 := rb0) (rb := rb_m) (sp' := sp') (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (len := len) (ptsLen := pts.length) (i := i) (j := j)
        (denom := denom) (pix := pts[i].x) (pjx := pts[j].x) (stackRem := stackRem)
        (R := ptsToUninit sp' 32 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ R)
        hcode hcode_unred (hcpu.pmull_ok rfl) hroRed hven88 hsp_align hsimd_o
        ⟨by rw [hrb_m], by rw [hrb_m]; exact hx20_1, by rw [hrb_m]; exact hx22_1, by rw [hrb_m, hstor_id], by rw [hrb_m]; exact hx25_1, by rw [hrb_m]; exact hx26_1,
          by rw [hrb_m, hstor_id], by rw [hrb_m]; exact hx28_1, by rw [hrb_m]⟩
        (by rw [hrb_m]; exact hx0_ldr) (by rw [hrb_m]; exact trunc16_eor_zext16_sub pts[i].x pts[j].x) (by rw [hrb_m]; exact hx19_1)
        (fun rb2 hs2 hc2 hx0_2 hx19_2 => by
          have hrem_r := comp_denom_loop_ready (rb0 := rb0) (sp' := sp') (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pts) (len := len) (i := i) (stackRem := stackRem)
            (R := ptsToUninit sp' 32 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv ∗ ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
              ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗ ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ R)
            hcode hcode_unred (hcpu.pmull_ok rfl) hroRed hven88 halign4 hi hpts_va hsp_align rem' (j + 1) (GF16.mul denom (GF16.sub pts[i].x pts[j].x)) rb2 (by omega) hs2 hc2 hx0_2 hx19_2 fun rb3 hs3 hc3 hx0_3 => by
              have hc' := hcont rb3 hs3 hc3; rw [List.drop_eq_getElem_cons hj, List.foldl_cons] at hc'
              dsimp only [denomStep] at hc'; rw [beq_false_of_ne hp] at hc'
              dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
              sep_rw [Gf16Aux.ctx_dup_pmull (hcpu.pmull_ok rfl)]
              sep_rw [pack_storage_hw_ready pl halign hbnd_st]; sep_rw [spqrOnceStorageInv_of_ready pl]
              exact Reaches.mono_pre (by sep_perm) (hc' hx0_3)
          exact Reaches.mono_pre (by sep_perm) hrem_r)
      dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hm ⊢; exact Reaches.mono_pre (by sep_perm) hm
private def CompDivRegs (pl : LinkPlacement) (sp' : BitVec 64) (pix scale : GF16) (rb : MachineRegs) : Prop :=
  rb.sp = sp' ∧ rb.x19.truncate 16 = scale.value ∧ rb.x20 = BitVec.zeroExtend 64 pix.value ∧
  rb.x24 = pl.atomAddr storageAtom.id + 16#64 ∧ rb.x25 = pl.atomAddr reduceBytesAtom.id ∧
  rb.x27 = Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0) ∧ rb.x29 = sp' + 32#64
private theorem lagrangeDivLoopPure_succ (pix scale : GF16) (len j rem : Nat) (coeffs : List GF16)
    (hi : len - j < coeffs.length) (hp : len - j - 1 < coeffs.length) :
    lagrangeDivLoopPure pix scale len j (rem + 1) coeffs =
      lagrangeDivLoopPure pix scale len (j + 1) rem
        ((coeffs.set (len - j) (GF16.mul (coeffs[len - j]'hi) scale)).set (len - j - 1)
          (GF16.add (coeffs[len - j - 1]'hp) (GF16.mul (coeffs[len - j]'hi) pix))) := by
  conv_lhs => unfold lagrangeDivLoopPure; dsimp only
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hp,
      Option.getD_some, Option.getD_some]

private theorem comp_div_loop_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded polyLagrangeCompAtom pl) (hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl) (hpmull : ctx ⊢ AtomSep.cpuPmull) (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl)
    (hven180 : pl.veneerAt polyLagrangeCompAtom.id 0x180 = none) (hven210 : pl.veneerAt polyLagrangeCompAtom.id 0x210 = none) (halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0)
    {rb0 : MachineRegs} {sp' coeffsPtr : BitVec 64} {pix scale : GF16} {len stackRem : Nat} (hbnd_c : 2 * len ≤ 2 ^ 48) (hsp_align : sp'.toNat % 16 = 0) :
    ∀ (rem j : Nat) (coeffs : List GF16) (rb : MachineRegs) {post : BitVec 64 → SepProp}, 1 ≤ j → j + (rem + 1) = len → coeffs.length = len → SimdCalleeSaved rb0 rb → CompDivRegs pl sp' pix scale rb →
      rb.x21 = coeffsPtr + BitVec.ofNat 64 (2 * (rem + 1)) → rb.x22 = BitVec.ofNat 64 (rem + 1) → (∀ rb1 : MachineRegs, SimdCalleeSaved rb0 rb1 → rb1.sp = sp' → rb1.x29 = sp' + 32#64 →
        Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x290#64) (ctx ∗ regsOwn rb1 ∗ StackBelow sp' stackRem ∗ ptsTo coeffsPtr .full (gf16ListLeBytes (lagrangeDivLoopPure pix scale len j (rem + 1) coeffs)) ∗
            ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗ ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post) →
      Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x160#64) (ctx ∗ regsOwn rb ∗ StackBelow sp' stackRem ∗ ptsTo coeffsPtr .full (gf16ListLeBytes coeffs) ∗ ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗ R) post := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro j coeffs rb post hj1 hsum hlen hsimd hc hx21 hx22 hcont; rcases hc with ⟨hsp, hx19, hx20, hx24, hx25, hx27, hx29⟩; have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred hpmull
    let idx := rem + 1; have hidx_eq : len - j = idx := by omega
    have h1 : 1 ≤ idx := by omega
    have hidx : idx < coeffs.length := by omega
    let cIdx := coeffs[idx]'hidx; let cPrev := coeffs[idx - 1]'(by omega); have hstor_id : storageAtom.id = rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId := rfl
    have hred_id : reduceBytesAtom.id = lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId := rfl
    have hrb_eq : rb = { rb with
        sp := sp', x20 := BitVec.zeroExtend 64 pix.value, x21 := coeffsPtr + BitVec.ofNat 64 (2 * idx), x22 := BitVec.ofNat 64 idx, x24 := pl.atomAddr storageAtom.id + 16#64, x25 := pl.atomAddr reduceBytesAtom.id,
        x27 := Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0), x29 := sp' + 32#64 } := by clear hsimd; cases rb; simp_all [idx]
    rw [ptsTo_gf16ListLeBytes_focus_pair h1 hidx (by omega), hrb_eq]; clear hrb_eq
    conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
    rw [hstor_id] at halign4 ⊢; rw [hred_id]; sym_steps to 0x180; sym_call hunred_ok; have hcs_u1 := ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun ⟨hx0_u1, _⟩ => ?_
    have hx0_zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 16 = 0#16 := rfl
    rw [trunc16_zext16, trunc16_mov_w, hx0_zero] at hx0_u1; rw [hx0_u1]; let p1 := polyMul pix.value cIdx.value
    sym_steps to 0x18c; rw [lsr56_unred_eq' cIdx.value pix.value 0#16, lsr32_unred_eq' cIdx.value pix.value 0#16]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p1 >>> 24).truncate 8)) ?_
    sym_steps to 0x194; refine Reaches.mono_pre drop_ro_u16_at ?_
    rw [zext64_trunc32_xor p1 ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)]; sym_steps to 0x198; rw [ubfx16_x9_eq]
    refine Reaches.mono_pre (dup_roData_reduceBytes hroRed (((p1 ^^^ ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
    sym_steps to 0x1a0; refine Reaches.mono_pre drop_ro_u16_at ?_; sym_steps to 0x210; sym_call hunred_ok; have hcs_u2 := ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun ⟨hx0_u2, _⟩ => ?_
    rw [trunc16_zext16, trunc16_mov_reg, hx19, hx0_zero] at hx0_u2; rw [hx0_u2]; let p2 := polyMul scale.value cIdx.value
    sym_steps to 0x21c; rw [lsr56_unred_eq' cIdx.value scale.value 0#16, lsr32_unred_eq' cIdx.value scale.value 0#16]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p2 >>> 24).truncate 8)) ?_
    sym_steps to 0x224; refine Reaches.mono_pre drop_ro_u16_at ?_
    rw [zext64_trunc32_xor p2 ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)]; sym_steps to 0x228; rw [ubfx16_x9_eq]
    refine Reaches.mono_pre (dup_roData_reduceBytes hroRed (((p2 ^^^ ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
    sym_steps to 0x230; refine Reaches.mono_pre drop_ro_u16_at ?_
    have hpre_dec : BitVec.ofNat 64 (2 * (idx - 1)) = BitVec.ofNat 64 (2 * idx + 18446744073709551614) := by
      rw [show 2 * idx + 18446744073709551614 = 2 * (idx - 1) + (2 + 18446744073709551614) by omega, BitVec.ofNat_add, show BitVec.ofNat 64 (2 + 18446744073709551614) = 0#64 by decide, BitVec.add_zero]
    have hx22_dec : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
      rw [show BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 by rw [← BitVec.ofNat_add], BitVec.add_sub_cancel]
    sym_steps to 0x234; rw [hpre_dec]; sym_steps to 0x238; rw [comp_mul1_reduce_eq cIdx scale]; sym_steps to 0x244
    dsimp only [cPrev, cIdx, p1]; rw [← hpre_dec, trunc16_eor_cprev_eq (coeffs[idx - 1]'(by omega)) (GF16.mul (coeffs[idx]'hidx) pix) (comp_mul1_reduce_eq (coeffs[idx]'hidx) pix), hx22_dec, ← hstor_id, ← hred_id]
    have hunf := ptsTo_gf16ListLeBytes_unfocus_set2 (base := coeffsPtr) (coeffs := coeffs) (idx := idx) (GF16.add cPrev (GF16.mul cIdx pix)) (GF16.mul cIdx scale) h1 hidx (by omega)
    have hsimd_u := SimdCalleeSaved.step_cs (SimdCalleeSaved.step_cs hsimd hcs_u1 (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _)) hcs_u2 (SimdCalleeSaved.refl _) (SimdCalleeSaved.refl _)
    dsimp only [idx, cPrev, cIdx] at hunf hidx_eq hidx ⊢; cases rem with
    | zero =>
      sym_steps to 0x290; refine apply_with_regs fun rb_f hrb_f => ?_
      have hc' := hcont rb_f (by rw [hrb_f]; exact hsimd_u) (by rw [hrb_f]) (by rw [hrb_f])
      rw [lagrangeDivLoopPure_succ pix scale len j 0 coeffs (by omega) (by omega)] at hc'
      simp only [lagrangeDivLoopPure, hidx_eq] at hc'
      dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hc' ⊢; refine Reaches.mono_pre ?_ hc'; rw [← hunf]; sep_perm
    | succ rem' =>
      sym_branch hbr_bne
      · let coeffs' := (coeffs.set (rem' + 1 + 1) (GF16.mul (coeffs[rem' + 1 + 1]'hidx) scale)).set ((rem' + 1 + 1) - 1) (GF16.add (coeffs[(rem' + 1 + 1) - 1]'(by omega)) (GF16.mul (coeffs[rem' + 1 + 1]'hidx) pix))
        refine apply_with_regs fun rb_f hrb_f => ?_
        have hih := ih rem' (Nat.lt_succ_self _) (j + 1) coeffs' rb_f (by omega) (by omega) (by simp [coeffs', hlen]) (by rw [hrb_f]; exact hsimd_u)
          ⟨by rw [hrb_f], by rw [hrb_f]; exact hx19, by rw [hrb_f], by rw [hrb_f], by rw [hrb_f], by rw [hrb_f], by rw [hrb_f]⟩
          (by rw [hrb_f]; rfl) (by rw [hrb_f]) fun rb2 hs2 hsp2 hx29_2 => by
            have hc' := hcont rb2 hs2 hsp2 hx29_2
            rw [lagrangeDivLoopPure_succ pix scale len j (rem' + 1) coeffs (by omega) (by omega)] at hc'
            simp only [hidx_eq] at hc'
            exact hc'
        dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hih ⊢; refine Reaches.mono_pre ?_ hih; rw [← hunf]; sep_perm
      · exfalso
        have hne_bv : BitVec.ofNat 64 (rem' + 2) ≠ 1#64 := by
          intro hbv; have ht := congrArg BitVec.toNat hbv; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change rem' + 2 = 1 at ht; omega
        simp_all
set_option maxHeartbeats 400000 in
private theorem comp_common_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i subCap : Nat) (storPre storMid extraPost : SepProp) {rb0 : MachineRegs} (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = coeffsPtr) (hx1 : rb0.x1 = BitVec.ofNat 64 self.coefficients.length) (hx2 : rb0.x2 = ptsPtr) (hx3 : rb0.x3 = BitVec.ofNat 64 pts.length) (hx4 : rb0.x4 = BitVec.ofNat 64 i) (hi : i < pts.length)
    (hmid : ∀ {post : BitVec 64 → SepProp} (frameR : SepProp) (rb1 : MachineRegs),
      let sp' := rb0.sp - 128#64; ptsPtr.toNat + 4 * pts.length ≤ 2 ^ 48 → sp'.toNat % 16 = 0 → SimdCalleeSaved rb0 rb1 → CompDenomRegs pl sp' coeffsPtr ptsPtr self.coefficients.length pts.length i rb1 →
      rb1.x0.truncate 16 = GF16.ONE.value → rb1.x19 = ptsPtr → (∀ rb2 : MachineRegs, SimdCalleeSaved rb0 rb2 → CompDenomRegs pl sp' coeffsPtr ptsPtr self.coefficients.length pts.length i rb2 →
        rb2.x0.truncate 16 = (Poly.lagrangeDenominator pts[i].x pts).value → Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x100#64)
          (ctx ∗ regsOwn rb2 ∗ StackBelow sp' subCap ∗ ptsToUninit sp' 32 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ storMid ∗ frameR) post) → Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x54#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp' subCap ∗ ptsToUninit sp' 32 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ storPre ∗ frameR) post) (hdiv : ∀ {post : BitVec 64 → SepProp} (frameR : SepProp) (rb_d : MachineRegs),
      let sp' := rb0.sp - 128#64; let denom := Poly.lagrangeDenominator pts[i].x pts; sp'.toNat % 16 = 0 → SimdCalleeSaved rb0 rb_d →
      CompDenomRegs pl sp' coeffsPtr ptsPtr self.coefficients.length pts.length i { rb_d with x28 := ptsPtr + BitVec.ofNat 64 (4 * pts.length) } →
      rb_d.x0 = sp' + 16#64 → rb_d.x1 = sp' + 24#64 → (∀ rb3 : MachineRegs, SimdCalleeSaved rb0 rb3 →
        CompDenomRegs pl sp' coeffsPtr ptsPtr self.coefficients.length pts.length i { rb3 with x28 := ptsPtr + BitVec.ofNat 64 (4 * pts.length) } →
        rb3.x0.truncate 16 = (GF16.div pts[i].y denom).value → Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x11c#64)
          (ctx ∗ regsOwn rb3 ∗ StackBelow sp' subCap ∗ ptsToU16 (sp' + 16#64) .full pts[i].y.value ∗ ptsToU16 (sp' + 24#64) .full denom.value ∗ SpqrCpuStorageHwReady pl ∗ extraPost ∗ frameR) post) →
      Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id + 0x118#64) (ctx ∗ regsOwn rb_d ∗ StackBelow sp' subCap ∗ ptsToU16 (sp' + 16#64) .full pts[i].y.value ∗
          ptsToU16 (sp' + 24#64) .full denom.value ∗ storMid ∗ frameR) post) : Reaches onExit (pl.atomAddr polyLagrangeCompAtom.id) (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (128 + subCap) ∗
        ptsTo coeffsPtr .full (gf16ListLeBytes self.coefficients) ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ storPre) (fun pc => ⌜pc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (128 + subCap) ∗ (ptsTo coeffsPtr .full (gf16ListLeBytes (polyLagrangeCompVal self pts i).coefficients) ∗
          ptsTo ptsPtr dq (ptListLeBytes pts) ∗ SpqrCpuStorageHwReady pl ∗ extraPost)) := by
  rcases unpack_interp_ctx hctx with ⟨_, hcode, _, _, _, _, _, _, _, hcode_unred, hroRed, hroPanic⟩; have hven180 := hpl.ven_comp 0x180 (by simp); have hven210 := hpl.ven_comp 0x210 (by simp)
  refine reaches_coeffs_va4 fun hc_va => reaches_pts_va5 fun hpts_va => ?_
  have hbnd_c : 2 * self.coefficients.length ≤ 2 ^ 48 := by dsimp [USER_VA_LIMIT] at hc_va; exact hc_va
  have hbnd_pts : ptsPtr.toNat + 4 * pts.length ≤ 2 ^ 48 := hpts_va (by omega); let sp' := rb0.sp - 128#64; let len := self.coefficients.length
  have hsp_align : sp'.toNat % 16 = 0 := by
    dsimp only [sp']; rw [BitVec.toNat_sub]; change ((2 ^ 64 - 128 + rb0.sp.toNat) % 2 ^ 64) % 16 = 0; omega
  rw [show regsOwn rb0 = regsOwn { rb0 with
      x0 := coeffsPtr, x1 := BitVec.ofNat 64 len, x2 := ptsPtr, x3 := BitVec.ofNat 64 pts.length, x4 := BitVec.ofNat 64 i } by
    congr 1; dsimp only [len] at hx1 ⊢; cases rb0; dsimp at hx0 hx1 hx2 hx3 hx4; subst hx0 hx1 hx2 hx3 hx4; rfl]
  sym_stack_alloc 128; sym_steps to 0x24; sym_branch hbr_oob
  · exfalso
    have hlt : (BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 pts.length).toNat := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hi
    simp only [decide_eq_true_eq, BitVec.le_def] at hbr_oob; omega
  · sym_steps to 0x54
    rw [lsl2_ofNat_eq (by omega), lsl2_ofNat_eq (by omega), resolveTarget_atom_16, show 128 + subCap - 128 = subCap by omega]; refine apply_with_regs fun rb1 hrb1 => ?_
    refine Reaches.mono_pre ?himp1 (hmid ?frameR1 rb1 hbnd_pts hsp_align (by rw [hrb1]; exact SimdCalleeSaved.refl _) ⟨by rw [hrb1], by rw [hrb1], by rw [hrb1], by rw [hrb1]; rfl, by rw [hrb1]; rfl,
        by rw [hrb1], by rw [hrb1, resolveTarget_atom_0]; rfl, by rw [hrb1], by rw [hrb1]⟩
      (by rw [hrb1]; rfl) (by rw [hrb1]) ?hcont1)
    case himp1 => sep_cancel; exact Entails.rfl
    case hcont1 =>
      intro rb2 hsimd2 hc2 hx0_2; rcases hc2 with ⟨hsp2, hx20_2, hx22_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2, hx29_2⟩
      let denom := Poly.lagrangeDenominator pts[i].x pts
      have hsp32_d : ptsToUninit sp' 32 = (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 16#64) 2 ∗ ptsToUninit (sp' + 18#64) 6 ∗ ptsToUninit (sp' + 24#64) 2 ∗ ptsToUninit (sp' + 26#64) 6) := by
        rw [show (32 : Nat) = 16 + (2 + (6 + (2 + 6))) by decide, ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          show (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 2 = sp' + 18#64 by rw [BitVec.add_assoc]; rfl, show (sp' + 18#64) + BitVec.ofNat 64 6 = sp' + 24#64 by rw [BitVec.add_assoc]; rfl,
          show (sp' + 24#64) + BitVec.ofNat 64 2 = sp' + 26#64 by rw [BitVec.add_assoc]; rfl]
      have hrb2_eq : rb2 = { rb2 with sp := sp', x26 := ptsPtr + BitVec.ofNat 64 (4 * i), x29 := sp' + 32#64 } := by
        cases rb2; dsimp [sp'] at hsp2 hx26_2 hx29_2 ⊢; subst hsp2 hx26_2 hx29_2; rfl
      have hy_addr : (ptsPtr + BitVec.ofNat 64 (4 * i)) + 2#64 = ptsPtr + BitVec.ofNat 64 (4 * i + 2) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      (conv => arg 3; rw [hsp32_d, ptsTo_ptListLeBytes_focus hi (by omega), hy_addr]); rw [hrb2_eq]; clear hrb2_eq; sym_steps to 0x104
      (conv => arg 3; rw [← hy_addr]); refine reaches_unfocus_pt ptsPtr dq hi (by omega) (by sep_cancel; exact Entails.rfl) ?_
      sym_steps to 0x118; rw [hx0_2, trunc16_zext16]; refine apply_with_regs fun rb_d hrb_d => ?_
      refine Reaches.mono_pre ?himp2 (hdiv ?frameR2 rb_d hsp_align (by rw [hrb_d]; exact hsimd2) ⟨by rw [hrb_d], by rw [hrb_d]; exact hx20_2, by rw [hrb_d]; exact hx22_2, by rw [hrb_d]; exact hx24_2, by rw [hrb_d]; exact hx25_2, by rw [hrb_d],
          by rw [hrb_d]; exact hx27_2, rfl, by rw [hrb_d]⟩ (by rw [hrb_d]) (by rw [hrb_d]; dsimp; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) ?hcont2)
      case himp2 => dsimp only [ptsToU16]; sep_cancel; exact Entails.rfl
      case hcont2 =>
        clear hrb1 hrb_d; intro rb3 hsimd3 hc3 hx0_3; rcases hc3 with ⟨hsp3, hx20_3, hx22_3, hx24_3, hx25_3, hx26_3, hx27_3, _, hx29_3⟩
        have hrb3_eq : rb3 = { rb3 with
            sp := sp', x20 := coeffsPtr, x22 := BitVec.ofNat 64 len, x24 := pl.atomAddr storageAtom.id + 16#64, x25 := pl.atomAddr reduceBytesAtom.id, x26 := ptsPtr + BitVec.ofNat 64 (4 * i),
            x27 := Arm64.Obj.pageOf (pl.resolveTarget (.atom storageAtom.id 0) 0), x29 := sp' + 32#64 } := by
          cases rb3; dsimp [sp', len] at hsp3 hx20_3 hx22_3 hx24_3 hx25_3 hx26_3 hx27_3 hx29_3 ⊢
          subst hsp3 hx20_3 hx22_3 hx24_3 hx25_3 hx26_3 hx27_3 hx29_3; rfl
        rw [hrb3_eq]; clear hrb3_eq; sym_steps to 0x120
        by_cases hle : len ≤ 1
        · sym_branch hbr_lo
          · rcases hsimd3 with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
            rw [show (polyLagrangeCompVal self pts i).coefficients = self.coefficients by dsimp only [polyLagrangeCompVal]; simp only [show self.coefficients.length ≤ 1 from hle, ↓reduceIte]]
            dsimp only [sp', ptsToU16]; sym_steps to 0x2ac; sym_stack_free; sym_ret
          · exfalso; have hlt2 : (BitVec.ofNat 64 len).toNat < (2#64 : BitVec 64).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change len < 2; omega
            simp only [decide_eq_false_iff_not, BitVec.lt_def] at hbr_lo; omega
        · sym_branch hbr_lo
          · exfalso; have hge2 : ¬ ((BitVec.ofNat 64 len).toNat < (2#64 : BitVec 64).toNat) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change ¬ (len < 2); omega
            simp only [decide_eq_true_eq, BitVec.lt_def] at hbr_lo; omega
          · (conv => arg 3; rw [ptsTo_ptListLeBytes_focus hi (by omega)]); sym_steps to 0x12c
            refine reaches_unfocus_pt ptsPtr dq hi (by omega) (by sep_cancel; exact Entails.rfl) ?_
            sym_steps to 0x160
            rw [lsl1_ofNat_eq (by omega), show BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) by
                rw [show BitVec.ofNat 64 len = BitVec.ofNat 64 (len - 1) + 1#64 by rw [← BitVec.ofNat_add]; congr 1; omega, BitVec.add_sub_cancel],
              show (coeffsPtr + BitVec.ofNat 64 (2 * len)) - 2#64 = coeffsPtr + BitVec.ofNat 64 (2 * (len - 1)) by
                rw [show 2 * len = 2 * (len - 1) + 2 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]]
            refine apply_with_regs fun rb4 hrb4 => PolyInterpPrep.reaches_unpack_ready_ctx pl (ctx := ctx) (by sep_cancel; exact Entails.rfl) fun halign hbnd_st => ?_
            let ctx' : SepProp := ctx ∗ AtomSep.cpuPmull
            have hcode' : ctx' ⊢ CodeAtomLoaded polyLagrangeCompAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hcode
            have hcode_unred' : ctx' ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hcode_unred
            have hroRed' : ctx' ⊢ RODataAtomLoaded reduceBytesAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hroRed
            have hpmull' : ctx' ⊢ AtomSep.cpuPmull := AtomSep.sepConj_elim_right _ _
            let scale := GF16.div pts[i].y denom
            refine Reaches.mono_pre ?himp3 (comp_div_loop_ready (ctx := ctx') (rb0 := rb0) (sp' := sp') (coeffsPtr := coeffsPtr) (pix := pts[i].x) (scale := scale) (len := len) (stackRem := subCap) (R := ?frameR3)
              hcode' hcode_unred' hpmull' hroRed' hven180 hven210 (storage_add16_align4 halign hbnd_st)
              hbnd_c hsp_align (len - 2) 1 self.coefficients rb4 (Nat.le_refl _) (by dsimp [len] at hle ⊢; omega) rfl (by rw [hrb4]; exact hsimd3)
              ⟨by rw [hrb4], by rw [hrb4, trunc16_mov_reg]; exact hx0_3, by rw [hrb4], by rw [hrb4], by rw [hrb4], by rw [hrb4], by rw [hrb4]⟩
              (by rw [hrb4]; dsimp only; congr 2; dsimp [len] at hle ⊢; omega) (by rw [hrb4]; dsimp only; congr 1; dsimp [len] at hle ⊢; omega) ?hcont3)
            case himp3 => dsimp only [ctx', VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]; sep_cancel; exact Entails.rfl
            case hcont3 =>
              clear hrb4; intro rb5 hsimd5 hsp5 hx29_5; rcases hsimd5 with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
              have hrb5 : rb5 = { rb5 with sp := rb0.sp - 128#64, x29 := (rb0.sp - 128#64) + 32#64 } := by
                cases rb5; dsimp [sp'] at hsp5 hx29_5 ⊢; subst hsp5 hx29_5; rfl
              rw [hrb5]; clear hrb5
              rw [show lagrangeDivLoopPure pts[i].x scale len 1 (len - 2 + 1) self.coefficients = (polyLagrangeCompVal self pts i).coefficients by
                rw [show len - 2 + 1 = len - 1 by dsimp [len] at hle ⊢; omega]
                dsimp only [polyLagrangeCompVal, len, scale, denom]
                simp only [show ¬ self.coefficients.length ≤ 1 from hle, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]]
              dsimp only [sp', ptsToU16, VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]; clear hcode; have hcode := hcode'
              sym_steps to 0x2ac; sym_stack_free
              sep_rw [Gf16Aux.ctx_dup_pmull hpmull']; sep_rw [pack_storage_hw_ready pl halign hbnd_st]; sym_ret
theorem poly_lagrange_comp_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i : Nat) : AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
      (polyLagrangeCompReadySpec pl coeffsPtr ptsPtr dq self pts i) := by
  rcases unpack_interp_ctx hctx with ⟨_, hcode, _, _, _, _, _, _, hgf16, hcode_unred, hroRed, _⟩; have hven88 := hpl.ven_comp 0x88 (by simp); have hven118 := hpl.ven_comp 0x118 (by simp)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [polyLagrangeCompReadySpec]; refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hi⟩ => ?_
  refine Reaches.mono_post (abi_post_mono (by omega) (by sep_perm)) (comp_common_run hpl hctx coeffsPtr ptsPtr dq self pts i 112
      (SpqrCpuStorageHwReady pl) (SpqrCpuStorageHwReady pl) emp hsp0 hx0 hx1 hx2 hx3 hx4 hi (fun frameR rb1 hbnd_pts hsp_align hs1 hc1 hx0_1 hx19_1 hcont => ?_)
      (fun frameR rb_d hsp_align hs_d hc_d hx0_d hx1_d hcont => ?_))
  · refine PolyInterpPrep.reaches_unpack_ready_ctx pl (ctx := ctx) (by sep_cancel; exact Entails.rfl) fun halign hbnd_st => ?_
    let ctx' : SepProp := ctx ∗ AtomSep.cpuPmull
    have hcode' : ctx' ⊢ CodeAtomLoaded polyLagrangeCompAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hcode
    have hcode_unred' : ctx' ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hcode_unred
    have hroRed' : ctx' ⊢ RODataAtomLoaded reduceBytesAtom pl := Entails.trans (AtomSep.sepConj_elim_left _ _) hroRed
    have hpmull' : ctx' ⊢ AtomSep.cpuPmull := AtomSep.sepConj_elim_right _ _
    have hloop := comp_denom_loop_ready (ctx := ctx') (rb0 := rb0) (sp' := rb0.sp - 128#64) (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pts) (len := self.coefficients.length) (i := i) (stackRem := 112)
      (R := ptsToUninit (rb0.sp - 128#64) 32 ∗ ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗ frameR)
      hcode' hcode_unred' hpmull' hroRed' hven88 (storage_add16_align4 halign hbnd_st)
      hi hbnd_pts hsp_align pts.length 0 GF16.ONE rb1 (Nat.zero_add _) hs1 hc1 hx0_1
      (by rw [hx19_1]; simp) (fun rb2 hs2 hc2 hx0_2 => by
        dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
        sep_rw [Gf16Aux.ctx_dup_pmull hpmull']
        sep_rw [pack_storage_hw_ready pl halign hbnd_st]
        exact Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢ ctx' ∗ _) (Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_elim_left _ _)) (by sep_perm))) (hcont rb2 hs2 hc2 hx0_2))
    exact Reaches.mono_pre (by dsimp only [ctx']; sep_perm) hloop
  · rcases hc_d with ⟨hsp_d, hx20_d, hx22_d, hx24_d, hx25_d, hx26_d, hx27_d, _, hx29_d⟩
    have hdiv := gf16_div_impl_ready_atom_ok (onExit := onExit) ((rb0.sp - 128#64) + 16#64) ((rb0.sp - 128#64) + 24#64) .full .full pts[i].y (Poly.lagrangeDenominator pts[i].x pts) hpl.gf16 hgf16
    have hrb_d : rb_d = { rb_d with sp := rb0.sp - 128#64 } := by clear hs_d; cases rb_d; simp_all
    rw [hrb_d] at hx0_d hx1_d ⊢; sym_call hdiv; have hcs := ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun hx0_r => apply_with_regs fun rb3 hrb3 => ?_
    have hs3 := SimdCalleeSaved.step_cs (rb4 := rb3) hs_d hcs (SimdCalleeSaved.refl _) (by rw [hrb3]; exact SimdCalleeSaved.refl _)
    exact Reaches.mono_pre (by sep_perm) (hcont rb3 hs3 ⟨by rw [hrb3], by rw [hrb3]; exact hx20_d, by rw [hrb3]; exact hx22_d, by rw [hrb3]; exact hx24_d,
        by rw [hrb3]; exact hx25_d, by rw [hrb3]; exact hx26_d, by rw [hrb3]; exact hx27_d, rfl, by rw [hrb3]; exact hx29_d⟩ (by rw [hrb3]; exact hx0_r))
theorem poly_lagrange_comp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hpl : SpqrPolyInterpPlacement pl) (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) : AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
      (polyLagrangeCompOnceInvSpec pl coeffsPtr ptsPtr dq self pts i lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  have hready := poly_lagrange_comp_ready_atom_ok (onExit := onExit) hpl hctx coeffsPtr ptsPtr dq self pts i; rcases unpack_interp_ctx hctx with ⟨_, hcode, _, _, _, _, _, _, hgf16, _, _, _⟩
  have hven118 := hpl.ven_comp 0x118 (by simp); apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [polyLagrangeCompOnceInvSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hi⟩ =>
    reaches_unpack_once pl (ctx := ctx) (regs := regsOwn rb0) (by sep_cancel; exact Entails.rfl) ?_ ?_
  · refine Reaches.mono_pre (by rw [show 304 + hwcapStackNeed = 128 + (176 + hwcapStackNeed) by omega]; sep_perm)
      (Reaches.mono_post (abi_post_mono (by omega) (by sep_perm)) (comp_common_run hpl hctx coeffsPtr ptsPtr dq self pts i (176 + hwcapStackNeed)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrWritableInit pl ∗ hwcapInv) (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv) (ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv) hsp0 hx0 hx1 hx2 hx3 hx4 hi
        (fun frameR rb1 hbnd_pts hsp_align hs1 hc1 hx0_1 hx19_1 hcont => ?_) (fun frameR rb_d hsp_align hs_d hc_d hx0_d hx1_d hcont => ?_)))
    · have hloop := comp_denom_loop_init (rb0 := rb0) (sp' := rb0.sp - 128#64) (coeffsPtr := coeffsPtr) (ptsPtr := ptsPtr) (dq := dq) (pts := pts) (len := self.coefficients.length) (i := i)
        (stackRem := 176 + hwcapStackNeed) (R := frameR)
        hpl hctx hcpu hi (by omega) hbnd_pts hsp_align pts.length 0 GF16.ONE rb1 (Nat.zero_add _) hs1 hc1 hx0_1
        (by rw [hx19_1]; simp) (fun rb2 hs2 hc2 hx0_2 => Reaches.mono_pre (by sep_perm) (hcont rb2 hs2 hc2 hx0_2))
      exact Reaches.mono_pre (by sep_perm) hloop
    · rcases hc_d with ⟨hsp_d, hx20_d, hx22_d, hx24_d, hx25_d, hx26_d, hx27_d, _, hx29_d⟩
      have hdiv := gf16_div_impl_atom_ok ((rb0.sp - 128#64) + 16#64) ((rb0.sp - 128#64) + 24#64)
        .full .full pts[i].y (Poly.lagrangeDenominator pts[i].x pts) lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl.gf16 hgf16 hcpu
      have hrb_d : rb_d = { rb_d with sp := rb0.sp - 128#64 } := by clear hs_d; cases rb_d; simp_all
      rw [hrb_d] at hx0_d hx1_d ⊢; sym_call hdiv; have hcs := ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun hx0_r => apply_with_regs fun rb3 hrb3 => ?_
      have hs3 := SimdCalleeSaved.step_cs (rb4 := rb3) hs_d hcs (SimdCalleeSaved.refl _) (by rw [hrb3]; exact SimdCalleeSaved.refl _)
      exact Reaches.mono_pre (by sep_perm) (hcont rb3 hs3 ⟨by rw [hrb3], by rw [hrb3]; exact hx20_d, by rw [hrb3]; exact hx22_d, by rw [hrb3]; exact hx24_d,
          by rw [hrb3]; exact hx25_d, by rw [hrb3]; exact hx26_d, by rw [hrb3]; exact hx27_d, rfl, by rw [hrb3]; exact hx29_d⟩ (by rw [hrb3]; exact hx0_r))
  · apply exec_abi_call_norm (R := ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv) (304 + hwcapStackNeed) hready hsp0 (by dsimp [polyLagrangeCompReadySpec]; omega)
    · dsimp only [polyLagrangeCompReadySpec]
      exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left (And.intro hx0 (And.intro hx1 (And.intro hx2 (And.intro hx3 (And.intro hx4 hi))))) Entails.rfl)) (by sep_perm)
    · intro rb' hcs; exact finish_abi_call_post rb0 rb' hcs (by dsimp only [polyLagrangeCompReadySpec]; sep_perm)

end LibsignalBinary.Proofs.Spqr.PolyInterp
