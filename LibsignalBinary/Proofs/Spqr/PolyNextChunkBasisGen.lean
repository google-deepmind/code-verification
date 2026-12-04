/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` General-`N` Basis Loop (`PolyNextChunkBasisGen`)

Proves the general-`N` Lagrange basis interpolation loop (`0x12a4 .. 0x1394`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left bupd_mono bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  stackBelow_split_bottom
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv spqrOnceStorageInv_of_ready
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom SpqrPolyExtDeps gf16ListLeBytes_cons
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepVal polyLagrangePrepVal_length lsl1_ofNat_eq
  SpqrPolyInterpCodeCtx PolyLagrangePrepRawPost
  polyLagrangePrepRawOnceInvSpec_frameX16 polyLagrangePrepRawOnceInvSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (
  polyLagrangeCompVal polyLagrangeCompVal_length
  polyLagrangeCompOnceInvSpec_frameX16 polyLagrangeCompOnceInvSpec_frameX30
  poly_lagrange_prep_raw_atom_ok poly_lagrange_comp_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  polyLagrangePtVal polyLagrangePtVal_length SpqrPolyNextChunkPlacement d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add ptsTo_u64_pair
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  polyOwn_of_exact reaches_bupd_from_2nd reaches_pull_alloc4
  X29SimdPres reaches_x29SimdPres
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30 (polySliceOwn_take_succ)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (
  completeOnes completeOnes_length
)

attribute [local simp]
  polyLagrangePrepRawOnceInvSpec_frameX16 polyLagrangePrepRawOnceInvSpec_frameX30
  polyLagrangeCompOnceInvSpec_frameX16 polyLagrangeCompOnceInvSpec_frameX30

/-! ## 1. Stack Splitting & Pure/Memory Helpers -/

/-- Lower portion `[sp' - cap .. sp' - need]` of `StackBelow sp' cap`. -/
@[expose] def LowerStack (sp' : BitVec 64) (need cap : Nat) : SepProp :=
  ⌜cap ≤ sp'.toNat⌝ ∗ ptsToUninit (sp' - BitVec.ofNat 64 cap) (cap - need)

theorem stackBelow_join_lower {sp' : BitVec 64} {need cap : Nat} (hle : need ≤ cap) :
    (StackBelow sp' need ∗ LowerStack sp' need cap) = StackBelow sp' cap :=
  (stackBelow_split_bottom hle).symm

private theorem ptsTo_u128_pair64 (addr : BitVec 64) (lo hi : BitVec 64) :
    ptsTo addr .full (leBytes128 (hi ++ lo)) =
      (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  have h128 : leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
    unfold leBytes128; rw [hlo, hhi]
  rw [h128, ptsTo_u64_pair]

private theorem ptsTo_gf16_head_tail (addr : BitVec 64) (hd : GF16) (tl : List GF16)
    (hbnd : addr.toNat + 2 * (tl.length + 1) ≤ 2 ^ 64) :
    ptsTo addr .full (gf16ListLeBytes (hd :: tl)) =
      (ptsToU16 addr .full hd.value ∗ ptsTo (addr + 2#64) .full (gf16ListLeBytes tl)) := by
  rw [gf16ListLeBytes_cons]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes16 hd.value) (bs2 := gf16ListLeBytes tl)
    (by rw [show (leBytes16 hd.value).length = 2 from rfl, gf16ListLeBytes_length]; omega)
  simpa [ptsToU16] using happ

private theorem with_prepRawPost {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (pts : List Pt)
    {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp} {post : BitVec 64 → SepProp}
    (hpre : R ⊢ PolyLagrangePrepRawPost m sretPtr pts ∗ frame)
    (hk : ∀ tmplPtr : BitVec 64,
      (sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tmplPtr ≠ 0#64 ∧
        tmplPtr.toNat % 16 = 0 ∧ tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsToU64 (sretPtr + 8#64) .full tmplPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
          m.Block tmplPtr (2 * (pts.length + 1)) ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.mono_pre (P' := PolyLagrangePrepRawPost m sretPtr pts ∗ (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre]; sep_perm) ?_
  unfold PolyLagrangePrepRawPost
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tmplPtr => ?_
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _))
    fun hpure => ?_
  have hdrop : (⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tmplPtr ≠ 0#64 ∧
      tmplPtr.toNat % 16 = 0 ∧ tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1))) ⊢
      ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) := sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk tmplPtr hpure)

private theorem bv_msb_ofNat_false {k : Nat} (hk : k < 2 ^ 63) :
    (BitVec.ofNat 64 k).msb = false := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hk]

/-! ## 2. General-`N` Basis Loop (`0x12a4 .. 0x1394`) -/

section GenBasis
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  (m : MallocngIface onExit pl)

set_option maxHeartbeats 1200000 in
/-- General-`N` basis construction loop (`0x12a4 .. 0x1394`). -/
theorem gen_basis_loop [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr onesPtr polysPtr : BitVec 64) (n : Nat)
    (rb0 : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hsp_align : sp'.toNat % 16 = 0) (_hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hp_bnd : polysPtr.toNat + 24 * n ≤ 2 ^ 64)
    (hx29_0 : rb0.x29 = sp' + 0x550#64) :
    let ones := completeOnes 0 n
    let genPolys := (List.range n).map (fun k => polyLagrangePtVal ones k)
    ∀ (rem i : Nat) (physCur slotsCur : Nat) (frameR : SepProp) (rb : MachineRegs),
      1 ≤ rem → i + rem = n →
      rem * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) ≤ physCur →
      rem * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) ≤ slotsCur →
      rb.sp = sp' →
      rb.x19 = BitVec.ofNat 64 i →
      rb.x21 = polysPtr + BitVec.ofNat 64 (24 * i) →
      rb.x22 = BitVec.ofNat 64 n →
      rb.x24 = onesPtr →
      rb.x25 = 0x7ffffffffffffffe#64 →
      rb.x26 = BitVec.ofNat 64 (4 * n) →
      rb.x27 = 24#64 → rb.x28 = ptVecPtr →
      X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' →
        rb_out.x22 = BitVec.ofNat 64 n →
        rb_out.x24 = onesPtr →
        rb_out.x25 = 0x7ffffffffffffffe#64 →
        rb_out.x26 = BitVec.ofNat 64 (4 * n) →
        rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1394)
          (ctx ∗ regsOwn rb_out ∗ StackBelow sp' subCap ∗
           ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
           ptsToUninit (sp' + 0x1b0#64) 8 ∗
           ptsToUninit (sp' + 0x370#64) 24 ∗
           ptsToUninit (sp' + 0x4f0#64) 24 ∗
           ptsTo onesPtr .full (ptListLeBytes ones) ∗
           PolySliceOwn m.Block polysPtr .full genPolys ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
           m.Heap (physCur - rem * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)))
                  (slotsCur - rem * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n))) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x12a4)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (sp' + 0x1b0#64) 8 ∗
         ptsToUninit (sp' + 0x370#64) 24 ∗
         ptsToUninit (sp' + 0x4f0#64) 24 ∗
         ptsTo onesPtr .full (ptListLeBytes ones) ∗
         PolySliceOwn m.Block polysPtr .full (genPolys.take i) ∗
         ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap physCur slotsCur ∗ frameR) postGoal := by
  intro ones genPolys rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i physCur slotsCur frameR rb _ hsum hp_cur hs_cur
      hsp hx19 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hpres hk
    have hi_lt : i < n := by omega
    have hones_len : ones.length = n := completeOnes_length 0 n
    have hp_step : mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n) ≤ physCur := by
      rw [Nat.succ_mul] at hp_cur; omega
    have hs_step : mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n) ≤ slotsCur := by
      rw [Nat.succ_mul] at hs_cur; omega
    have hx29_c : rb.x29 = sp' + 0x550#64 := hpres.x29.trans hx29_0
    have hpres0 : X29SimdPres rb0
        { rb with
          sp := sp', x19 := BitVec.ofNat 64 i,
          x21 := polysPtr + BitVec.ofNat 64 (24 * i),
          x22 := BitVec.ofNat 64 n, x24 := onesPtr,
          x25 := 0x7ffffffffffffffe#64, x26 := BitVec.ofNat 64 (4 * n),
          x27 := 24#64, x28 := ptVecPtr, x29 := sp' + 0x550#64 } :=
      hpres.congr (hx29 := hx29_c.symm)
    clear hpres
    have hrb : rb = { rb with
        sp := sp', x19 := BitVec.ofNat 64 i,
        x21 := polysPtr + BitVec.ofNat 64 (24 * i),
        x22 := BitVec.ofNat 64 n, x24 := onesPtr,
        x25 := 0x7ffffffffffffffe#64, x26 := BitVec.ofNat 64 (4 * n),
        x27 := 24#64, x28 := ptVecPtr, x29 := sp' + 0x550#64 } := by
      cases rb
      dsimp only at hsp hx19 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx29_c
      subst hsp hx19 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx29_c; rfl
    rw [hrb]; clear hrb hsp hx19 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx29_c
    sym_steps to 0x12b0
    have _v_prep := hpl.ven_next_chunk 0x12b0 (by decide)
    have _hpure_prep : 2 * (ones.length + 1) ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost (2 * (ones.length + 1)) ≤ physCur ∧
        mallocSlotsCost (2 * (ones.length + 1)) ≤ slotsCur := by
      rw [hones_len]; exact ⟨by dsimp [MAX_MALLOC_REQ]; omega, by omega, by omega⟩
    have hprep_call := poly_lagrange_prep_raw_atom_ok hpl.interp hctx_interp hdeps
      (sp' + 0x370#64) onesPtr .full ones physCur slotsCur
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu
    rw [show BitVec.ofNat 64 n = BitVec.ofNat 64 ones.length by rw [hones_len]]
    sym_call hprep_call
    refine reaches_x29SimdPres hpres0 ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
    clear ‹CalleeSavedPreserved _ _›
    rw [hones_len]
    let phys1 := physCur - mallocPhysCost (2 * (n + 1))
    let slots1 := slotsCur - mallocSlotsCost (2 * (n + 1))
    refine with_prepRawPost m (sp' + 0x370#64) ones (by sep_cancel; exact Entails.rfl)
      fun tmplPtr ⟨_, htmpl_ne, _, htmpl_bnd⟩ => ?_
    rw [hones_len] at htmpl_bnd ⊢
    rw [bv_add_ofNat_add sp' 0x370 8, bv_add_ofNat_add sp' 0x370 16]
    sym_steps to 0x12d0
    have _v_comp := hpl.ven_next_chunk 0x12d0 (by decide)
    have hprep_len : (polyLagrangePrepVal ones).coefficients.length = n + 1 := by
      rw [polyLagrangePrepVal_length, hones_len]
    have hcomp_call := poly_lagrange_comp_atom_ok hpl.interp hctx_interp
      tmplPtr onesPtr .full (polyLagrangePrepVal ones) ones i
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu
    have _hi_ones : i < ones.length := by rw [hones_len]; exact hi_lt
    rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 (polyLagrangePrepVal ones).coefficients.length by
          rw [hprep_len],
        show BitVec.ofNat 64 n = BitVec.ofNat 64 ones.length by rw [hones_len]]
    sym_call hcomp_call
    refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
    clear ‹CalleeSavedPreserved _ _›
    rw [hprep_len, hones_len]
    refine reaches_perm_from_2nd ?_ (by sep_rw [spqrOnceStorageInv_of_ready pl]; exact Entails.rfl)
    have hn1_ne0 : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
      intro h0; have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n + 1 = 0 at ht; omega
    have hsub_n1 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
      rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
          BitVec.add_sub_cancel]
    have hlsl_2n : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) :=
      lsl1_ofNat_eq (by omega)
    sym_branch hbr_cbz12d4
    · exact False.elim (hn1_ne0 (by simpa using hbr_cbz12d4))
    · sym_steps to 0x12e0
      rw [hsub_n1]
      sym_steps
      simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true from rfl, ↓reduceIte, hlsl_2n]
      sym_branch hbr_mi
      · exfalso
        rw [hsub_n1, bv_msb_ofNat_false (by omega)] at hbr_mi
        cases hbr_mi
      · sym_steps; sym_branch hbr_hi12ec
        · exfalso
          simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)] at hbr_hi12ec
          change 0x7ffffffffffffffe < 2 * n at hbr_hi12ec; omega
        · have h2n_ne0 : BitVec.ofNat 64 (2 * n) ≠ 0#64 := by
            intro h0; have ht := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change 2 * n = 0 at ht; omega
          sym_branch hbr_cbz12f0
          · exact False.elim (h2n_ne0 (by simpa using hbr_cbz12f0))
          · have _v_sh1 := hpl.ven_next_chunk 0x12f4 (by decide)
            have _v_al1 := hpl.ven_next_chunk 0x1300 (by decide)
            sym_call hdeps.shim_ok
            refine reaches_x29SimdPres hpres2 ‹CalleeSavedPreserved _ _› fun hpres3 => ?_
            clear ‹CalleeSavedPreserved _ _›
            sym_steps
            have hto2n : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have _hpure_al1 :
                1 ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧ (BitVec.ofNat 64 (2 * n)).toNat ≤ MAX_MALLOC_REQ ∧
                  (2#64 : BitVec 64).toNat ≤ 16 ∧
                  (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧
                  mallocPhysCost (BitVec.ofNat 64 (2 * n)).toNat ≤ phys1 ∧
                  mallocSlotsCost (BitVec.ofNat 64 (2 * n)).toNat ≤ slots1 := by
              rw [hto2n, show (2#64 : BitVec 64).toNat = 2 from rfl]
              exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega,
                by dsimp [phys1]; omega, by dsimp [slots1]; omega⟩
            sym_call (hdeps.alloc_ok phys1 slots1)
            refine reaches_x29SimdPres hpres3 ‹CalleeSavedPreserved _ _› fun hpres4 => ?_
            clear ‹CalleeSavedPreserved _ _›
            refine reaches_pull_alloc4 fun tailPtr htail_eq ⟨htail_ne, htail_al16, _, htail_bnd_raw⟩ => ?_
            rw [htail_eq] at htail_al16 htail_bnd_raw ⊢; rw [hto2n] at htail_bnd_raw ⊢; clear htail_eq
            let phys2 := phys1 - mallocPhysCost (2 * n)
            let slots2 := slots1 - mallocSlotsCost (2 * n)
            sym_steps; sym_branch hbr_cbz130c
            · exfalso; simp [htail_ne] at hbr_cbz130c
            · have hn_ne0 : BitVec.ofNat 64 n ≠ 0#64 := by
                intro h0; have ht := congrArg BitVec.toNat h0
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n = 0 at ht; omega
              sym_steps to 0x1324
              sym_branch hbr_cbz1324
              · exact False.elim (hn_ne0 (by simpa using hbr_cbz1324))
              · let compCoeffs := (polyLagrangeCompVal (polyLagrangePrepVal ones) ones i).coefficients
                have hcomp_len : compCoeffs.length = n + 1 := by
                  dsimp [compCoeffs]; rw [polyLagrangeCompVal_length, hprep_len]
                rcases hcomp_cs : compCoeffs with _ | ⟨w0, outCoeffs⟩
                · simp [hcomp_cs] at hcomp_len
                have hout_len : outCoeffs.length = n := by simp [hcomp_cs] at hcomp_len; omega
                have hout_eq_pt : outCoeffs = (polyLagrangePtVal ones i).coefficients := by
                  dsimp [polyLagrangePtVal]; change outCoeffs = compCoeffs.tail; rw [hcomp_cs]; rfl
                have hsplit_w0 := ptsTo_gf16_head_tail tmplPtr w0 outCoeffs (by rw [hout_len]; exact htmpl_bnd)
                have hout_bs_len : (gf16ListLeBytes outCoeffs).length = 2 * n := by
                  rw [gf16ListLeBytes_length, hout_len]; omega
                have _v_mc := hpl.ven_next_chunk 0x1334 (by decide)
                sym_steps to 0x1334
                rw [show (polyLagrangeCompVal (polyLagrangePrepVal ones) ones i).coefficients =
                      w0 :: outCoeffs from hcomp_cs]
                sep_rw [hsplit_w0]
                have _hreq_mc : (BitVec.ofNat 64 (2 * n)).toNat = (gf16ListLeBytes outCoeffs).length := by
                  rw [hout_bs_len, hto2n]
                rw [← hout_bs_len]
                sym_call (hdeps.memcpy_ok .full (gf16ListLeBytes outCoeffs))
                refine reaches_x29SimdPres hpres4 ‹CalleeSavedPreserved _ _› fun hpres5 => ?_
                clear ‹CalleeSavedPreserved _ _›
                rw [hout_bs_len]
                have _v_dl := hpl.ven_next_chunk 0x134c (by decide)
                sym_steps to 0x134c
                have htmpl_uninit :
                    (ptsToU16 tmplPtr .full w0.value ∗
                     ptsTo (tmplPtr + 2#64) .full (gf16ListLeBytes outCoeffs)) ⊢
                      |==> ptsToUninit tmplPtr (2 * (n + 1)) := by
                  rw [← hsplit_w0]
                  have hlen_full : (gf16ListLeBytes (w0 :: outCoeffs)).length = 2 * (n + 1) := by
                    rw [gf16ListLeBytes_length, List.length_cons, hout_len]; omega
                  conv_rhs => rw [← hlen_full]
                  exact ptsTo_uninit_of_full tmplPtr _
                let rest_dl : SepProp :=
                  StackBelow sp' subCap ∗ ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
                  ptsTo (sp' + 0x1b0#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
                  ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                  ptsToU64 (sp' + 0x378#64) .full tmplPtr ∗
                  ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                  ptsToUninit (sp' + 0x4f0#64) 24 ∗
                  m.Block tmplPtr (2 * (n + 1)) ∗
                  ptsTo tailPtr .full (gf16ListLeBytes outCoeffs) ∗ m.Block tailPtr (2 * n) ∗
                  ptsTo onesPtr .full (ptListLeBytes ones) ∗
                  PolySliceOwn m.Block polysPtr .full (genPolys.take i) ∗
                  ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) ∗
                  ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
                  m.Heap phys2 slots2 ∗ frameR
                refine reaches_bupd_from_2nd ?_
                  (Entails.trans (by dsimp only [rest_dl]; sep_perm : _ ⊢
                    (ptsToU16 tmplPtr .full w0.value ∗
                     ptsTo (tmplPtr + 2#64) .full (gf16ListLeBytes outCoeffs)) ∗ rest_dl)
                    (Entails.trans (sepConj_mono_left _ htmpl_uninit)
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [rest_dl]; exact Entails.rfl)))))
                sym_call (hdeps.dealloc_ok tmplPtr (2 * (n + 1)) phys2 slots2)
                refine reaches_x29SimdPres hpres5 ‹CalleeSavedPreserved _ _› fun hpres6 => ?_
                clear ‹CalleeSavedPreserved _ _›
                have hheap_refund : m.Heap (phys2 + freePhysRefund (2 * (n + 1))) slots2 ⊢
                    m.Heap phys2 slots2 := m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
                have h4f0_split : ptsToUninit (sp' + 0x4f0#64) 24 =
                    (ptsToUninit (sp' + 0x4f0#64) 16 ∗ ptsToUninit (sp' + 0x500#64) 8) := by
                  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
                      bv_add_ofNat_add sp' 0x4f0 16]
                have hslot_split : ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
                    (ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
                     ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i + 16)) 8 ∗
                     ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
                  rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
                      ptsToUninit_add (by omega), ptsToUninit_add (by omega),
                      bv_add_ofNat_add, bv_add_ofNat_add,
                      show 24 * i + 16 + 8 = 24 * (i + 1) by omega]
                refine reaches_perm_from_2nd ?_
                  (by sep_rw [hheap_refund]; rw [h4f0_split, hslot_split]; exact Entails.rfl)
                sym_steps to 0x1364
                have h370_q :
                    (ptsTo (sp' + 0x370#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
                     ptsTo (sp' + 0x378#64) .full (leBytes64 tailPtr)) =
                    ptsToU128 (sp' + 0x370#64) .full (tailPtr ++ BitVec.ofNat 64 n) := by
                  have hp := ptsTo_u128_pair64 (sp' + 0x370#64) (BitVec.ofNat 64 n) tailPtr
                  rw [bv_add_ofNat_add sp' 0x370 8] at hp
                  exact hp.symm
                refine reaches_perm_from_2nd ?_ (by sep_rw [h370_q]; exact Entails.rfl)
                sym_steps to 0x1378
                have hi1_ne0 : BitVec.ofNat 64 i + 1#64 ≠ 0#64 := by
                  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
                  intro h0; have ht := congrArg BitVec.toNat h0
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
                  change i + 1 = 0 at ht; omega
                sym_branch hbr_cmn
                · exfalso; simp [hi1_ne0] at hbr_cmn
                · have hgen_len : genPolys.length = n := by simp [genPolys]
                  have hi_gen : i < genPolys.length := by rw [hgen_len]; exact hi_lt
                  have hgen_i : genPolys[i]'hi_gen = polyLagrangePtVal ones i := by
                    simp [genPolys]
                  have hslot_bnd : (polysPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
                    have h24i : (BitVec.ofNat 64 (24 * i)).toNat = 24 * i := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [BitVec.toNat_add, h24i, Nat.mod_eq_of_lt (by omega)]; omega
                  have hpack_i :
                      (ptsTo (polysPtr + BitVec.ofNat 64 (24 * i)) .full
                         (leBytes128 (tailPtr ++ BitVec.ofNat 64 n)) ∗
                       ptsTo (polysPtr + BitVec.ofNat 64 (24 * i + 16)) .full
                         (leBytes64 (BitVec.ofNat 64 n)) ∗
                       ptsTo tailPtr .full (gf16ListLeBytes outCoeffs) ∗
                       m.Block tailPtr (2 * n)) ⊢
                      PolyOwn m.Block (polysPtr + BitVec.ofNat 64 (24 * i)) .full
                        (genPolys[i]'hi_gen) := by
                    rw [ptsTo_u128_pair64, sepConj_assoc, ← bv_add_ofNat_add polysPtr (24 * i) 16,
                        hout_eq_pt, hgen_i]
                    exact polyOwn_of_exact m.Block _ tailPtr (polyLagrangePtVal ones i) n
                      (by rw [polyLagrangePtVal_length, hones_len]) hn1 hn_max
                      hslot_bnd htail_ne (by omega) htail_bnd_raw
                  have hreclaim_iter :
                      (ptsTo (sp' + 0x1b0#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
                       ptsToU128 (sp' + 0x370#64) .full (tailPtr ++ BitVec.ofNat 64 n) ∗
                       ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                       ptsTo (sp' + 0x4f0#64) .full (leBytes128 (tailPtr ++ BitVec.ofNat 64 n)) ∗
                       ptsTo (sp' + 0x500#64) .full (leBytes64 (BitVec.ofNat 64 n))) ⊢
                      |==> (ptsToUninit (sp' + 0x1b0#64) 8 ∗
                            ptsToUninit (sp' + 0x370#64) 24 ∗
                            ptsToUninit (sp' + 0x4f0#64) 24) := by
                    dsimp only [ptsToU128, ptsToU64]
                    have u1 := ptsTo_uninit_of_full (sp' + 0x1b0#64) (leBytes64 (BitVec.ofNat 64 n))
                    have u2 := ptsTo_uninit_of_full (sp' + 0x370#64) (leBytes128 (tailPtr ++ BitVec.ofNat 64 n))
                    have u3 := ptsTo_uninit_of_full (sp' + 0x380#64) (leBytes64 (BitVec.ofNat 64 (n + 1)))
                    have u4 := ptsTo_uninit_of_full (sp' + 0x4f0#64) (leBytes128 (tailPtr ++ BitVec.ofNat 64 n))
                    have u5 := ptsTo_uninit_of_full (sp' + 0x500#64) (leBytes64 (BitVec.ofNat 64 n))
                    refine Entails.trans
                      (sepConj_mono u1 (sepConj_mono u2 (sepConj_mono u3 (sepConj_mono u4 u5)))) ?_
                    refine Entails.trans
                      (Entails.trans (sepConj_mono_right _ (Entails.trans
                        (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
                          (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _))
                      (bupd_mono ?_)
                    change (ptsToUninit (sp' + 0x1b0#64) 8 ∗
                            ptsToUninit (sp' + 0x370#64) 16 ∗ ptsToUninit (sp' + 0x380#64) 8 ∗
                            ptsToUninit (sp' + 0x4f0#64) 16 ∗ ptsToUninit (sp' + 0x500#64) 8) ⊢ _
                    rw [← bv_add_ofNat_add sp' 0x4f0 16, ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
                        ← sepConj_assoc (ptsToUninit (sp' + 0x370#64) 16),
                        ← bv_add_ofNat_add sp' 0x370 16, ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
                    sep_perm
                  let rest_next : SepProp :=
                    StackBelow sp' subCap ∗
                    ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
                    ptsTo onesPtr .full (ptListLeBytes ones) ∗
                    PolySliceOwn m.Block polysPtr .full (genPolys.take (i + 1)) ∗
                    ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem') ∗
                    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
                    m.Heap phys2 slots2 ∗ frameR
                  refine reaches_bupd_from_2nd ?_
                    (Entails.trans (by sep_rw [hpack_i]
                                       sep_rw [polySliceOwn_take_succ m.Block polysPtr genPolys hi_gen]
                                       dsimp only [rest_next]; sep_perm : _ ⊢
                      (ptsTo (sp' + 0x1b0#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
                       ptsToU128 (sp' + 0x370#64) .full (tailPtr ++ BitVec.ofNat 64 n) ∗
                       ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                       ptsTo (sp' + 0x4f0#64) .full (leBytes128 (tailPtr ++ BitVec.ofNat 64 n)) ∗
                       ptsTo (sp' + 0x500#64) .full (leBytes64 (BitVec.ofNat 64 n))) ∗ rest_next)
                      (Entails.trans (sepConj_mono_left _ hreclaim_iter)
                        (Entails.trans (bupd_frame_r _ _)
                          (bupd_mono (by dsimp only [rest_next]; rw [sepConj_assoc, sepConj_assoc]; exact Entails.rfl)))))
                  have hadd_i1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) :=
                    (@BitVec.ofNat_add 64 i 1).symm
                  sym_steps
                  sym_branch hbr_more
                  · rcases rem' with _ | rem2
                    · exfalso
                      have hi_eq : i + 1 = n := by omega
                      rw [hadd_i1, hi_eq] at hbr_more
                      simp at hbr_more
                    · refine reaches_perm_from_2nd
                        (ih (i + 1) phys2 slots2 frameR _
                          (by omega) (by omega)
                          (by dsimp [phys2, phys1]; rw [Nat.succ_mul] at hp_cur; omega)
                          (by dsimp [slots2, slots1]; rw [Nat.succ_mul] at hs_cur; omega)
                          rfl hadd_i1
                          rfl
                          rfl rfl rfl rfl rfl rfl hpres6.congr
                          (fun rb_out hsp_o hx22_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o => ?_))
                        (by sep_perm)
                      refine reaches_perm_from_2nd
                        (hk rb_out hsp_o hx22_o hx24_o hx25_o hx26_o hx27_o hx28_o hpres_o) ?_
                      have hp_eq : phys2 - (rem2 + 1) * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) =
                          physCur - (rem2 + 1 + 1) * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) := by
                        dsimp [phys2, phys1]; rw [Nat.succ_mul (rem2 + 1)]; omega
                      have hs_eq : slots2 - (rem2 + 1) * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) =
                          slotsCur - (rem2 + 1 + 1) * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) := by
                        dsimp [slots2, slots1]; rw [Nat.succ_mul (rem2 + 1)]; omega
                      rw [hp_eq, hs_eq]; exact Entails.rfl
                  · rcases rem' with _ | rem2
                    · have hi_eq : i + 1 = n := by omega
                      have htake_all : genPolys.take (i + 1) = genPolys := by
                        rw [hi_eq]; exact List.take_of_length_le (by rw [hgen_len])
                      refine reaches_perm_from_2nd
                        (hk _ rfl rfl rfl rfl rfl rfl rfl hpres6.congr) ?_
                      have hp_eq : phys2 = physCur - 1 * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) := by
                        dsimp [phys2, phys1]; omega
                      have hs_eq : slots2 = slotsCur - 1 * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) := by
                        dsimp [slots2, slots1]; omega
                      rw [htake_all, Nat.mul_zero, ptsToUninit_zero, hp_eq, hs_eq]
                      sep_perm
                    · exfalso
                      rw [hadd_i1] at hbr_more
                      have hne_ni : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (i + 1) := by
                        intro heq; have ht := congrArg BitVec.toNat heq
                        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
                        omega
                      simp [hne_ni] at hbr_more

end GenBasis

end LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen
