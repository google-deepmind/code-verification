/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 `Ct1Sent` Error Drops (`StatesFromPbArm9b`)

Arm `9` (`Ct1Acknowledged`) 5-`Vec<u8>` error-cleanup routines (`0x1ab0..0x1b4c`, `0x2050..0x20b8`)
factored into single-call basic-block theorems in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9b

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  forget_u64 cbz_zero_of_lt cbz_ne_zero jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_call spqrErrWitness_stateDecode
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (exec_err_20b8)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem intro_stateDecode_cur {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ (SpqrErrWitness 0#64 rb.x24 rb.x27 .stateDecode ∗ P)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  reaches_rw_in (spqrErrWitness_stateDecode rb.x24 rb.x27)
    (by rw [← emp_sepConj P]; sep_frame) hk

private theorem sp0_align16_of (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp980 : 0x980 ≤ rb0.sp.toNat) : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
  have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
  rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega

private theorem sp0_bound_of (rb0 : MachineRegs) (hsp980 : 0x980 ≤ rb0.sp.toNat) :
    (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64 := by
  have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
  rw [BitVec.toNat_sub_of_le hbv]; have := rb0.sp.isLt
  change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega

/-- `0x20a0..0x20b8`: drops `ct1` (`x22 = capCt1`, `x27 = ptrCt1`), sets `x26 = 0` (`.stateDecode`),
and exits via `exec_err_20b8`. -/
theorem arm9_err_20a0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrCt1 : BitVec 64)
    (capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x20a0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x20b0 (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr,
        x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx19 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x20a0
  sym_branch hbr
  · have hc0 : capCt1 = 0 := cbz_zero_of_lt hcc63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x20b8
    refine intro_stateDecode_cur ?_
    refine jump_join
      (exec_err_20b8 m rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hc_ne : capCt1 ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x20b0
    sym_call (dealloc_no_refund_ok deps ptrCt1 capCt1 pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x20b8
    refine intro_stateDecode_cur ?_
    refine jump_join
      (exec_err_20b8 m rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcs1 _

private theorem arm9_err_1b40 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrEs ptrCt1 : BitVec 64)
    (capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx12 : rb.x12 = BitVec.ofNat 64 capEs) (hx14 : rb.x14 = ptrEs)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b40#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x209c (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x12 := BitVec.ofNat 64 capEs, x14 := ptrEs,
        x19 := sretPtr, x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx12 hx14 hx19 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1b40
  sym_branch hbr
  · have hc0 : capEs = 0 := cbz_zero_of_lt hces63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm9_err_20a0 deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capEs ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x209c
    sym_call (dealloc_no_refund_ok deps ptrEs capEs pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm9_err_20a0 deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcc63 hpct1_ne hcs1 rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

private theorem arm9_err_1b20 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx12 : rb.x12 = BitVec.ofNat 64 capEs) (hx14 : rb.x14 = ptrEs)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capHdr)
    (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1b20#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1b34 (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := ptrHdr, x12 := BitVec.ofNat 64 capEs,
        x14 := ptrEs, x19 := sretPtr, x20 := BitVec.ofNat 64 capHdr,
        x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx0 hx12 hx14 hx19 hx20 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1b20
  sym_branch hbr
  · have hc0 : capHdr = 0 := cbz_zero_of_lt hch63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm9_err_1b40 deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capHdr ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1b34
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1b40
    exact jump_join
      (arm9_err_1b40 deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

private theorem arm9_err_1aec {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capMk capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx11 : rb.x11 = ptrMk) (hx12 : rb.x12 = BitVec.ofNat 64 capEs)
    (hx14 : rb.x14 = ptrEs) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capHdr)
    (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1aec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x70 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x70#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x78#64) 0x898 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _h70_bnd : ((rb0.sp - 0x980#64) + 0x70#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hven := hpl.ven_states_from_pb 0x1b0c (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := ptrHdr, x11 := ptrMk,
        x12 := BitVec.ofNat 64 capEs, x14 := ptrEs, x19 := sretPtr,
        x20 := BitVec.ofNat 64 capHdr, x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx0 hx11 hx12 hx14 hx19 hx20 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1af0
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x70#64) (BitVec.ofNat 64 capMk))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x78 0x898 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hbr
  · have hc0 : capMk = 0 := cbz_zero_of_lt hcmk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm9_err_1b20 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capMk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1b0c
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1b20
    exact jump_join
      (arm9_err_1b20 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

/-- `0x1ab0..0x1b4c -> 0x2098..0x20b8`: drops all 5 `Vec<u8>`s of `uc : Ct1Sent` when
`v.receivingEk = none`. -/
theorem arm9_err_drop_uc_1ab0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capRk)
    (hx10 : rb.x10 = BitVec.ofNat 64 capHdr) (hx11 : rb.x11 = ptrMk)
    (hx12 : rb.x12 = BitVec.ofNat 64 capEs) (hx14 : rb.x14 = ptrEs)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1ab0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x70 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x70#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x78#64) 0x898 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capRk = 0 then emp else ptsToUninit ptrRk capRk ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have _hven := hpl.ven_states_from_pb 0x1ad4 (by decide)
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := ptrHdr, x1 := BitVec.ofNat 64 capRk,
        x10 := BitVec.ofNat 64 capHdr, x11 := ptrMk, x12 := BitVec.ofNat 64 capEs,
        x14 := ptrEs, x19 := sretPtr, x22 := BitVec.ofNat 64 capCt1,
        x26 := ptrRk, x27 := ptrCt1 } := by
    cases rb; subst hsp hx0 hx1 hx10 hx11 hx12 hx14 hx19 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1ab4
  sym_branch hbr
  · have hc0 : capRk = 0 := cbz_zero_of_lt hcrk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm9_err_1aec deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 capMk capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capRk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1ad4
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1aec
    exact jump_join
      (arm9_err_1aec deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 capMk capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

private theorem arm9_err_208c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrEs ptrCt1 : BitVec 64)
    (capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x208c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x58 ∗
        ptsToU64 (sp0 + 0x58#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x60#64) 0x20 ∗
        ptsToU64 (sp0 + 0x80#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToUninit (sp0 + 0x88#64) 0x888 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _h58_bnd : ((rb0.sp - 0x980#64) + 0x58#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _h80_bnd : ((rb0.sp - 0x980#64) + 0x80#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hven := hpl.ven_states_from_pb 0x209c (by decide)
  have hm00 : (ptsToUninit (rb0.sp - 0x980#64) 0x58 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x58#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x60#64) 0x20 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x80#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x88#64) 0x888) =
      ptsToUninit (rb0.sp - 0x980#64) 0x910 := by
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x58) (n := 0x8b8) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x58#64) (m := 8) (n := 0x8b0) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x58#64) + 8#64) (m := 0x20) (n := 0x890) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x58#64) + 8#64) + 0x20#64) (m := 8) (n := 0x888) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx19 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2090
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x80#64) (BitVec.ofNat 64 capEs))
    (by sep_frame; exact Entails.rfl) ?_
  sym_branch hbr
  · have hc0 : capEs = 0 := cbz_zero_of_lt hces63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x58#64) ptrEs) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm00) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm9_err_20a0 deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcc63 hpct1_ne (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capEs ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x209c
    sym_call (dealloc_no_refund_ok deps ptrEs capEs pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x58#64) ptrEs) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm00) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm9_err_20a0 deps rb0 _ pbPtr sretPtr ptrCt1 capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcc63 hpct1_ne hcs1 rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

private theorem arm9_err_2078 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2078#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x58 ∗
        ptsToU64 (sp0 + 0x58#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x60#64) 0x20 ∗
        ptsToU64 (sp0 + 0x80#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToUninit (sp0 + 0x88#64) 0x10 ∗
        ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x40 ∗
        ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 0x828 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _h98_bnd : ((rb0.sp - 0x980#64) + 0x98#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _he0_bnd : ((rb0.sp - 0x980#64) + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hven := hpl.ven_states_from_pb 0x2088 (by decide)
  have hm88 : (ptsToUninit ((rb0.sp - 0x980#64) + 0x88#64) 0x10 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x98#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0xa0#64) 0x40 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0xe0#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 0x828) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0x88#64) 0x888 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x88#64) (m := 0x10) (n := 0x878) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x88#64) + 0x10#64) (m := 8) (n := 0x870) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x88#64) + 0x10#64) + 8#64) (m := 0x40) (n := 0x830) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x88#64) + 0x10#64) + 8#64) + 0x40#64) (m := 8) (n := 0x828) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx19 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x207c
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe0#64) (BitVec.ofNat 64 capHdr))
    (by sep_frame; exact Entails.rfl) ?_
  sym_branch hbr
  · have hc0 : capHdr = 0 := cbz_zero_of_lt hch63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x98#64) ptrHdr) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm88) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm9_err_208c deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capHdr ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2088
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x98#64) ptrHdr) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hm88) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm9_err_208c deps rb0 _ pbPtr sretPtr ptrEs ptrCt1 capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hces63 hpes_ne hcc63 hpct1_ne
        hcs1 rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

private theorem arm9_err_2064 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capMk capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2064#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x58 ∗
        ptsToU64 (sp0 + 0x58#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x60#64) 0x10 ∗
        ptsToU64 (sp0 + 0x70#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToU64 (sp0 + 0x80#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToUninit (sp0 + 0x88#64) 0x10 ∗
        ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
        ptsToU64 (sp0 + 0xb0#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 0x828 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _h70_bnd : ((rb0.sp - 0x980#64) + 0x70#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hb0_bnd : ((rb0.sp - 0x980#64) + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hven := hpl.ven_states_from_pb 0x2074 (by decide)
  have hm60 : (ptsToUninit ((rb0.sp - 0x980#64) + 0x60#64) 0x10 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x70#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x78#64) 8) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0x60#64) 0x20 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x60#64) (m := 0x10) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x60#64) + 0x10#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hma0 : (ptsToUninit ((rb0.sp - 0x980#64) + 0xa0#64) 0x10 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0xb0#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x28) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0xa0#64) 0x40 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xa0#64) (m := 0x10) (n := 0x30) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0xa0#64) + 0x10#64) (m := 8) (n := 0x28) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := BitVec.ofNat 64 capCt1, x27 := ptrCt1 } := by
    cases rb; subst hsp hx19 hx22 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2068
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x70#64) (BitVec.ofNat 64 capMk))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm60) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hbr
  · have hc0 : capMk = 0 := cbz_zero_of_lt hcmk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xb0#64) ptrMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hma0) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm9_err_2078 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capMk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2074
    sym_call (dealloc_no_refund_ok deps ptrMk capMk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xb0#64) ptrMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq hma0) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join
      (arm9_err_2078 deps rb0 _ pbPtr sretPtr ptrHdr ptrEs ptrCt1 capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        hcs1 rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

/-- `0x2050..0x20b8`: drops all 5 `Vec<u8>`s of `uc : Ct1Sent` when `PolyDecoder::from_pb` returns
`.error polyErr`. -/
theorem arm9_err_drop_uc_2050 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcrk63 : capRk < 2 ^ 63) (hprk_ne : ptrRk ≠ 0#64)
    (hcmk63 : capMk < 2 ^ 63) (hpmk_ne : ptrMk ≠ 0#64)
    (hch63 : capHdr < 2 ^ 63) (hph_ne : ptrHdr ≠ 0#64)
    (hces63 : capEs < 2 ^ 63) (hpes_ne : ptrEs ≠ 0#64)
    (hcc63 : capCt1 < 2 ^ 63) (hpct1_ne : ptrCt1 ≠ 0#64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 capCt1)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = ptrCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2050#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x58 ∗
        ptsToU64 (sp0 + 0x58#64) .full ptrEs ∗
        ptsToUninit (sp0 + 0x60#64) 8 ∗
        ptsToU64 (sp0 + 0x68#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (sp0 + 0x70#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToUninit (sp0 + 0x78#64) 8 ∗
        ptsToU64 (sp0 + 0x80#64) .full (BitVec.ofNat 64 capEs) ∗
        ptsToUninit (sp0 + 0x88#64) 0x10 ∗
        ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
        ptsToU64 (sp0 + 0xb0#64) .full ptrMk ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 0x828 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capRk = 0 then emp else ptsToUninit ptrRk capRk ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
        (if capHdr = 0 then emp else ptsToUninit ptrHdr capHdr ∗ m.Block ptrHdr capHdr) ∗
        (if capEs = 0 then emp else ptsToUninit ptrEs capEs ∗ m.Block ptrEs capEs) ∗
        (if capCt1 = 0 then emp else ptsToUninit ptrCt1 capCt1 ∗ m.Block ptrCt1 capCt1) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have _hsp0_16 := sp0_align16_of rb0 hsp0 hsp980
  have hsp0_bnd := sp0_bound_of rb0 hsp980
  have _h68_bnd : ((rb0.sp - 0x980#64) + 0x68#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _hven := hpl.ven_states_from_pb 0x2060 (by decide)
  have hm60 : (ptsToUninit ((rb0.sp - 0x980#64) + 0x60#64) 8 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x68#64) 8) =
      ptsToUninit ((rb0.sp - 0x980#64) + 0x60#64) 0x10 := by
    rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x60#64) (m := 8) (n := 8) (by decide),
      BitVec.add_assoc]; rfl
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := BitVec.ofNat 64 capCt1,
        x26 := ptrRk, x27 := ptrCt1 } := by
    cases rb; subst hsp hx19 hx22 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2054
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x68#64) (BitVec.ofNat 64 capRk))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm60) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hbr
  · have hc0 : capRk = 0 := cbz_zero_of_lt hcrk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join
      (arm9_err_2064 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 capMk capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
  · have hc_ne : capRk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2060
    sym_call (dealloc_no_refund_ok deps ptrRk capRk pa sa)
    have hcs1 := csStatesFrame_call hcsF ‹CalleeSavedPreserved _ _›
    exact jump_join
      (arm9_err_2064 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1 capMk capHdr capEs capCt1 pb
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        hcs1 rfl rfl rfl rfl hpa hsa)
      (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9b
