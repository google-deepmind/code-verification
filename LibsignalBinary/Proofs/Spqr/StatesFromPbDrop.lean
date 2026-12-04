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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Shared `0x2808..0x285c` Nested-`Vec` Error Drop (`StatesFromPbDrop`)

Proves the shared nested `Vec<Vec<u8>>` (`SpqrByteVecSliceOwn`) error-drop loop `0x282c..0x2840`
and shared error exits `0x2814`, `0x280c` (`none` and `some`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok forget_vec_hdr24 ofNat64_ne_nicheMinus1
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff
  reaches_bupd_in reaches_rw_in jump_join open_dropVecSlot_in
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_after_call exec_err_285c
  mul24_shift_eq byteVecSlice_cons_to_dropSlot
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-- Single iteration `0x282c..0x2820` dropping the head `Vec<u8>` of `v :: vs`. -/
private theorem exec_drop_nested_body_282c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat)
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x283c = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (_hcur_al : curPtr.toNat % 8 = 0)
    (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx21 : rb.x21 = curPtr + 8#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (v :: vs).length)
    (h2820 : ∀ rb1 : MachineRegs,
      CsStatesFrame rb0 rb1 →
      rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = curPtr + 8#64 → rb1.x23 = BitVec.ofNat 64 (v :: vs).length →
      rb1.x25 = rb.x25 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2820#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr 24 ∗
          SpqrByteVecSliceOwn m.Block (curPtr + 24#64) .full vs ∗
          m.Heap pa sa ∗ R_loop)
        post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x282c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop)
      post := by
  refine reaches_bupd_in (byteVecSlice_cons_to_dropSlot m curPtr v vs)
    (by sep_frame; exact Entails.rfl) ?_
  refine open_dropVecSlot_in m curPtr (by sep_frame; exact Entails.rfl)
    fun ic ibuf ilen hcur24 hic63 hibuf_ne _ => ?_
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x21 := curPtr + 8#64,
        x23 := BitVec.ofNat 64 (v :: vs).length } := by
    cases rb; subst hsp hx21 hx23; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2830
  sym_branch hbr_ic
  · have hic0 : ic = 0 := cbz_zero_of_lt hic63 hbr_ic
    subst hic0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_vec_hdr24 curPtr 0#64 ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h2820 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hic_ne : ic ≠ 0 := cbz_ne_zero hbr_ic
    simp only [hic_ne, ↓reduceIte]
    sym_steps to 0x283c
    sym_call (dealloc_no_refund_ok deps ibuf ic pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x2820
    refine reaches_bupd_in (forget_vec_hdr24 curPtr (BitVec.ofNat 64 ic) ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h2820 _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_after_call hcsF hcs_d

/-- Inner loop `0x282c..0x2840 -> 0x2820..0x2844` dropping a non-empty `SpqrByteVecSliceOwn`
(`vecs = v :: vs`, `(v :: vs).length * 24 < 2 ^ 63`) into `ptsToUninit curPtr ((v :: vs).length * 24)`. -/
theorem exec_drop_nested_loop_282c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat)
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x283c = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (hcur_al : curPtr.toNat % 8 = 0)
    (hcur_bnd : curPtr.toNat + (v :: vs).length * 24 ≤ 2 ^ 64)
    (hlen24 : (v :: vs).length * 24 < 2 ^ 63)
    (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx21 : rb.x21 = curPtr + 8#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (v :: vs).length)
    (hk : ∀ rbEnd : MachineRegs,
      CsStatesFrame rb0 rbEnd →
      rbEnd.sp = rb0.sp - 0x980#64 →
      rbEnd.x19 = rb.x19 → rbEnd.x20 = rb.x20 →
      rbEnd.x25 = rb.x25 → rbEnd.x27 = rb.x27 → rbEnd.x28 = rb.x28 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2844#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr ((v :: vs).length * 24) ∗ m.Heap pa sa ∗ R_loop)
        post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x282c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop)
      post := by
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  induction vs generalizing v curPtr rb R_loop with
  | nil =>
    refine exec_drop_nested_body_282c deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v [] curPtr rb R_loop hcur_al hcsF hsp hx21 hx23 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx23_1 hx25_1 hx27_1 hx28_1
    have hrb1 : rb1 =
        { rb1 with sp := rb0.sp - 0x980#64, x21 := curPtr + 8#64, x23 := 1#64 } := by
      change rb1.x23 = 1#64 at hx23_1; cases rb1; subst hsp1 hx21_1 hx23_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x2828
    sym_branch hbr_eq
    dsimp only [SpqrByteVecSliceOwn]
    refine jump_join (hk _ ?_ rfl hx19_1 hx20_1 hx25_1 hx27_1 hx28_1)
      (by simp only [List.length_singleton, Nat.one_mul, emp_sepConj]; sep_perm)
    exact csStatesFrame_step hcs1 _
  | cons v2 vs2 ih =>
    have hlen_c : (v :: v2 :: vs2).length = (v2 :: vs2).length + 1 := rfl
    have hc2 : (v2 :: vs2).length = vs2.length + 1 := rfl
    refine exec_drop_nested_body_282c deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v (v2 :: vs2) curPtr rb R_loop hcur_al hcsF hsp hx21 hx23 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx23_1 hx25_1 hx27_1 hx28_1
    have hrb1 : rb1 =
        { rb1 with
          sp := rb0.sp - 0x980#64, x21 := curPtr + 8#64,
          x23 := BitVec.ofNat 64 ((v2 :: vs2).length + 1) } := by
      cases rb1; rw [hlen_c] at hx23_1; subst hsp1 hx21_1 hx23_1; rfl
    conv in regsOwn _ => rw [hrb1]
    have hsub1 : BitVec.ofNat 64 ((v2 :: vs2).length + 1) - 1#64 = BitVec.ofNat 64 (v2 :: vs2).length := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
    sym_steps to 0x2828
    rw [hlen_c] at hlen24 hcur_bnd
    sym_branch hbr_eq
    · exfalso
      rw [hc2] at hlen24
      have heq1 : vs2.length + 1 + 1 = 1 :=
        (StatesFromPbBase.ofNat64_eq_iff_of_lt (by omega) (by decide)).mp (beq_iff_eq.mp hbr_eq)
      omega
    · have hnext_al : (curPtr + 24#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add_of_lt (by rw [hc2] at hcur_bnd; change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change (curPtr.toNat + 24) % 8 = 0; omega
      have hnext_bnd : (curPtr + 24#64).toNat + (v2 :: vs2).length * 24 ≤ 2 ^ 64 := by
        rw [hc2] at hcur_bnd ⊢
        rw [BitVec.toNat_add_of_lt (by change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change curPtr.toNat + 24 + (vs2.length + 1) * 24 ≤ 2 ^ 64; omega
      have hx21_next : curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 := by bv_omega
      refine jump_join
        (ih v2 (curPtr + 24#64) _ (ptsToUninit curPtr 24 ∗ R_loop)
          hnext_al hnext_bnd (by omega) ?_ rfl hx21_next hsub1
          fun rbEnd hcsE hspE hx19E hx20E hx25E hx27E hx28E => ?_)
        (by sep_perm)
      · exact csStatesFrame_step hcs1 _
      · have hm24 : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) ((v2 :: vs2).length * 24)) =
            ptsToUninit curPtr ((v :: v2 :: vs2).length * 24) := by
          rw [← ptsToUninit_add (by rw [hc2] at hlen24 ⊢; omega)]
          congr 1; rw [hc2, hlen_c]; omega
        refine reaches_rw_in (Entails.of_eq hm24) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join
          (hk rbEnd hcsE hspE (hx19E.trans hx19_1) (hx20E.trans hx20_1)
            (hx25E.trans hx25_1) (hx27E.trans hx27_1) (hx28E.trans hx28_1))
          (by sep_perm)

/-- `0x2814..0x2890`: drops an unpacked `NestedVecHeap` (`cap` in `x27`, `bufPtr` in `x20`,
`vecs.length` in `x23`) and exits via `0x285c`. -/
theorem exec_drop_nested_2814 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr wf8 bufPtr : BitVec 64)
    (cap : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven3c : pl.veneerAt statesFromPbAtom.id 0x283c = none)
    (hven58 : pl.veneerAt statesFromPbAtom.id 0x2858 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hle : vecs.length ≤ cap) (hcap24 : cap * 24 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPtr)
    (hx23 : rb.x23 = BitVec.ofNat 64 vecs.length) (hx27 : rb.x27 = BitVec.ofNat 64 cap)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2814#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xf8 ∗
        ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        SpqrErrWitness rb.x25 wf8 rb.x28 err ∗
        (if cap = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufPtr .full vecs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
           m.Block bufPtr (cap * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  suffices h2844 : ∀ rbM : MachineRegs,
      CsStatesFrame rb0 rbM →
      rbM.sp = rb0.sp - 0x980#64 → rbM.x19 = sretPtr → rbM.x20 = bufPtr →
      rbM.x25 = rb.x25 → rbM.x27 = BitVec.ofNat 64 cap → rbM.x28 = rb.x28 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2844#64)
        (ctx ∗ regsOwn rbM ∗
          StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0xf8 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0xf8#64) .full wf8 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x810 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          SpqrErrWitness rb.x25 wf8 rb.x28 err ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ m.Block bufPtr (cap * 24)) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
          x23 := BitVec.ofNat 64 vecs.length, x27 := BitVec.ofNat 64 cap } := by
      cases rb; subst hsp hx19 hx20 hx23 hx27; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x2814
    sym_branch hbr_len
    · have hv0 : vecs.length = 0 := cbz_zero_of_lt (by omega) hbr_len
      have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero hv0
      subst hvnil; simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      by_cases hc0 : cap = 0
      · subst hc0
        refine jump_join (h2844 _ ?_ rfl rfl rfl rfl rfl rfl) (by simp only [↓reduceIte]; sep_perm)
        exact csStatesFrame_step hcsF _
      · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj]
        refine jump_join (h2844 _ ?_ rfl rfl rfl rfl rfl rfl)
          (by simp only [hc0, ↓reduceIte]; sep_perm)
        exact csStatesFrame_step hcsF _
    · have hv_ne : vecs.length ≠ 0 := cbz_ne_zero hbr_len
      have hc_ne : cap ≠ 0 := by omega
      cases vecs with
      | nil => exact absurd rfl hv_ne
      | cons v vs =>
        simp only [hc_ne, ↓reduceIte]
        sym_steps to 0x282c
        refine jump_join
          (exec_drop_nested_loop_282c deps rb0 subSN pa sa
            hcode hven3c hsp0 hsp980 hsub v vs bufPtr _
            (ptsToUninit sretPtr 0x3a0 ∗
              ptsToUninit (rb0.sp - 0x980#64) 0xf8 ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0xf8#64) .full wf8 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x810 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
              StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
              SpqrErrWitness rb.x25 wf8 rb.x28 err ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: vs).length * 24)) ((cap - (v :: vs).length) * 24) ∗
              m.Block bufPtr (cap * 24) ∗
              ptsToUninit pbPtr 0xe0)
            hbuf_al (by omega) (by omega) ?_ rfl rfl rfl
            fun rbEnd hcsE hspE hx19E hx20E hx25E hx27E hx28E => ?_)
          (by sep_perm)
        · exact csStatesFrame_step hcsF _
        · have hm_all : (ptsToUninit bufPtr ((v :: vs).length * 24) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: vs).length * 24)) ((cap - (v :: vs).length) * 24)) =
              ptsToUninit bufPtr (cap * 24) := by
            rw [← ptsToUninit_add (by omega)]
            congr 1; have : (v :: vs).length ≤ cap := hle; omega
          refine reaches_rw_in (Entails.of_eq hm_all) (by sep_frame; exact Entails.rfl) ?_
          exact jump_join
            (h2844 rbEnd hcsE hspE hx19E hx20E hx25E hx27E hx28E)
            (by simp only [hc_ne, ↓reduceIte]; sep_perm)
  intro rbM hcsM hspM hx19M hx20M hx25M hx27M hx28M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
        x25 := rb.x25, x27 := BitVec.ofNat 64 cap, x28 := rb.x28 } := by
    cases rbM; dsimp only at hspM hx19M hx20M hx25M hx27M hx28M
    subst hspM hx19M hx20M hx25M hx27M hx28M; rfl
  conv in regsOwn _ => rw [hrbM]
  sym_steps to 0x2844
  sym_branch hbr_cap
  · have hc0 : cap = 0 := cbz_zero_of_lt (by omega) hbr_cap
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine jump_join
      (exec_err_285c m rb0 _ pbPtr sretPtr wf8 pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsM _
  · have hc_ne : cap ≠ 0 := cbz_ne_zero hbr_cap
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2858
    rw [mul24_shift_eq hcap24]
    sym_call (dealloc_no_refund_ok deps bufPtr (cap * 24) pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    refine jump_join
      (exec_err_285c m rb0 _ pbPtr sretPtr wf8 pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_after_call hcsM hcs_d

/-- `0x280c..0x2890`: checks `cmn x27, #1` (`vecNoneNicheWord` -> `0x285c`). -/
theorem exec_drop_nested_280c_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr wf8 : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx27 : rb.x27 = vecNoneNicheWord)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x280c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xf8 ∗
        ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        SpqrErrWitness rb.x25 wf8 rb.x28 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x27 := vecNoneNicheWord } := by
    cases rb; subst hsp hx19 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2810
  sym_branch hbr
  refine jump_join
    (exec_err_285c m rb0 _ pbPtr sretPtr wf8 pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcsF _

/-- `0x280c..0x2890` when `x27 = BitVec.ofNat 64 cap` (`some` arm): falls through `cmn x27, #1` to `0x2814`. -/
theorem exec_drop_nested_280c_some {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr wf8 bufPtr : BitVec 64)
    (cap : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven3c : pl.veneerAt statesFromPbAtom.id 0x283c = none)
    (hven58 : pl.veneerAt statesFromPbAtom.id 0x2858 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hle : vecs.length ≤ cap) (hcap24 : cap * 24 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPtr)
    (hx23 : rb.x23 = BitVec.ofNat 64 vecs.length) (hx27 : rb.x27 = BitVec.ofNat 64 cap)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x280c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xf8 ∗
        ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        SpqrErrWitness rb.x25 wf8 rb.x28 err ∗
        (if cap = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufPtr .full vecs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
           m.Block bufPtr (cap * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
        x23 := BitVec.ofNat 64 vecs.length, x27 := BitVec.ofNat 64 cap } := by
    cases rb; subst hsp hx19 hx20 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2810
  sym_branch hbr
  · exfalso
    have heq := (cmn_minus1_beq_iff (BitVec.ofNat 64 cap)).mp hbr
    exact ofNat64_ne_nicheMinus1 (by omega) heq
  · refine jump_join
      (exec_drop_nested_2814 deps rb0 _ pbPtr sretPtr wf8 bufPtr cap vecs pb err
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hcode hven3c hven58 hsp0 hsp980 hsret hsub herr hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        ?_ rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsF _

end LibsignalBinary.Proofs.Spqr.StatesFromPbDrop
