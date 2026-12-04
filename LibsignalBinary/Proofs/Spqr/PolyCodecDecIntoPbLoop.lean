/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::into_pb` Outer Bucket Loop (`LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop`)

Proves the 16-bucket outer serialization loop (`0x94 .. 0x90 -> 0x148`) of
`spqr::encoding::polynomial::PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_emp
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (Pt SortedSetPt)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  ptListLeBytes ptListLeBytes_length
  SortedSetPtOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderIntoPbAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  bupd_rest cap_ofNat64_eq_zero_iff callee_saved_regs_eq
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  decIntoPbReqs
  mono_rest reaches_contradict_false
  flatMap_ptSerialize_length leBytes128_pair64
  bv_mul24_eq bv_lsl2_eq bv_lsl2_toNat slot_off24_next outer_split24 outer_slot_bnd24
  k_ne_16_of_lt k_succ_eq reclaim_hdr24_at dec_inner_pt_loop
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 1. Outer 16-Bucket Serialization Loop (`0x94 .. 0x90 -> 0x148`) -/

private theorem reclaim_scratch24 (spFrame w0 w1 w2 : BitVec 64)
    (hbnd : (spFrame + 0x28#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + 0x28#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsToU64 (spFrame + 0x38#64) .full w2) ⊢
      |==> ptsToUninit (spFrame + 0x28#64) 24 := by
  have ha38 : spFrame + 0x38#64 = (spFrame + 0x28#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha38]
  exact reclaim_hdr24_at (spFrame + 0x28#64) w0 w1 w2 hbnd

theorem out_q0_split (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes128 (w1 ++ w0)) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  rw [leBytes128_pair64]
  unfold ptsToU64
  rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
  rfl

private theorem sortedSetSliceOwn_cons (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Carbon.Dfrac) (s : SortedSetPt) (ss : List SortedSetPt) :
    SortedSetSliceOwn block basePtr dq (s :: ss) =
      (SortedSetPtOwn block basePtr dq s ∗ SortedSetSliceOwn block (basePtr + 24#64) dq ss) :=
  rfl

theorem spqrByteVecSliceOwn_cons (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Carbon.Dfrac) (v : List (BitVec 8))
    (vs : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn block basePtr dq (v :: vs) =
      (SpqrByteVecOwn block basePtr dq v ∗ SpqrByteVecSliceOwn block (basePtr + 24#64) dq vs) :=
  rfl

theorem ubfm_ite_true (a b : BitVec 64) :
    (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true then a else b) = a :=
  rfl

theorem off24_add8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (k * 24)) + 8#64 = base + BitVec.ofNat 64 (k * 24 + 8) := by
  rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]

theorem off24_add16 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (k * 24)) + 16#64 = base + BitVec.ofNat 64 (k * 24 + 16) := by
  rw [BitVec.add_assoc]; congr 1; simp [BitVec.ofNat_add]

abbrev ptrOfNeZero {p : BitVec 64} (_ : p ≠ 0#64) : BitVec 64 := p

/-- Callee-saved SIMD low-64-bit tuple `d8 .. d15`, insensitive to GPR and `v0 .. v7` updates. -/
abbrev d8To15 (r : MachineRegs) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (r.simd.v8.truncate 64, r.simd.v9.truncate 64, r.simd.v10.truncate 64, r.simd.v11.truncate 64,
   r.simd.v12.truncate 64, r.simd.v13.truncate 64, r.simd.v14.truncate 64, r.simd.v15.truncate 64)

theorem d8To15_of_cs {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    d8To15 post = d8To15 pre :=
  Prod.ext h.d8_eq (Prod.ext h.d9_eq (Prod.ext h.d10_eq (Prod.ext h.d11_eq
    (Prod.ext h.d12_eq (Prod.ext h.d13_eq (Prod.ext h.d14_eq h.d15_eq))))))

theorem cs_of_d8To15 {pre post : MachineRegs} (hd : d8To15 post = d8To15 pre)
    (hx19 : post.x19 = pre.x19 := by rfl) (hx20 : post.x20 = pre.x20 := by rfl)
    (hx21 : post.x21 = pre.x21 := by rfl) (hx22 : post.x22 = pre.x22 := by rfl)
    (hx23 : post.x23 = pre.x23 := by rfl) (hx24 : post.x24 = pre.x24 := by rfl)
    (hx25 : post.x25 = pre.x25 := by rfl) (hx26 : post.x26 = pre.x26 := by rfl)
    (hx27 : post.x27 = pre.x27 := by rfl) (hx28 : post.x28 = pre.x28 := by rfl)
    (hx29 : post.x29 = pre.x29 := by rfl) (hsp : post.sp = pre.sp := by rfl) :
    CalleeSavedPreserved pre post :=
  ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
   congrArg (·.1) hd, congrArg (·.2.1) hd, congrArg (·.2.2.1) hd, congrArg (·.2.2.2.1) hd,
   congrArg (·.2.2.2.2.1) hd, congrArg (·.2.2.2.2.2.1) hd,
   congrArg (·.2.2.2.2.2.2.1) hd, congrArg (·.2.2.2.2.2.2.2) hd⟩

private theorem sp_scratch_add16 (spFrame : BitVec 64) :
    (spFrame + 0x28#64) + 16#64 = spFrame + 0x38#64 := by
  rw [BitVec.add_assoc]; rfl

theorem uninit24_split_slot (outerBuf : BitVec 64) (k : Nat) :
    ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 =
      (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 16 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24 + 16)) 8) := by
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
    show BitVec.ofNat 64 16 = 16#64 from rfl, off24_add16 outerBuf k]

set_option maxHeartbeats 300000 in
private theorem dec_outer_bucket_last {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat) (selfPtr outPtr outerBuf spFrame : BitVec 64)
    (allocSN stackCap : Nat) (postGoal : BitVec 64 → SepProp)
    (hven_a4 : pl.veneerAt polyDecoderIntoPbAtom.id 0xa4 = none)
    (hven_b0 : pl.veneerAt polyDecoderIntoPbAtom.id 0xb0 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hstack_cap : allocSN ≤ stackCap) (houter_bnd : outerBuf.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0)
    (hsp_scratch_bnd : (spFrame + 0x28#64).toNat + 24 ≤ 2 ^ 64)
    (s : SortedSetPt) (k physCur slotsCur : Nat) (frameR : SepProp) (rb_cur : MachineRegs)
    (hk16 : k + ([] : List SortedSetPt).length + 1 = 16)
    (hmax : ∀ b ∈ [s], b.vec.length * 4 ≤ maxReq)
    (hphys : intoPbCostGen allocPhys (decIntoPbReqs [s]) ≤ physCur)
    (hslots : intoPbCostGen allocSlots (decIntoPbReqs [s]) ≤ slotsCur)
    (hx19 : rb_cur.x19 = selfPtr) (hx20 : rb_cur.x20 = outPtr)
    (hx22 : rb_cur.x22 = BitVec.ofNat 64 k) (hx23 : rb_cur.x23 = 24#64)
    (hx24 : rb_cur.x24 = 1#64) (hx29 : rb_cur.x29 = spFrame + 0x40#64)
    (hsp_eq : rb_cur.sp = spFrame)
    (hdone : ∀ rb_done : MachineRegs,
      CalleeSavedPreserved
        { rb_cur with
          x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
          x22 := 16#64, x23 := 24#64, x24 := 1#64,
          x25 := rb_done.x25, x26 := rb_done.x26, x27 := rb_done.x27,
          x29 := spFrame + 0x40#64, sp := spFrame }
        rb_done →
      Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0x148)
        (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗
          ptsToUninit (spFrame + 0x28#64) 24 ∗
          SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full [s] ∗
          SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
            ([s].map (fun b => b.vec.flatMap Pt.serialize)) ∗
          Heap (physCur - intoPbCostGen allocPhys (decIntoPbReqs [s]))
            (slotsCur - intoPbCostGen allocSlots (decIntoPbReqs [s])) ∗ frameR)
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0x94)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
        ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
        ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (spFrame + 0x28#64) 24 ∗
        SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full [s] ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) ((([] : List SortedSetPt).length + 1) * 24) ∗
        Heap physCur slotsCur ∗ frameR)
      postGoal := by
  dsimp only [List.length_nil] at hk16 ⊢
  have hk_val : k = 15 := by omega
  subst hk_val
  have hrb_eq : rb_cur = { rb_cur with
      x19 := selfPtr, x20 := outPtr, x22 := 15#64,
      x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } := by
    cases rb_cur; dsimp only at *; subst hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq; rfl
  rw [hrb_eq]; clear hrb_eq hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq hk16
  simp only [SortedSetSliceOwn, sepConj_emp]
  have hpull_s :
      (ctx ∗ regsOwn { rb_cur with
          x19 := selfPtr, x20 := outPtr, x22 := 15#64,
          x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } ∗
        StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
        ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 15) ∗
        ptsToUninit (spFrame + 0x28#64) 24 ∗
        SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (15 * 24)) .full s ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (15 * 24)) ((0 + 1) * 24) ∗
        Heap physCur slotsCur ∗ frameR) =
      (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (15 * 24)) .full s ∗
        (ctx ∗ regsOwn { rb_cur with
            x19 := selfPtr, x20 := outPtr, x22 := 15#64,
            x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } ∗
          StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (spFrame + 0x10#64) .full 15#64 ∗ ptsToUninit (spFrame + 0x28#64) 24 ∗
          ptsToUninit (outerBuf + 360#64) 24 ∗ Heap physCur slotsCur ∗ frameR)) := by sep_perm
  rw [hpull_s]; clear hpull_s
  unfold SortedSetPtOwn SpqrFlatVecOwn; simp only [↓reduceIte]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_s => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun srcBuf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hhdr_s, _, hle_s, hcap_s63, hreq_s63, hne_s, hal_s, hbnd_s⟩ => ?_
  have hdiv4 : (ptListLeBytes s.vec).length / 4 = s.vec.length := by rw [ptListLeBytes_length]; omega
  rw [hdiv4] at hle_s ⊢
  have hmax_s : s.vec.length * 4 ≤ maxReq := hmax s (List.Mem.head _)
  have hslot_out_bnd := outer_slot_bnd24 houter_bnd (k := 15) (by decide)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb_cur with
        x19 := selfPtr, x20 := outPtr, x22 := 15#64,
        x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } ∗
      StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
      ptsToU64 (spFrame + 0x10#64) .full 15#64 ∗ ptsToUninit (spFrame + 0x28#64) 24 ∗
      ptsToU64 (selfPtr + 360#64) .full (BitVec.ofNat 64 cap_s) ∗
      ptsToU64 (selfPtr + 368#64) .full srcBuf ∗
      ptsToU64 (selfPtr + 376#64) .full (BitVec.ofNat 64 s.vec.length) ∗
      (if cap_s = 0 then emp
       else ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
         ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap_s - s.vec.length) * 4) ∗
         Block srcBuf (cap_s * 4)) ∗
      ptsToUninit (outerBuf + 360#64) 24 ∗ Heap physCur slotsCur ∗ frameR)
    (by
      have ha8 : (selfPtr + 360#64) + 8#64 = selfPtr + 368#64 := by rw [BitVec.add_assoc]; rfl
      have ha16 : (selfPtr + 360#64) + 16#64 = selfPtr + 376#64 := by rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (15 * 24) = 360#64 from rfl, ha8, ha16]; sep_perm) ?_
  sym_steps
  sym_branch hcbz_n
  · have hn0 : s.vec.length = 0 := (cap_ofNat64_eq_zero_iff (by clear hdone hhdr_s; omega)).mp hcbz_n
    have hs_nil : s.vec = [] := List.eq_nil_of_length_eq_zero hn0
    sym_steps to 0x148
    refine bupd_rest
      (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
        ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗ ptsToUninit (spFrame + 0x28#64) 24 ∗
        SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (15 * 24)) .full [s] ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (15 * 24)) .full
          ([s].map (fun b => b.vec.flatMap Pt.serialize)) ∗
        Heap (physCur - intoPbCostGen allocPhys (decIntoPbReqs [s]))
          (slotsCur - intoPbCostGen allocSlots (decIntoPbReqs [s])) ∗ frameR) ?_ (hdone _ (by constructor <;> rfl))
    have hrec24 := reclaim_hdr24_at (spFrame + 0x28#64) 0#64 1#64 0#64 hsp_scratch_bnd
    have hout_bv :
        (ptsToU64 (outerBuf + 360#64) .full 0#64 ∗ ptsToU64 ((outerBuf + 360#64) + 8#64) .full 1#64 ∗
          ptsToU64 ((outerBuf + 360#64) + 16#64) .full 0#64) ⊢
          SpqrByteVecOwn Block (outerBuf + 360#64) .full [] := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      simp only [List.length_nil, ↓reduceIte]
      refine pure_sepConj_intro_left
        ⟨hslot_out_bnd, Nat.le_refl 0, by decide, by decide, by change 1 + 0 ≤ 2 ^ 64; decide⟩ (by sep_perm)
    have hsrc_fold :
        (ptsToU64 (selfPtr + 360#64) .full (BitVec.ofNat 64 cap_s) ∗
          ptsToU64 (selfPtr + 368#64) .full srcBuf ∗ ptsToU64 (selfPtr + 376#64) .full 0#64 ∗
          (if cap_s = 0 then emp
           else ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
             ptsToUninit (srcBuf + BitVec.ofNat 64 (0 * 4)) ((cap_s - 0) * 4) ∗
             Block srcBuf (cap_s * 4))) ⊢ SortedSetPtOwn Block (selfPtr + 360#64) .full s := by
      unfold SortedSetPtOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap_s)
      refine Entails.trans ?_ (sepExists_intro _ srcBuf)
      rw [ptListLeBytes_length, hn0]; simp only [Nat.zero_mul, Nat.zero_div, ↓reduceIte]
      have ha8 : (selfPtr + 360#64) + 8#64 = selfPtr + 368#64 := by rw [BitVec.add_assoc]; rfl
      have ha16 : (selfPtr + 360#64) + 16#64 = selfPtr + 376#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha8, ha16]
      refine pure_sepConj_intro_left ⟨hhdr_s, trivial, Nat.zero_le _, hcap_s63, hreq_s63,
        hne_s, hal_s, hbnd_s⟩ (by sep_perm)
    have hmap_nil : [s].map (fun b => b.vec.flatMap Pt.serialize) = [[]] := by simp [hs_nil]
    have hreqs_nil : decIntoPbReqs [s] = [0] := by simp [decIntoPbReqs, hs_nil]
    rw [hmap_nil, hreqs_nil]
    simp only [intoPbCostGen, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
      SortedSetSliceOwn, SpqrByteVecSliceOwn, show BitVec.ofNat 64 (15 * 24) = 360#64 from rfl]
    rw [hn0, show (0#64 : BitVec 64) <<< 2 = 0#64 from rfl, out_q0_split]
    change _ ⊢ _; sep_rw [hrec24, hout_bv, hsrc_fold]; sep_frame
  · have hn_ne : s.vec.length ≠ 0 := by intro h0; simp [h0] at hcbz_n
    have hcap_s_ne : cap_s ≠ 0 := by clear hdone hhdr_s; omega
    obtain ⟨p0, ps_rest, hvec_eq⟩ : ∃ p0 ps_rest, s.vec = p0 :: ps_rest := by
      cases h : s.vec with
      | nil => exact absurd (congrArg List.length h) hn_ne
      | cons x xs => exact ⟨x, xs, rfl⟩
    simp only [hcap_s_ne, ↓reduceIte]
    have _hv1 := hven_a4; have _hv2 := hven_b0
    sym_call hshim_ok
    have hcs1 := ‹CalleeSavedPreserved _ _›
    sym_steps
    rw [ubfm_ite_true, bv_lsl2_eq (by clear hdone hhdr_s; omega : s.vec.length * 4 < 2 ^ 63)]
    have hreq_toNat := bv_lsl2_toNat (n := s.vec.length) (by clear hdone hhdr_s; omega)
    have hreq_ne0 : s.vec.length * 4 ≠ 0 := by clear hdone hhdr_s; omega
    simp only [decIntoPbReqs, List.map_cons, List.map_nil, intoPbCostGen,
      hreq_ne0, ↓reduceIte, Nat.add_zero] at hphys hslots
    have halloc_pre :
        1 ≤ (BitVec.ofNat 64 (s.vec.length * 4)).toNat ∧
          (BitVec.ofNat 64 (s.vec.length * 4)).toNat ≤ maxReq ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧
          (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (s.vec.length * 4)).toNat ∧
          allocPhys (BitVec.ofNat 64 (s.vec.length * 4)).toNat ≤ physCur ∧
          allocSlots (BitVec.ofNat 64 (s.vec.length * 4)).toNat ≤ slotsCur := by
      rw [hreq_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact ⟨by clear hdone hhdr_s; omega, hmax_s, by decide, by clear hdone hhdr_s; omega, hphys, hslots⟩
    have halloc_s := halloc_ok physCur slotsCur
    sym_call halloc_s
    have hcs2 := ‹CalleeSavedPreserved _ _›
    rw [hreq_toNat]
    sym_branch hcbz_oom
    · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_pure_4th fun ⟨hne_in, _hal16_in, _huva_in, hbnd_in⟩ => ?_
      let innerBuf := ptrOfNeZero hne_in
      sym_steps to 0xcc
      have hn_eq : s.vec.length = 0 + ps_rest.length + 1 := by rw [hvec_eq, List.length_cons, Nat.zero_add]
      apply mono_rest
      · apply (dec_inner_pt_loop selfPtr outPtr srcBuf innerBuf spFrame 15 postGoal hcode hsp_frame ps_rest p0 0
          (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
            ptsToU64 (spFrame + 0x10#64) .full 15#64 ∗
            ptsToU64 (selfPtr + 360#64) .full (BitVec.ofNat 64 cap_s) ∗
            ptsToU64 (selfPtr + 368#64) .full srcBuf ∗
            ptsToU64 (selfPtr + 376#64) .full (BitVec.ofNat 64 s.vec.length) ∗
            ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap_s - s.vec.length) * 4) ∗
            Block srcBuf (cap_s * 4) ∗ Block innerBuf (s.vec.length * 4) ∗
            ptsToUninit (outerBuf + 360#64) 24 ∗
            Heap (physCur - allocPhys (s.vec.length * 4))
              (slotsCur - allocSlots (s.vec.length * 4)) ∗ frameR))
        · clear hdone hhdr_s; omega
        · clear hdone hhdr_s; omega
        · rw [← hn_eq]; exact hbnd_in
        · rfl
        · rfl
        · rfl
        · rfl
        · change srcBuf + 2#64 = (srcBuf + 0#64) + 2#64; rw [BitVec.add_zero]
        · rfl
        · rfl
        · rfl
        · dsimp only; rw [hn_eq, Nat.zero_add]
        · rfl
        · rfl
        · intro rb_loop hcs_loop
          rw [← callee_saved_regs_eq hcs_loop]
          sym_steps to 0x148
          have hd1 := d8To15_of_cs hcs1
          have hd2 := d8To15_of_cs hcs2
          have hdl := d8To15_of_cs hcs_loop
          have hd_last := hdl.trans (hd2.trans hd1)
          refine bupd_rest
            (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
              ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗ ptsToUninit (spFrame + 0x28#64) 24 ∗
              SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (15 * 24)) .full [s] ∗
              SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (15 * 24)) .full
                ([s].map (fun b => b.vec.flatMap Pt.serialize)) ∗
              Heap (physCur - intoPbCostGen allocPhys (decIntoPbReqs [s]))
                (slotsCur - intoPbCostGen allocSlots (decIntoPbReqs [s])) ∗ frameR) ?_
            (hdone _ (cs_of_d8To15 hd_last))
          have hrec24 := reclaim_scratch24 spFrame
            (BitVec.ofNat 64 (s.vec.length * 4)) innerBuf (BitVec.ofNat 64 (s.vec.length * 4)) hsp_scratch_bnd
          have hout_bv :
              (ptsToU64 (outerBuf + 360#64) .full (BitVec.ofNat 64 (s.vec.length * 4)) ∗
                ptsToU64 ((outerBuf + 360#64) + 8#64) .full innerBuf ∗
                ptsToU64 ((outerBuf + 360#64) + 16#64) .full (BitVec.ofNat 64 (s.vec.length * 4)) ∗
                ptsTo innerBuf .full (s.vec.flatMap Pt.serialize) ∗ Block innerBuf (s.vec.length * 4)) ⊢
                SpqrByteVecOwn Block (outerBuf + 360#64) .full (s.vec.flatMap Pt.serialize) := by
            unfold SpqrByteVecOwn
            refine Entails.trans ?_ (sepExists_intro _ (s.vec.length * 4))
            refine Entails.trans ?_ (sepExists_intro _ innerBuf)
            have hfl_len := flatMap_ptSerialize_length s.vec; rw [hfl_len]
            simp only [hreq_ne0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
            refine pure_sepConj_intro_left
              ⟨hslot_out_bnd, Nat.le_refl _, by clear hdone hhdr_s; omega, hne_in, hbnd_in⟩ (by sep_perm)
          have hsrc_fold :
              (ptsToU64 (selfPtr + 360#64) .full (BitVec.ofNat 64 cap_s) ∗
                ptsToU64 (selfPtr + 368#64) .full srcBuf ∗
                ptsToU64 (selfPtr + 376#64) .full (BitVec.ofNat 64 s.vec.length) ∗
                ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
                ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap_s - s.vec.length) * 4) ∗
                Block srcBuf (cap_s * 4)) ⊢ SortedSetPtOwn Block (selfPtr + 360#64) .full s := by
            unfold SortedSetPtOwn SpqrFlatVecOwn
            refine Entails.trans ?_ (sepExists_intro _ cap_s)
            refine Entails.trans ?_ (sepExists_intro _ srcBuf)
            have hpl_len := ptListLeBytes_length s.vec
            have hpl_div : (ptListLeBytes s.vec).length / 4 = s.vec.length := by
              rw [hpl_len]; clear hdone hhdr_s; omega
            rw [hpl_div]; simp only [hcap_s_ne, ↓reduceIte]
            have ha8 : (selfPtr + 360#64) + 8#64 = selfPtr + 368#64 := by rw [BitVec.add_assoc]; rfl
            have ha16 : (selfPtr + 360#64) + 16#64 = selfPtr + 376#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha8, ha16]
            refine pure_sepConj_intro_left ⟨hhdr_s, hpl_len, hle_s, hcap_s63, hreq_s63,
              hne_s, hal_s, hbnd_s⟩ (by sep_perm)
          simp only [decIntoPbReqs, List.map_cons, List.map_nil, intoPbCostGen,
            hreq_ne0, ↓reduceIte, Nat.add_zero, SortedSetSliceOwn, SpqrByteVecSliceOwn,
            Nat.zero_mul, BitVec.add_zero,
            show BitVec.ofNat 64 (15 * 24) = 360#64 from rfl]
          rw [← hn_eq, ← hvec_eq, out_q0_split]
          sep_rw [hrec24, hout_bv, hsrc_fold]; sep_frame
      · have hsp38 : ptsTo ((spFrame + 0x28#64) + 16#64) .full (leBytes64 0#64) =
            ptsToU64 (spFrame + 0x38#64) .full (BitVec.ofNat 64 (0 * 4)) := by
          rw [sp_scratch_add16]; rfl
        rw [hsp38, ← hn_eq, hvec_eq]
        simp only [Nat.zero_mul, BitVec.add_zero]; sep_perm

set_option maxHeartbeats 300000 in
/-- Outer 16-bucket `SortedSet<Pt>` serialization loop (`0x94 .. 0x90 -> 0x148`) of `PolyDecoder::into_pb`. -/
theorem dec_outer_bucket_loop_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr outPtr outerBuf spFrame : BitVec 64) (allocSN stackCap : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hven_a4 : pl.veneerAt polyDecoderIntoPbAtom.id 0xa4 = none)
    (hven_b0 : pl.veneerAt polyDecoderIntoPbAtom.id 0xb0 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hstack_cap : allocSN ≤ stackCap)
    (houter_bnd : outerBuf.toNat + 384 ≤ 2 ^ 64)
    (hsp_frame : spFrame.toNat % 16 = 0)
    (hsp_scratch_bnd : (spFrame + 0x28#64).toNat + 24 ≤ 2 ^ 64) :
    ∀ (rest : List SortedSetPt) (s : SortedSetPt) (k physCur slotsCur : Nat)
      (frameR : SepProp) (rb_cur : MachineRegs),
      k + rest.length + 1 = 16 →
      (∀ b ∈ (s :: rest), b.vec.length * 4 ≤ maxReq) →
      intoPbCostGen allocPhys (decIntoPbReqs (s :: rest)) ≤ physCur →
      intoPbCostGen allocSlots (decIntoPbReqs (s :: rest)) ≤ slotsCur →
      rb_cur.x19 = selfPtr →
      rb_cur.x20 = outPtr →
      rb_cur.x22 = BitVec.ofNat 64 k →
      rb_cur.x23 = 24#64 →
      rb_cur.x24 = 1#64 →
      rb_cur.x29 = spFrame + 0x40#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
            x22 := 16#64, x23 := 24#64, x24 := 1#64,
            x25 := rb_done.x25, x26 := rb_done.x26, x27 := rb_done.x27,
            x29 := spFrame + 0x40#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0x148)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackCap ∗
            ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
            ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗
            ptsToUninit (spFrame + 0x28#64) 24 ∗
            SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: rest) ∗
            SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
              ((s :: rest).map (fun b => b.vec.flatMap Pt.serialize)) ∗
            Heap (physCur - intoPbCostGen allocPhys (decIntoPbReqs (s :: rest)))
              (slotsCur - intoPbCostGen allocSlots (decIntoPbReqs (s :: rest))) ∗
            frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderIntoPbAtom.id + BitVec.ofNat 64 0x94)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (spFrame + 0x28#64) 24 ∗
          SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full (s :: rest) ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) ((rest.length + 1) * 24) ∗
          Heap physCur slotsCur ∗
          frameR)
        postGoal := by
  intro rest
  induction rest with
  | nil =>
    intro s k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots
      hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq hdone
    exact dec_outer_bucket_last Heap Block maxReq allocPhys allocSlots selfPtr outPtr outerBuf spFrame allocSN stackCap postGoal
      hven_a4 hven_b0 hcode hshim_ok halloc_ok hstack_cap houter_bnd hsp_frame hsp_scratch_bnd
      s k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots
      hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq hdone
  | cons s' rest' ih =>
    intro s k physCur slotsCur frameR rb_cur hk16 hmax hphys hslots
      hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at hk16 ⊢
    have hk_lt16 : k < 16 := by omega
    have hk1_lt16 : k + 1 < 16 := by omega
    have hrb_eq : rb_cur = { rb_cur with
        x19 := selfPtr, x20 := outPtr, x22 := BitVec.ofNat 64 k,
        x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx19 hx20 hx22 hx23 hx24 hx29 hsp_eq
    have hout_split := outer_split24 houter_bnd hk16
    have hslot_out_bnd := outer_slot_bnd24 houter_bnd hk_lt16
    have hmax_s : s.vec.length * 4 ≤ maxReq := hmax s (List.Mem.head _)
    have hmax_rest : ∀ b ∈ (s' :: rest'), b.vec.length * 4 ≤ maxReq :=
      fun b hb => hmax b (List.Mem.tail _ hb)
    have hne16 := k_ne_16_of_lt hk_lt16
    rw [hout_split, sortedSetSliceOwn_cons, slot_off24_next selfPtr k]
    have hpull_s :
        (ctx ∗ regsOwn { rb_cur with
            x19 := selfPtr, x20 := outPtr, x22 := BitVec.ofNat 64 k,
            x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } ∗
          StackBelow spFrame stackCap ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
          ptsToUninit (spFrame + 0x28#64) 24 ∗
          (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
            SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest')) ∗
          (ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24)) ∗
          Heap physCur slotsCur ∗ frameR) =
        (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
          (ctx ∗ regsOwn { rb_cur with
              x19 := selfPtr, x20 := outPtr, x22 := BitVec.ofNat 64 k,
              x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } ∗
            StackBelow spFrame stackCap ∗
            ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
            ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
            ptsToUninit (spFrame + 0x28#64) 24 ∗
            SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
            Heap physCur slotsCur ∗ frameR)) := by sep_perm
    rw [hpull_s]; clear hpull_s
    unfold SortedSetPtOwn SpqrFlatVecOwn
    simp only [↓reduceIte]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_s => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun srcBuf => ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hhdr_s, _, hle_s, hcap_s63, hreq_s63, hne_s, hal_s, hbnd_s⟩ => ?_
    have hdiv4 : (ptListLeBytes s.vec).length / 4 = s.vec.length := by
      rw [ptListLeBytes_length]; clear ih hdone hhdr_s; omega
    rw [hdiv4] at hle_s ⊢
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn { rb_cur with
          x19 := selfPtr, x20 := outPtr, x22 := BitVec.ofNat 64 k,
          x23 := 24#64, x24 := 1#64, x29 := spFrame + 0x40#64, sp := spFrame } ∗
        StackBelow spFrame stackCap ∗
        ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
        ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
        ptsToUninit (spFrame + 0x28#64) 24 ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
        ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
        ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 s.vec.length) ∗
        (if cap_s = 0 then emp
         else ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
           ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap_s - s.vec.length) * 4) ∗
           Block srcBuf (cap_s * 4)) ∗
        SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
        Heap physCur slotsCur ∗ frameR)
      (by sep_perm) ?_
    sym_step
    rw [bv_mul24_eq k]
    generalize hsl : selfPtr + BitVec.ofNat 64 (k * 24) = srcSlot
    sym_steps
    sym_branch hcbz_n
    · have hn0 : s.vec.length = 0 :=
        (cap_ofNat64_eq_zero_iff (by clear ih hdone hhdr_s; omega)).mp hcbz_n
      have hs_nil : s.vec = [] := List.eq_nil_of_length_eq_zero hn0
      sym_steps
      sym_branch hbne16
      · sym_step; sym_step; sym_step; sym_step
        rw [bv_mul24_eq k, k_succ_eq k]
        generalize hout : outerBuf + BitVec.ofNat 64 (k * 24) = outSlot
        sym_steps to 0x90
        sym_branch hbeq16
        · exfalso; rw [k_ne_16_of_lt hk1_lt16] at hbeq16; exact Bool.noConfusion hbeq16
        · subst hsl hout
          refine bupd_rest
            (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
              ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 (k + 1)) ∗
              ptsToUninit (spFrame + 0x28#64) 24 ∗
              SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
              Heap physCur slotsCur ∗
              (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
                SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full [] ∗ frameR)) ?_ ?_
          · have hrec24 := reclaim_hdr24_at (spFrame + 0x28#64) 0#64 1#64 0#64 hsp_scratch_bnd
            have hout_bv :
                (ptsToU64 (outerBuf + BitVec.ofNat 64 (k * 24)) .full 0#64 ∗
                  ptsToU64 ((outerBuf + BitVec.ofNat 64 (k * 24)) + 8#64) .full 1#64 ∗
                  ptsToU64 ((outerBuf + BitVec.ofNat 64 (k * 24)) + 16#64) .full 0#64) ⊢
                  SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full [] := by
              unfold SpqrByteVecOwn
              refine Entails.trans ?_ (sepExists_intro _ 0)
              refine Entails.trans ?_ (sepExists_intro _ 1#64)
              simp only [List.length_nil, ↓reduceIte]
              refine pure_sepConj_intro_left
                ⟨hslot_out_bnd, Nat.le_refl 0, by decide, by decide, by change 1 + 0 ≤ 2 ^ 64; decide⟩ (by sep_perm)
            have hsrc_fold :
                (ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
                  ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
                  ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full 0#64 ∗
                  (if cap_s = 0 then emp
                   else ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
                     ptsToUninit (srcBuf + BitVec.ofNat 64 (0 * 4)) ((cap_s - 0) * 4) ∗
                     Block srcBuf (cap_s * 4))) ⊢
                  SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s := by
              unfold SortedSetPtOwn SpqrFlatVecOwn
              refine Entails.trans ?_ (sepExists_intro _ cap_s)
              refine Entails.trans ?_ (sepExists_intro _ srcBuf)
              rw [ptListLeBytes_length, hn0]; simp only [Nat.zero_mul, Nat.zero_div, ↓reduceIte]
              refine pure_sepConj_intro_left ⟨hhdr_s, trivial, Nat.zero_le _, hcap_s63, hreq_s63,
                hne_s, hal_s, hbnd_s⟩ (by sep_perm)
            rw [hn0, show (0#64 : BitVec 64) <<< 2 = 0#64 from rfl, out_q0_split, k_succ_eq k]
            change _ ⊢ _; sep_rw [hrec24, hout_bv, hsrc_fold]; sep_frame
          · simp only [decIntoPbReqs, List.map_cons, hs_nil, List.length_nil, Nat.zero_mul,
              intoPbCostGen, ↓reduceIte, Nat.zero_add] at hphys hslots
            refine ih s' (k + 1) physCur slotsCur
              (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
                SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full [] ∗ frameR)
              _ (by clear ih hdone hhdr_s; omega) hmax_rest hphys hslots
              rfl rfl rfl rfl rfl rfl rfl ?_
            intro rb_done hcs_done
            refine mono_rest (hdone rb_done (by cases hcs_done; constructor <;> first | rfl | simp only [*])) ?_
            simp only [decIntoPbReqs, List.map_cons, hs_nil, List.length_nil, Nat.zero_mul,
              intoPbCostGen, ↓reduceIte, Nat.zero_add, List.flatMap_nil]
            rw [sortedSetSliceOwn_cons _ _ _ s, spqrByteVecSliceOwn_cons _ _ _ [],
              slot_off24_next selfPtr k, slot_off24_next outerBuf k]; sep_perm
      · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
    · have hn_ne : s.vec.length ≠ 0 := by intro h0; simp [h0] at hcbz_n
      have hcap_s_ne : cap_s ≠ 0 := by clear ih hdone hhdr_s; omega
      obtain ⟨p0, ps_rest, hvec_eq⟩ : ∃ p0 ps_rest, s.vec = p0 :: ps_rest := by
        cases h : s.vec with
        | nil => exact absurd (congrArg List.length h) hn_ne
        | cons x xs => exact ⟨x, xs, rfl⟩
      simp only [hcap_s_ne, ↓reduceIte]
      have _hv1 := hven_a4; have _hv2 := hven_b0
      sym_call hshim_ok
      have hcs1 := ‹CalleeSavedPreserved _ _›
      sym_steps
      rw [ubfm_ite_true, bv_lsl2_eq (by clear ih hdone hhdr_s; omega : s.vec.length * 4 < 2 ^ 63)]
      have hreq_toNat := bv_lsl2_toNat (n := s.vec.length) (by clear ih hdone hhdr_s; omega)
      have hreq_ne0 : s.vec.length * 4 ≠ 0 := by clear ih hdone hhdr_s; omega
      simp only [decIntoPbReqs, List.map_cons, intoPbCostGen,
        hreq_ne0, ↓reduceIte] at hphys hslots
      have halloc_pre :
          1 ≤ (BitVec.ofNat 64 (s.vec.length * 4)).toNat ∧
            (BitVec.ofNat 64 (s.vec.length * 4)).toNat ≤ maxReq ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (s.vec.length * 4)).toNat ∧
            allocPhys (BitVec.ofNat 64 (s.vec.length * 4)).toNat ≤ physCur ∧
            allocSlots (BitVec.ofNat 64 (s.vec.length * 4)).toNat ≤ slotsCur := by
        rw [hreq_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact ⟨by clear ih hdone hhdr_s; omega, hmax_s, by decide,
          by clear ih hdone hhdr_s; omega,
          by clear ih hdone hhdr_s; omega, by clear ih hdone hhdr_s; omega⟩
      have halloc_s := halloc_ok physCur slotsCur
      sym_call halloc_s
      have hcs2 := ‹CalleeSavedPreserved _ _›
      rw [hreq_toNat]
      sym_branch hcbz_oom
      · simp only [beq_iff_eq] at hcbz_oom; simp only [hcbz_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · refine reaches_pure_4th fun ⟨hne_in, _hal16_in, _huva_in, hbnd_in⟩ => ?_
        let innerBuf := ptrOfNeZero hne_in
        sym_steps to 0xcc; subst hsl
        have hn_eq : s.vec.length = 0 + ps_rest.length + 1 := by rw [hvec_eq, List.length_cons, Nat.zero_add]
        apply mono_rest
        · apply (dec_inner_pt_loop selfPtr outPtr srcBuf innerBuf spFrame k postGoal hcode hsp_frame ps_rest p0 0
            (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
              ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 k) ∗
              ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
              ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
              ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 s.vec.length) ∗
              ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap_s - s.vec.length) * 4) ∗
              Block srcBuf (cap_s * 4) ∗ Block innerBuf (s.vec.length * 4) ∗
              SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 (k * 24)) 24 ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
              Heap (physCur - allocPhys (s.vec.length * 4))
                (slotsCur - allocSlots (s.vec.length * 4)) ∗ frameR))
          · clear ih hdone hhdr_s; omega
          · clear ih hdone hhdr_s; omega
          · rw [← hn_eq]; exact hbnd_in
          · rfl
          · rfl
          · rfl
          · rfl
          · change srcBuf + 2#64 = (srcBuf + 0#64) + 2#64; rw [BitVec.add_zero]
          · rfl
          · rfl
          · rfl
          · dsimp only; rw [hn_eq, Nat.zero_add]
          · rfl
          · rfl
          · intro rb_loop hcs_loop
            rw [← callee_saved_regs_eq hcs_loop]
            sym_steps
            sym_branch hbne16
            · sym_step; sym_step; sym_step; sym_step
              rw [bv_mul24_eq k, k_succ_eq k]
              generalize hout : outerBuf + BitVec.ofNat 64 (k * 24) = outSlot
              sym_steps to 0x90
              sym_branch hbeq16
              · exfalso; rw [k_ne_16_of_lt hk1_lt16] at hbeq16; exact Bool.noConfusion hbeq16
              · subst hout
                refine bupd_rest
                  (StackBelow spFrame stackCap ∗ ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
                    ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 (k + 1)) ∗
                    ptsToUninit (spFrame + 0x28#64) 24 ∗
                    SortedSetSliceOwn Block (selfPtr + BitVec.ofNat 64 ((k + 1) * 24)) .full (s' :: rest') ∗
                    ptsToUninit (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) ((rest'.length + 1) * 24) ∗
                    Heap (physCur - allocPhys (s.vec.length * 4))
                      (slotsCur - allocSlots (s.vec.length * 4)) ∗
                    (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
                      SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
                        (s.vec.flatMap Pt.serialize) ∗ frameR)) ?_ ?_
                · have hrec24 := reclaim_scratch24 spFrame
                    (BitVec.ofNat 64 (s.vec.length * 4)) innerBuf (BitVec.ofNat 64 (s.vec.length * 4)) hsp_scratch_bnd
                  have hout_bv :
                      (ptsToU64 (outerBuf + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 (s.vec.length * 4)) ∗
                        ptsToU64 ((outerBuf + BitVec.ofNat 64 (k * 24)) + 8#64) .full innerBuf ∗
                        ptsToU64 ((outerBuf + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 (s.vec.length * 4)) ∗
                        ptsTo innerBuf .full (s.vec.flatMap Pt.serialize) ∗ Block innerBuf (s.vec.length * 4)) ⊢
                        SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
                          (s.vec.flatMap Pt.serialize) := by
                    unfold SpqrByteVecOwn
                    refine Entails.trans ?_ (sepExists_intro _ (s.vec.length * 4))
                    refine Entails.trans ?_ (sepExists_intro _ innerBuf)
                    have hfl_len := flatMap_ptSerialize_length s.vec; rw [hfl_len]
                    simp only [hreq_ne0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
                    refine pure_sepConj_intro_left
                      ⟨hslot_out_bnd, Nat.le_refl _, by clear ih hdone hhdr_s; omega, hne_in, hbnd_in⟩ (by sep_perm)
                  have hsrc_fold :
                      (ptsToU64 (selfPtr + BitVec.ofNat 64 (k * 24)) .full (BitVec.ofNat 64 cap_s) ∗
                        ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 8#64) .full srcBuf ∗
                        ptsToU64 ((selfPtr + BitVec.ofNat 64 (k * 24)) + 16#64) .full (BitVec.ofNat 64 s.vec.length) ∗
                        ptsTo srcBuf .full (ptListLeBytes s.vec) ∗
                        ptsToUninit (srcBuf + BitVec.ofNat 64 (s.vec.length * 4)) ((cap_s - s.vec.length) * 4) ∗
                        Block srcBuf (cap_s * 4)) ⊢
                        SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s := by
                    unfold SortedSetPtOwn SpqrFlatVecOwn
                    refine Entails.trans ?_ (sepExists_intro _ cap_s)
                    refine Entails.trans ?_ (sepExists_intro _ srcBuf)
                    have hpl_len := ptListLeBytes_length s.vec
                    have hpl_div : (ptListLeBytes s.vec).length / 4 = s.vec.length := by
                      rw [hpl_len]; clear ih hdone hhdr_s; omega
                    rw [hpl_div]; simp only [hcap_s_ne, ↓reduceIte]
                    refine pure_sepConj_intro_left
                      ⟨hhdr_s, hpl_len, hle_s, hcap_s63, hreq_s63, hne_s, hal_s, hbnd_s⟩ (by sep_perm)
                  simp only [Nat.zero_mul, BitVec.add_zero]
                  rw [← hn_eq, ← hvec_eq, out_q0_split, k_succ_eq k]
                  change _ ⊢ _; sep_rw [hrec24, hout_bv, hsrc_fold]; sep_frame
                · refine ih s' (k + 1)
                    (physCur - allocPhys (s.vec.length * 4))
                    (slotsCur - allocSlots (s.vec.length * 4))
                    (SortedSetPtOwn Block (selfPtr + BitVec.ofNat 64 (k * 24)) .full s ∗
                      SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full
                        (s.vec.flatMap Pt.serialize) ∗ frameR)
                    _ (by clear ih hdone hhdr_s; omega) hmax_rest
                    (by simp only [decIntoPbReqs, List.map_cons, intoPbCostGen]; clear ih hdone hhdr_s; omega)
                    (by simp only [decIntoPbReqs, List.map_cons, intoPbCostGen]; clear ih hdone hhdr_s; omega)
                    rfl rfl rfl rfl rfl rfl rfl ?_
                  intro rb_done hcs_done
                  have hd1 := d8To15_of_cs hcs1
                  have hd2 := d8To15_of_cs hcs2
                  have hdl := d8To15_of_cs hcs_loop
                  have hdd := d8To15_of_cs hcs_done
                  have hd := hdd.trans (hdl.trans (hd2.trans hd1))
                  refine mono_rest (hdone rb_done
                    (cs_of_d8To15 hd
                      (hx19 := hcs_done.x19_eq) (hx20 := hcs_done.x20_eq)
                      (hx22 := hcs_done.x22_eq) (hx23 := hcs_done.x23_eq)
                      (hx24 := hcs_done.x24_eq) (hx28 := hcs_done.x28_eq)
                      (hx29 := hcs_done.x29_eq) (hsp := hcs_done.sp_eq))) ?_
                  simp only [decIntoPbReqs, List.map_cons, intoPbCostGen,
                    hreq_ne0, ↓reduceIte, Nat.sub_sub]
                  rw [sortedSetSliceOwn_cons _ _ _ s,
                    spqrByteVecSliceOwn_cons _ _ _ (s.vec.flatMap Pt.serialize),
                    slot_off24_next selfPtr k, slot_off24_next outerBuf k]; sep_perm
            · exfalso; simp only [bne_eq_false_iff_eq] at hbne16; exact (beq_eq_false_iff_ne.mp hne16) hbne16
        · have hsp38 : ptsTo ((spFrame + 0x28#64) + 16#64) .full (leBytes64 0#64) =
              ptsToU64 (spFrame + 0x38#64) .full (BitVec.ofNat 64 (0 * 4)) := by
            rw [sp_scratch_add16]; rfl
          rw [hsp38, ← hn_eq, hvec_eq]
          simp only [Nat.zero_mul, BitVec.add_zero]; sep_perm

end LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop
