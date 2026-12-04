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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Shared `Vec<Vec<u8>>` Push & Scratch `Vec<u8>` Helpers (`ProtoMergePolyVec`)

Shared `AbiCallOk` wrapper `nested_byte_vec_grow_one_ok` for `RawVec<Vec<u8>>::grow_one`,
24-byte `SpqrByteVecOwn` header move / stack scratch error-dealloc lemmas, `spqrNestedByteVecOwn_push`,
and `mergeRepeatedBytes` / `mergeMessage` length-bound preservation lemmas in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsTo_nil ptsToU64 ptsToUninit emp emp_sepConj sepConj_assoc
  sepConj_mono_left sepConj_mono_right bupd_frame_r
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  length_leBytes64 length_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder PolynomialEncoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  checkWireType decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeVarint_length_lt
  decodeKey_length_lt mergeLoopBin mergeMessageBin mergeMessageBin_eq_proto_mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (extGrowOneVecU8Sym
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (relocatable_spqrByteVecSliceOwn
  spqrByteVecSliceOwn_append_singleton)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (spqrByteVecOwn_empty_of_hdr)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (spFrame_errOff)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (nestedByteVecGrowOneSpecU)

/-! ## 1. `MMAP_THRESHOLD`-Safe `growVecPhys` / `growVecSlots` Monotonicity & `grow_one` Wrapper -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide

theorem reallocPhysCost_le_growVecPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrProtoCodecDeps onExit pl ctx m)
    {req : Nat} (hreq : req ≤ 24 * rawVecGrowOneCap deps.maxVecCap) (hmin : 1081344 ≤ deps.growVecPhys) :
    reallocPhysCost req ≤ deps.growVecPhys := by
  unfold reallocPhysCost mallocPhysCost
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) hmin
  · simp only [hlt, ↓reduceIte]
    have hmax_ge : ¬ (24 * rawVecGrowOneCap deps.maxVecCap < MMAP_THRESHOLD) := by omega
    have hmono : Arm64.Process.pageAlignUp (req + 20) + 16384 ≤
        reallocPhysCost (24 * rawVecGrowOneCap deps.maxVecCap) := by
      unfold reallocPhysCost mallocPhysCost; simp only [hmax_ge, ↓reduceIte]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    exact Nat.le_trans hmono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem reallocSlotsCost_le_growVecSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (req : Nat) (hmin : 36 ≤ deps.growVecSlots) : reallocSlotsCost req ≤ deps.growVecSlots := by
  have h32 : mallocSlotsCost req ≤ 32 := by unfold mallocSlotsCost; split <;> omega
  unfold reallocSlotsCost; omega

/-- Unified `AbiSpec` for `RawVec<Vec<u8>>::grow_one(hdrPtr @ x0)` when `len == cap`. -/
@[expose] def nestedByteVecGrowOneSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (pa sa growPhys growSlots stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecs.length * 24 ≤ 2 ^ 64 ∧ growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 vecs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    (if vecs.length = 0 then emp
     else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ block bufPtr (vecs.length * 24)) ∗ heap pa sa
  post := fun _ _ =>
    ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜vecs.length < newCap ∧ newCap * 24 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
        newPtr.toNat + newCap * 24 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (vecs.length * 24)) ((newCap - vecs.length) * 24) ∗
      block newPtr (newCap * 24) ∗ heap pa' sa'

@[simp] theorem nestedByteVecGrowOneSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (pa sa growPhys growSlots stackNeed : Nat) :
    (nestedByteVecGrowOneSpec heap block hdrPtr bufPtr vecs pa sa growPhys growSlots stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem nestedByteVecGrowOneSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (pa sa growPhys growSlots stackNeed : Nat) :
    (nestedByteVecGrowOneSpec heap block hdrPtr bufPtr vecs pa sa growPhys growSlots stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Exact-`newCap` `AbiCallOk` wrapper for `RawVec<Vec<u8>>::grow_one` covering both `cap = 0` and
`cap ≥ 1`. -/
theorem nested_byte_vec_grow_one_exact_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa : Nat)
    (hmax : vecs.length ≤ deps.maxVecCap) :
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (nestedByteVecGrowOneSpecU m.Heap m.Block hdrPtr bufPtr vecs pa sa
        deps.growVecPhys deps.growVecSlots (112 + Nat.max deps.allocStack deps.reallocStack)) := by
  cases vecs with
  | nil =>
    have hmp : mallocPhysCost (24 * 4) ≤ deps.growVecPhys := Nat.le_max_left _ _
    have hms : mallocSlotsCost (24 * 4) ≤ deps.growVecSlots := Nat.le_max_left _ _
    have h96_req : 24 * 4 ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
    refine AbiCallOk.conseq
      (spec := rawVecGrowOneFreshSpec m.Heap m.Block hdrPtr bufPtr 24 pa sa deps.allocStack)
      (by dsimp only [rawVecGrowOneFreshSpec, nestedByteVecGrowOneSpecU]
          exact Nat.add_le_add_left (Nat.le_max_left _ _) 112)
      (fun rb => ?_) (fun _ _ => ?_) (deps.grow_vec_fresh_ok hdrPtr bufPtr pa sa)
    · dsimp only [nestedByteVecGrowOneSpecU, rawVecGrowOneFreshSpec, List.length_nil]
      simp only [↓reduceIte, emp_sepConj]; apply pure_sepConj_elim_left
      rintro ⟨hx0, hhdr, _, _, hpa, hsa⟩
      exact pure_sepConj_intro_left ⟨hx0, by omega, h96_req, by omega, by omega⟩ Entails.rfl
    · dsimp only [nestedByteVecGrowOneSpecU, rawVecGrowOneFreshSpec, List.length_nil, rawVecGrowOneCap]
      apply sepExists_elim; intro newPtr; apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbnd96⟩
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost (24 * 4)))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost (24 * 4)))
      refine pure_sepConj_intro_left ⟨by decide, by decide, hnz, by omega, hbnd96, by omega, by omega⟩ ?_
      simp only [SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, Nat.sub_zero,
        show newPtr + BitVec.ofNat 64 0 = newPtr from BitVec.add_zero newPtr]
      exact Entails.rfl
  | cons v vs =>
    let oldCap := (v :: vs).length; let newCap := rawVecGrowOneCap oldCap
    have hold_pos : 1 ≤ oldCap := by simp [oldCap]
    have hcap_lt : oldCap < newCap := by
      dsimp only [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split_ifs <;> omega
    have hcap_mono : newCap ≤ rawVecGrowOneCap deps.maxVecCap := by
      dsimp only [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split_ifs <;> omega
    have hreq_max : 24 * newCap ≤ 24 * rawVecGrowOneCap deps.maxVecCap := Nat.mul_le_mul_left 24 hcap_mono
    have hnew_req : 24 * newCap ≤ MAX_MALLOC_REQ := Nat.le_trans hreq_max deps.h_maxVecCap_req
    have hnew63 : newCap * 24 < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact hnew_req) max_malloc_req_lt_pow63
    have hrp := reallocPhysCost_le_growVecPhys deps hreq_max hgrow_min.1
    have hrs := reallocSlotsCost_le_growVecSlots deps (24 * newCap) hgrow_min.2
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [nestedByteVecGrowOneSpecU]
    simp only [show (v :: vs).length ≠ 0 by simp, ↓reduceIte]
    refine Carbon.Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat + oldCap * 24 ≤ 2 ^ 64 ∧ deps.growVecPhys ≤ pa ∧ deps.growVecSlots ≤ sa⌝ ∗
      (SpqrByteVecSliceOwn m.Block bufPtr .full (v :: vs) ∗
        (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp (112 + Nat.max deps.allocStack deps.reallocStack) ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          m.Block bufPtr (oldCap * 24) ∗ m.Heap pa sa)))
      (Carbon.Reaches.pure_left fun ⟨hx0, hhdr, hbnz, hbbnd, hpa, hsa⟩ => ?_)
    refine Carbon.Reaches.mono_pre
      (sepConj_mono_left _ (relocatable_spqrByteVecSliceOwn m.Block (v :: vs) bufPtr hbbnd)) ?_
    rw [sepExists_sepConj_left]; refine Carbon.Reaches.exists_left fun elemBytes => ?_
    rw [sepExists_sepConj_left]; refine Carbon.Reaches.exists_left fun H => ?_
    refine Carbon.Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜elemBytes.length = oldCap * 24 ∧ ∀ dst : BitVec 64, dst.toNat + oldCap * 24 ≤ 2 ^ 64 →
          (ptsTo dst .full elemBytes ∗ H) ⊢ SpqrByteVecSliceOwn m.Block dst .full (v :: vs)⌝ ∗
      (H ∗ (ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp (112 + Nat.max deps.allocStack deps.reallocStack) ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsTo bufPtr .full elemBytes ∗ m.Block bufPtr (oldCap * 24) ∗ m.Heap pa sa)))
      (Carbon.Reaches.pure_left fun ⟨helem_len, hmk⟩ => ?_)
    have hmul_comm : 24 * oldCap = oldCap * 24 := Nat.mul_comm 24 oldCap
    have hcall := (AbiCallOk.frame H (deps.grow_vec_grow_ok hdrPtr bufPtr oldCap elemBytes pa sa)) rb
      (112 + Nat.max deps.allocStack deps.reallocStack) hsp
      (by dsimp only [AbiSpec.frame, rawVecGrowOneGrowSpec]; exact Nat.add_le_add_left (Nat.le_max_right _ _) 112)
    dsimp only [AbiSpec.frame, rawVecGrowOneGrowSpec] at hcall
    refine Carbon.Reaches.mono_pre ?_ (Carbon.ReachesAt.to_reaches hcall (Carbon.Reaches.exists_left fun rb' => ?_))
    · have huninit0 : ptsToUninit (bufPtr + BitVec.ofNat 64 elemBytes.length) (24 * oldCap - elemBytes.length) = emp := by
        rw [helem_len, hmul_comm, Nat.sub_self, ptsToUninit_zero]
      rw [huninit0, hmul_comm]
      have hpure_in : rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ bufPtr ≠ 0#64 ∧
          elemBytes.length ≤ oldCap * 24 ∧ 24 * newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (24 * newCap) ≤ pa ∧ reallocSlotsCost (24 * newCap) ≤ sa :=
        ⟨hx0, by omega, hold_pos, hbnz, by omega, hnew_req, by omega, by omega⟩
      refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ Carbon.regsOwn rb ∗ Carbon.StackBelow rb.sp (112 + Nat.max deps.allocStack deps.reallocStack) ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsTo bufPtr .full elemBytes ∗ emp ∗ m.Block bufPtr (oldCap * 24) ∗ m.Heap pa sa) ∗ H) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hpure_in Entails.rfl))))
    · refine Carbon.Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit rb.x30 _)
      apply pure_sepConj_elim_left; intro hcs
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
      refine pure_sepConj_intro_left hcs ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
      apply sepExists_elim; intro newPtr
      let pa' := pa - reallocPhysCost (24 * newCap) + freePhysRefund (24 * oldCap)
      let sa' := sa - reallocSlotsCost (24 * newCap)
      refine Entails.trans (by sep_perm : _ ⊢
        Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp (112 + Nat.max deps.allocStack deps.reallocStack) ∗
        (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + 24 * newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + 24 * newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
          (ptsTo newPtr .full elemBytes ∗ H) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 elemBytes.length) (24 * newCap - elemBytes.length) ∗
          m.Block newPtr (24 * newCap) ∗ m.Heap pa' sa')) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      apply pure_sepConj_elim_left; rintro ⟨hnz', hal16', _, hbnd_new⟩
      have hnew_comm : 24 * newCap = newCap * 24 := Nat.mul_comm 24 newCap
      have hsub_eq : 24 * newCap - elemBytes.length = (newCap - oldCap) * 24 := by
        rw [hnew_comm, helem_len, Nat.sub_mul]
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left ⟨hcap_lt, hnew63, hnz', by omega,
        by rw [← hnew_comm]; exact hbnd_new, by omega, by omega⟩ ?_
      rw [hsub_eq, helem_len, hnew_comm]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hmk newPtr (by omega))))

/-- Verified `AbiCallOk` wrapper for `RawVec<Vec<u8>>::grow_one` covering both `cap = 0` and `cap ≥ 1`. -/
theorem nested_byte_vec_grow_one_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa : Nat)
    (hmax : vecs.length ≤ deps.maxVecCap) :
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (nestedByteVecGrowOneSpec m.Heap m.Block hdrPtr bufPtr vecs pa sa
        deps.growVecPhys deps.growVecSlots (112 + Nat.max deps.allocStack deps.reallocStack)) := by
  refine AbiCallOk.conseq
    (spec := nestedByteVecGrowOneSpecU m.Heap m.Block hdrPtr bufPtr vecs pa sa
      deps.growVecPhys deps.growVecSlots (112 + Nat.max deps.allocStack deps.reallocStack))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (nested_byte_vec_grow_one_exact_ok deps hgrow_min hdrPtr bufPtr vecs pa sa hmax)
  dsimp only [nestedByteVecGrowOneSpecU, nestedByteVecGrowOneSpec]
  refine Entails.trans ?_ (sepExists_intro _ (rawVecGrowOneCap vecs.length))
  exact Entails.rfl

/-! ## 2. 160-Byte Stack Frame Slots, 24-Byte `SpqrByteVecOwn` Move, & `spqrNestedByteVecOwn_push` -/

theorem spFrame160_bounds {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : 160 ≤ sp.toNat) :
    (sp - 160#64).toNat % 16 = 0 ∧ (sp - 160#64).toNat + 160 ≤ 2 ^ 64 ∧
      ((sp - 160#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ ((sp - 160#64) + 32#64).toNat % 16 = 0 ∧
      ((sp - 160#64) + 32#64).toNat + 48 ≤ 2 ^ 64 ∧ ((sp - 160#64) + 32#64).toNat + 16 ≤ 2 ^ 64 ∧
      ((sp - 160#64) + 32#64).toNat + 10 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 160#64).toNat = sp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp)]; rfl
  have h8 : ((sp - 160#64) + 8#64).toNat = sp.toNat - 160 + 8 := by
    rw [BitVec.toNat_add, hsub]; have : (8#64).toNat = 8 := rfl; omega
  have herr := spFrame_errOff 160 32 hsp0 hsp
  exact ⟨by omega, by omega, by omega, herr.1, herr.2.1, herr.2.2.1, herr.2.2.2⟩

theorem errOff32_uninit_tail (spFrame : BitVec 64) (n : Nat) :
    ptsToUninit ((spFrame + 32#64) + BitVec.ofNat 64 n) (48 - n) =
      ptsToUninit (spFrame + BitVec.ofNat 64 (32 + n)) (48 - n) := by
  have h : (spFrame + 32#64) + BitVec.ofNat 64 n = spFrame + BitVec.ofNat 64 (32 + n) := by
    rw [BitVec.add_assoc, show 32#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 32 + BitVec.ofNat 64 n from rfl,
        ← BitVec.ofNat_add]
  rw [h]

theorem errOff32_box_to_uninit (spFrame boxPtr : BitVec 64) :
    (ptsToU64 (spFrame + 32#64) .full boxPtr ∗ ptsToUninit ((spFrame + 32#64) + 8#64) 40) ⊢
      |==> ptsToUninit (spFrame + 32#64) 48 := by
  have hu8 := ptsTo_uninit_of_full (spFrame + 32#64) (leBytes64 boxPtr)
  rw [length_leBytes64] at hu8
  rw [ptsToUninit_add (addr := spFrame + 32#64) (m := 8) (n := 40) (by decide)]
  exact Entails.trans (sepConj_mono_left _ hu8) (bupd_frame_r _ _)

theorem uninit80_split (spFrame : BitVec 64) :
    ptsToUninit spFrame 80 =
      (ptsToUninit spFrame 8 ∗ ptsToUninit (spFrame + 8#64) 24 ∗ ptsToUninit (spFrame + 32#64) 48) := by
  rw [ptsToUninit_add (m := 32) (n := 48) (by decide),
      ptsToUninit_add (m := 8) (n := 24) (by decide), sepConj_assoc]

theorem uninit80_join (spFrame : BitVec 64) :
    (ptsToUninit spFrame 8 ∗ ptsToUninit (spFrame + 8#64) 24 ∗
      ptsToUninit (spFrame + 32#64) 48) = ptsToUninit spFrame 80 := (uninit80_split spFrame).symm

theorem spqrByteVecOwn_empty_of_stp_str (block : BitVec 64 → Nat → SepProp) (spFrame : BitVec 64)
    (hb : (spFrame + 8#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + 8#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (spFrame + 24#64) .full (leBytes64 0#64)) ⊢ SpqrByteVecOwn block (spFrame + 8#64) .full [] := by
  have hsplit := ptsTo_append (addr := spFrame + 8#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by rw [length_leBytes64, length_leBytes64]; omega)
  have h8 : BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 := by rw [length_leBytes64]
  have h24 : (spFrame + 8#64) + 16#64 = spFrame + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [hsplit, h8, ← h24, sepConj_assoc]; exact spqrByteVecOwn_empty_of_hdr block (spFrame + 8#64) hb

theorem spqrByteVecOwn_empty_unpack (block : BitVec 64 → Nat → SepProp) (spFrame : BitVec 64) :
    SpqrByteVecOwn block (spFrame + 8#64) .full [] ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(spFrame + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 (spFrame + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (spFrame + 16#64) .full bufPtr ∗ ptsToU64 (spFrame + 24#64) .full 0#64 ∗
        (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb, _, hcap63, hnz, _⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hb, hcap63, hnz⟩ ?_
  have h16 : (spFrame + 8#64) + 8#64 = spFrame + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : (spFrame + 8#64) + 16#64 = spFrame + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, h24]; dsimp only [List.length_nil]
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact Entails.rfl
  · simp only [hc, ↓reduceIte, ptsTo_nil, emp_sepConj, Nat.sub_zero,
      show bufPtr + BitVec.ofNat 64 0 = bufPtr from BitVec.add_zero bufPtr]; exact Entails.rfl

theorem cap_eq_zero_of_cbz {cap : Nat} (hcap : cap < 2 ^ 63)
    (hbr : (BitVec.ofNat 64 cap == 0#64) = true) : cap = 0 := by
  have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 cap = 0#64 by simpa using hbr)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto

theorem cap_ne_zero_of_not_cbz {cap : Nat} (hbr : (BitVec.ofNat 64 cap == 0#64) = false) : cap ≠ 0 := by
  intro h0; subst h0; simp at hbr

theorem scratch24_hdr_to_uninit (spFrame : BitVec 64) (w0 w1 w2 : BitVec 64)
    (hb : (spFrame + 8#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 (spFrame + 8#64) .full w0 ∗ ptsToU64 (spFrame + 16#64) .full w1 ∗
      ptsToU64 (spFrame + 24#64) .full w2) ⊢ |==> ptsToUninit (spFrame + 8#64) 24 := by
  let p := spFrame + 8#64; have _ : p.toNat + 24 ≤ 2 ^ 64 := hb
  have hp16 : spFrame + 16#64 = p + 8#64 := by dsimp only [p]; rw [BitVec.add_assoc]; rfl
  have hp24 : spFrame + 24#64 = p + 16#64 := by dsimp only [p]; rw [BitVec.add_assoc]; rfl
  have h16 : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) = ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
    dsimp only [ptsToU64]; have ho8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 w0).length := by rw [length_leBytes64]
    rw [ho8]; exact (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1)
      (by rw [length_leBytes64, length_leBytes64]; omega)).symm
  have h24 : (ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    dsimp only [ptsToU64]
    have ho16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1).length := by
      rw [List.length_append, length_leBytes64, length_leBytes64]
    rw [ho16]; exact (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2)
      (by rw [List.length_append, length_leBytes64, length_leBytes64, length_leBytes64]; omega)).symm
  have hlen24 : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24 := by
    rw [List.length_append, List.length_append, length_leBytes64, length_leBytes64, length_leBytes64]
  rw [hp16, hp24]; change (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
    |==> ptsToUninit p 24
  rw [← sepConj_assoc, h16, h24]
  simpa [hlen24] using ptsTo_uninit_of_full p (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2)

theorem scratch24_q_u64_to_uninit (spFrame : BitVec 64) (q0 : BitVec 128) (w2 : BitVec 64)
    (_hb : (spFrame + 8#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + 8#64) .full (leBytes128 q0) ∗
      ptsTo (spFrame + 24#64) .full (leBytes64 w2)) ⊢ |==> ptsToUninit (spFrame + 8#64) 24 := by
  have h24_addr : spFrame + 24#64 = (spFrame + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ho16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (leBytes128 q0).length := by rw [length_leBytes128]
  have hjoin := (ptsTo_append (addr := spFrame + 8#64) (dq := .full) (bs1 := leBytes128 q0) (bs2 := leBytes64 w2)
    (by rw [length_leBytes128, length_leBytes64]; omega)).symm
  have hlen : (leBytes128 q0 ++ leBytes64 w2).length = 24 := by rw [List.length_append, length_leBytes128, length_leBytes64]
  rw [h24_addr, ho16, hjoin]; simpa [hlen] using ptsTo_uninit_of_full (spFrame + 8#64) (leBytes128 q0 ++ leBytes64 w2)

/-- Unpacks `SpqrByteVecOwn` at `spFrame + 8` into `leBytes128 q0` (`ldur q0`) and `leBytes64` (`ldr x9`). -/
theorem spqrByteVecOwn_unpack_q_u64 (block : BitVec 64 → Nat → SepProp)
    (spFrame : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block (spFrame + 8#64) .full bs ⊢
      ∃ₛ q0 : BitVec 128, ∃ₛ wLen : BitVec 64, ∃ₛ B : SepProp,
        ⌜(∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 q0) ∗ ptsTo (dst + 16#64) .full (leBytes64 wLen) ∗ B) ⊢
            SpqrByteVecOwn block dst .full bs)⌝ ∗
        ptsTo (spFrame + 8#64) .full (leBytes128 q0) ∗ ptsTo (spFrame + 24#64) .full (leBytes64 wLen) ∗ B := by
  unfold SpqrByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb_src, hle, hcap63, hnz, hbuf_bnd⟩
  let q0 : BitVec 128 := bufPtr ++ BitVec.ofNat 64 cap
  let wLen : BitVec 64 := BitVec.ofNat 64 bs.length
  let B : SepProp :=
    if cap = 0 then emp else ptsTo bufPtr .full bs ∗
      (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
  have hq0_bytes : leBytes128 q0 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr :=
    Carbon.Pure.leBytes128_append bufPtr (BitVec.ofNat 64 cap)
  let p := spFrame + 8#64
  have hjoin_src : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr) = ptsTo p .full (leBytes128 q0) := by
    dsimp only [ptsToU64]; have ho8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length := by rw [length_leBytes64]
    rw [hq0_bytes, ho8]; exact (ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap)) (bs2 := leBytes64 bufPtr)
      (by rw [length_leBytes64, length_leBytes64]; omega)).symm
  have h24_addr : p + 16#64 = spFrame + 24#64 := by dsimp only [p]; rw [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ q0); refine Entails.trans ?_ (sepExists_intro _ wLen)
  refine Entails.trans ?_ (sepExists_intro _ B); refine pure_sepConj_intro_left ?_ ?_
  · intro dst hdst
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨hdst, hle, hcap63, hnz, hbuf_bnd⟩ ?_
    have hsplit_dst : ptsTo dst .full (leBytes128 q0) =
        (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr) := by
      dsimp only [ptsToU64]; have ho8 : BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 := by rw [length_leBytes64]
      rw [hq0_bytes, ptsTo_append (addr := dst) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap))
        (bs2 := leBytes64 bufPtr) (by rw [length_leBytes64, length_leBytes64]; omega), ho8]
    rw [hsplit_dst]; dsimp only [ptsToU64, wLen, B]; sep_perm
  · change (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
      ptsToU64 (p + 16#64) .full wLen ∗ B) ⊢
      (ptsTo p .full (leBytes128 q0) ∗ ptsTo (spFrame + 24#64) .full (leBytes64 wLen) ∗ B)
    rw [← sepConj_assoc, hjoin_src, h24_addr]; dsimp only [ptsToU64]; sep_perm

theorem nestedVec_ne_iff_lt {len cap : Nat} (hle : len ≤ cap)
    (hbr : (BitVec.ofNat 64 len != BitVec.ofNat 64 cap) = true) : len < cap := by
  have hne : len ≠ cap := by intro heq; subst heq; simp at hbr
  omega

theorem nestedVec_eq_of_not_ne {len cap : Nat} (hcap63 : cap * 24 < 2 ^ 63) (hlen : len ≤ cap)
    (hbr : (BitVec.ofNat 64 len != BitVec.ofNat 64 cap) = false) : len = cap := by
  have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 len = BitVec.ofNat 64 cap by simpa using hbr)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
  exact hto

theorem nestedVecBody_of_eq (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) :
    (if vecs.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
       (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24))
            ((vecs.length - vecs.length) * 24) ∗ block bufPtr (vecs.length * 24) else emp)) =
    (if vecs.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ block bufPtr (vecs.length * 24)) := by
  by_cases hz : vecs.length = 0 <;> simp [hz, ptsToUninit_zero, emp_sepConj]

theorem uninit_push_slot_split (newPtr : BitVec 64) {len newCap : Nat}
    (hlt : len < newCap) (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64) :
    ptsToUninit (newPtr + BitVec.ofNat 64 (len * 24)) ((newCap - len) * 24) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 (len * 24)) 16 ∗
        ptsToUninit ((newPtr + BitVec.ofNat 64 (len * 24)) + 16#64) 8 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 ((len + 1) * 24)) ((newCap - (len + 1)) * 24)) := by
  have hmul : (newCap - len) * 24 = 24 + (newCap - (len + 1)) * 24 := by omega
  have h1 := ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 (len * 24)) (m := 24) (n := (newCap - (len + 1)) * 24) (by omega)
  have h2 := ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 (len * 24)) (m := 16) (n := 8) (by decide)
  have hadj : (newPtr + BitVec.ofNat 64 (len * 24)) + BitVec.ofNat 64 24 = newPtr + BitVec.ofNat 64 ((len + 1) * 24) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show len * 24 + 24 = (len + 1) * 24 by omega]
  rw [hmul, h1, h2, hadj, sepConj_assoc]

theorem elem_slot_bound {newPtr : BitVec 64} {len newCap : Nat}
    (hlt : len < newCap) (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64) :
    (newPtr + BitVec.ofNat 64 (len * 24)).toNat + 24 ≤ 2 ^ 64 := by
  have hadd : (newPtr + BitVec.ofNat 64 (len * 24)).toNat = newPtr.toNat + len * 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Reassembles `SpqrNestedByteVecOwn` for `vecs ++ [newBs]` after writing the new element. -/
theorem spqrNestedByteVecOwn_push (block : BitVec 64 → Nat → SepProp)
    (hdrPtr newPtr : BitVec 64) (newCap : Nat)
    (vecs : List (List (BitVec 8))) (newBs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlt : vecs.length < newCap)
    (hcap63 : newCap * 24 < 2 ^ 63) (hnz : newPtr ≠ 0#64) (hal8 : newPtr.toNat % 8 = 0)
    (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (vecs.length + 1)) ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      SpqrByteVecOwn block (newPtr + BitVec.ofNat 64 (vecs.length * 24)) .full newBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 ((vecs.length + 1) * 24))
        ((newCap - (vecs.length + 1)) * 24) ∗ block newPtr (newCap * 24)) ⊢
      SpqrNestedByteVecOwn block hdrPtr .full (vecs ++ [newBs]) := by
  unfold SpqrNestedByteVecOwn; have hlen_app : (vecs ++ [newBs]).length = vecs.length + 1 := by simp
  refine Entails.trans ?_ (sepExists_intro _ newCap); refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hhdr, by rw [hlen_app]; omega, hcap63, hnz, hal8, hbnd⟩ ?_
  simp only [hlen_app, show newCap ≠ 0 by omega, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (vecs.length + 1)) ∗
    ((SpqrByteVecSliceOwn block newPtr .full vecs ∗
      SpqrByteVecOwn block (newPtr + BitVec.ofNat 64 (vecs.length * 24)) .full newBs) ∗
      (ptsToUninit (newPtr + BitVec.ofNat 64 ((vecs.length + 1) * 24))
        ((newCap - (vecs.length + 1)) * 24) ∗ block newPtr (newCap * 24)))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (spqrByteVecSliceOwn_append_singleton block .full vecs newBs newPtr))))

/-! ## 3. Pure `mergeRepeatedBytes` & `mergeMessage` Length-Bound Preservation Lemmas -/

theorem repeatedBytes_len_step {vecs : List (List (BitVec 8))} {cur rest rest' : List (BitVec 8)}
    {maxCap : Nat} (newBs : List (BitVec 8)) (hcur : vecs.length + cur.length ≤ maxCap)
    (hdk : rest.length < cur.length) (hmb : rest'.length < rest.length) :
    vecs.length ≤ maxCap ∧ (vecs ++ [newBs]).length + rest'.length ≤ maxCap := by
  rw [List.length_append, List.length_singleton]; exact ⟨by omega, by omega⟩

theorem polyDec_pts_bound_step {curM : PolynomialDecoder} {cur rest rest' : List (BitVec 8)}
    {maxCap : Nat} (newBs : List (BitVec 8)) (hcur : curM.pts.length + cur.length ≤ maxCap)
    (hdk : rest.length < cur.length) (hmb : rest'.length < rest.length) :
    curM.pts.length ≤ maxCap ∧
      ({ curM with pts := curM.pts ++ [newBs] } : PolynomialDecoder).pts.length + rest'.length ≤ maxCap :=
  repeatedBytes_len_step newBs hcur hdk hmb

theorem polyEnc_pts_bound_step {curM : PolynomialEncoder} {cur rest rest' : List (BitVec 8)}
    {maxCap : Nat} (newBs : List (BitVec 8)) (hpts : curM.pts.length + cur.length ≤ maxCap)
    (hpolys : curM.polys.length + cur.length ≤ maxCap)
    (hdk : rest.length < cur.length) (hmb : rest'.length < rest.length) :
    curM.pts.length ≤ maxCap ∧
      ({ curM with pts := curM.pts ++ [newBs] } : PolynomialEncoder).pts.length + rest'.length ≤ maxCap ∧
      ({ curM with pts := curM.pts ++ [newBs] } : PolynomialEncoder).polys.length + rest'.length ≤ maxCap :=
  ⟨(repeatedBytes_len_step newBs hpts hdk hmb).1,
   (repeatedBytes_len_step newBs hpts hdk hmb).2, by dsimp only; omega⟩

theorem polyEnc_polys_bound_step {curM : PolynomialEncoder} {cur rest rest' : List (BitVec 8)}
    {maxCap : Nat} (newBs : List (BitVec 8)) (hpts : curM.pts.length + cur.length ≤ maxCap)
    (hpolys : curM.polys.length + cur.length ≤ maxCap)
    (hdk : rest.length < cur.length) (hmb : rest'.length < rest.length) :
    curM.polys.length ≤ maxCap ∧
      ({ curM with polys := curM.polys ++ [newBs] } : PolynomialEncoder).pts.length + rest'.length ≤ maxCap ∧
      ({ curM with polys := curM.polys ++ [newBs] } : PolynomialEncoder).polys.length + rest'.length ≤ maxCap :=
  ⟨(repeatedBytes_len_step newBs hpolys hdk hmb).1,
   by dsimp only; omega, (repeatedBytes_len_step newBs hpolys hdk hmb).2⟩

private theorem mergeLoopBin_count_le {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {cnt : M → Nat}
    (hstep : ∀ m tag wt rest d m' rest',
      mf m tag wt rest d = .ok (m', rest') → cnt m' + rest'.length ≤ cnt m + rest.length + 1) :
    ∀ (fuel : Nat) (m mFinal : M) (cur : List (BitVec 8)) (limit d : Nat),
      mergeLoopBin mf fuel m cur limit d = some mFinal → cnt mFinal + limit ≤ cnt m + cur.length
  | 0, m, mFinal, cur, limit, d, h => by
    rw [mergeLoopBin.eq_def] at h
    by_cases hle : cur.length ≤ limit
    · simp only [hle, ↓reduceIte] at h
      rcases heq : (cur.length == limit) with _ | _ <;> simp [heq] at h
      subst h; have := beq_iff_eq.mp heq; omega
    · simp [hle] at h
  | fuel' + 1, m, mFinal, cur, limit, d, h => by
    rw [mergeLoopBin.eq_def] at h
    by_cases hle : cur.length ≤ limit
    · simp only [hle, ↓reduceIte] at h
      rcases heq : (cur.length == limit) with _ | _ <;> simp [heq] at h
      subst h; have := beq_iff_eq.mp heq; omega
    · simp only [hle, ↓reduceIte] at h
      rcases hdk : decodeKey cur with _ | ⟨⟨tag, wt⟩, rest⟩
      · simp [hdk, Except.toOption] at h
      · simp only [hdk, Except.toOption] at h
        rcases hmf : mf m tag wt rest d with _ | ⟨m', rest'⟩
        · rw [hmf] at h; nomatch h
        · rw [hmf] at h; dsimp only [Except.toOption] at h
          have hlt := decodeKey_length_lt hdk
          have hs := hstep m tag wt rest d m' rest' hmf
          have ih := mergeLoopBin_count_le hstep fuel' m' mFinal rest' limit d h
          omega

theorem mergeMessage_count_le {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {cnt : M → Nat}
    (hstep : ∀ m tag wt rest d m' rest',
      mf m tag wt rest d = .ok (m', rest') → cnt m' + rest'.length ≤ cnt m + rest.length + 1)
    {wt : WireType} {m m' : M} {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage mf wt m bs d = .ok (m', rest')) :
    cnt m' + rest'.length ≤ cnt m + bs.length := by
  cases d with
  | zero => unfold mergeMessage at hok; cases wt <;> simp [checkWireType, Bind.bind, Except.bind] at hok
  | succ depth' =>
    have hbin := mergeMessageBin_eq_proto_mergeMessage hmf wt m bs depth'
    rw [hok] at hbin; dsimp only [Except.toOption] at hbin
    unfold mergeMessageBin at hbin
    by_cases hwt : wt != .lengthDelimited
    · simp [hwt] at hbin
    · simp only [hwt, Bool.false_eq_true, ↓reduceIte] at hbin
      rcases hdv : decodeVarint bs with _ | ⟨len, rest0⟩
      · rw [hdv] at hbin; nomatch hbin
      · rw [hdv] at hbin; dsimp only [Except.toOption] at hbin
        by_cases hlt : rest0.length < len.toNat
        · simp [hlt] at hbin
        · simp only [hlt, ↓reduceIte] at hbin
          rcases hloop : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m rest0
            (rest0.length - len.toNat) depth' with _ | mFinal
          · simp [hloop] at hbin
          · simp only [hloop, Option.some.injEq, Prod.mk.injEq] at hbin
            rcases hbin with ⟨rfl, rfl⟩
            have hdv_lt := decodeVarint_length_lt hdv
            have hl := mergeLoopBin_count_le hstep _ m mFinal rest0 (rest0.length - len.toNat) depth' hloop
            rw [List.length_drop]; omega

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec
