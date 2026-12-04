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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolySortedSet -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `<PolyDecoder as Decoder>::add_chunk` (`LibsignalBinary.Proofs.Spqr.PolyAddChunk`)
`0-sorry` ARM64 `AbiCallOk` contracts and pure totality for `<PolyDecoder as Decoder>::add_chunk`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyAddChunk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU16
  ptsToU64 ptsToUninit regsOwn Reaches sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim ptsToUninit_add ptsTo_append ptsTo_nil)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt SortedSetPt PolyDecoder Chunk u16FromBeBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn ptListLeBytes ptListLeBytes_length SortedSetPtOwn SortedSetSliceOwn
  PolyDecoderOwn ChunkOwn spqrPolyDecoderAddChunkSym reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecPlacement SpqrRawVecCodeCtx rawVecGrowOneCap
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30 rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  rawVecGrowOneFreshUnifiedSpec_frameX16 rawVecGrowOneFreshUnifiedSpec_frameX30
  rawVecGrowOneGrowUnifiedSpec_frameX16 rawVecGrowOneGrowUnifiedSpec_frameX30
  grow_one_pt_fresh_alloc_ok grow_one_pt_grow_alloc_ok)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderAddChunkAtom SpqrPolyExtDeps SortedSetPtWf PolyDecoderWf hwBisectLoop hwBinarySearch_eq_spec ptListLeBytes_nil ptListLeBytes_cons)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (SortedSetPtWf.length_le_65536 addChunkBucketPhysCost addChunkBucketSlotsCost
  fresh_pt_cost_le grow_pt_cost_le polyAddChunkLoopVal polyAddChunkVal addChunkBucketVal addChunk_eq_ok polyAddChunkStepVal_wf
  polyAddChunkVal_wf polyAddChunkVal_fields polyAddChunkStepVal_split ptListLeBytes_snoc entails_bupd SimdCalleeSaved
  simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs readSlice_leBytes64_pair bv_add_ofNat_add
  sortedSetSliceOwn_append chunk_pair_split rev16_y_eq pack_sortedSetPtOwn write_pt_bytes pt_focus_getElem pt_join_set pt_focus_last
  pt_join_snoc reaches_pull_exists_pure_mid4 zeroExtend32_u16_eq_iff skip_cond_eq
  step_atom_ccmp_6c add_chunk_bisect_loop add_chunk_insert_15c_unified)

export LibsignalBinary.Proofs.Spqr.PolySortedSet (polyAddChunkVal addChunk_eq_ok polyAddChunkVal_wf addChunkBucketPhysCost addChunkBucketSlotsCost)

attribute [local simp] rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  rawVecGrowOneFreshUnifiedSpec_frameX16 rawVecGrowOneFreshUnifiedSpec_frameX30
  rawVecGrowOneGrowUnifiedSpec_frameX16 rawVecGrowOneGrowUnifiedSpec_frameX30 readSlice_leBytes64_pair

structure SpqrPolyAddChunkPlacement (pl : LinkPlacement) : Prop where
  rawVec : SpqrRawVecPlacement pl := by exact {}
  sym_add_chunk : pl.symAddr spqrPolyDecoderAddChunkSym = pl.atomAddr polyDecoderAddChunkAtom.id := by decide
  ven_add_chunk : ∀ off ∈ [0x168, 0x188, 0x198, 0x1c0], pl.veneerAt polyDecoderAddChunkAtom.id off = none := by decide

@[expose] def SpqrPolyAddChunkCodeCtx (pl : LinkPlacement) : SepProp := CodeAtomLoaded polyDecoderAddChunkAtom pl ∗ SpqrRawVecCodeCtx pl
instance instSepPersistentSpqrPolyAddChunkCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyAddChunkCodeCtx pl) := by unfold SpqrPolyAddChunkCodeCtx; infer_instance

@[expose] def polyDecoderAddChunkUnifiedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bucketPhys bucketSlots : Nat) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (dec : PolyDecoder) (chunk : Chunk) (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 0x60 + (112 + Nat.max allocStackNeed reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = chunkPtr ∧ PolyDecoderWf dec ∧
      16 * bucketPhys ≤ physAvail ∧ 16 * bucketSlots ≤ slotsAvail⌝ ∗
    PolyDecoderOwn block selfPtr .full dec ∗ ChunkOwn chunkPtr dqChunk chunk ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyDecoderOwn block selfPtr .full (polyAddChunkVal dec chunk) ∗ ChunkOwn chunkPtr dqChunk chunk ∗
    heap (physAvail - 16 * bucketPhys) (slotsAvail - 16 * bucketSlots)

theorem polyDecoderAddChunkUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bP bS : Nat) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (pA sA aSN rSN : Nat) :
    (polyDecoderAddChunkUnifiedSpec heap block bP bS selfPtr chunkPtr dqChunk dec chunk pA sA aSN rSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem polyDecoderAddChunkUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bP bS : Nat) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (pA sA aSN rSN : Nat) :
    (polyDecoderAddChunkUnifiedSpec heap block bP bS selfPtr chunkPtr dqChunk dec chunk pA sA aSN rSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def polyDecoderAddChunkSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 0x60 + (112 + Nat.max allocStackNeed reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = chunkPtr ∧ PolyDecoderWf dec ∧
      16 * addChunkBucketPhysCost ≤ physAvail ∧ 16 * addChunkBucketSlotsCost ≤ slotsAvail⌝ ∗
    PolyDecoderOwn block selfPtr .full dec ∗ ChunkOwn chunkPtr dqChunk chunk ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyDecoderOwn block selfPtr .full (polyAddChunkVal dec chunk) ∗ ChunkOwn chunkPtr dqChunk chunk ∗
    heap (physAvail - 16 * addChunkBucketPhysCost) (slotsAvail - 16 * addChunkBucketSlotsCost)

theorem polyDecoderAddChunkSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (pA sA aSN rSN : Nat) :
    (polyDecoderAddChunkSpec heap block selfPtr chunkPtr dqChunk dec chunk pA sA aSN rSN).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem polyDecoderAddChunkSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (pA sA aSN rSN : Nat) :
    (polyDecoderAddChunkSpec heap block selfPtr chunkPtr dqChunk dec chunk pA sA aSN rSN).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
private theorem add_chunk_replace_ec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (bucketPhys bucketSlots : Nat) (slotPtr bufPtr : BitVec 64)
    (curSet : SortedSetPt) (pt : Pt) (cap remP remS : Nat)
    (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyAddChunkPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl)
    (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hgrow_ok : ∀ c : Nat, c ≤ 65536 →
      4 * rawVecGrowOneCap c ≤ A.maxReq ∧
      A.reallocPhys (4 * rawVecGrowOneCap c) ≤ bucketPhys ∧
      A.reallocSlots (4 * rawVecGrowOneCap c) ≤ bucketSlots)
    (hwf_cur : SortedSetPtWf curSet) (hlen_pos : 1 ≤ curSet.vec.length) (hcap_ge : curSet.vec.length ≤ cap)
    (hslot24 : slotPtr.toNat + 24 ≤ 2 ^ 64) (hc63 : cap < 2 ^ 63) (hc4_63 : cap * 4 < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hal2 : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64)
    (hlt_last : pt.x.value.toNat < (curSet.vec[curSet.vec.length - 1]'(by omega)).x.value.toNat)
    (hp_bud : bucketPhys ≤ remP) (hs_bud : bucketSlots ≤ remS)
    (hx8 : rb_cur.x8 = bufPtr) (hx14 : rb_cur.x14 = 1#64) (hx21 : rb_cur.x21 = slotPtr)
    (hx24 : rb_cur.x24 = pt.x.value.zeroExtend 64) (hx27 : rb_cur.x27.truncate 16 = pt.y.value)
    (hx28 : rb_cur.x28 = BitVec.ofNat 64 curSet.vec.length) (hsp_align : rb_cur.sp.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ rb_done : MachineRegs, rb_done.x14 = 1#64 → rb_done.x19 = rb_cur.x19 → rb_done.x20 = rb_cur.x20 →
      rb_done.x23 = rb_cur.x23 → rb_done.x24 = pt.x.value.zeroExtend 64 → rb_done.x25 = rb_cur.x25 →
      rb_done.x29 = rb_cur.x29 → rb_done.sp = rb_cur.sp → SimdCalleeSaved rb rb_done →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x40)
        (ctx ∗ regsOwn rb_done ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          SortedSetPtOwn A.Block slotPtr .full (curSet.replace pt).1 ∗
          A.Heap (remP - bucketPhys) (remS - bucketSlots) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0xec)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
        ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
        ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗
        A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR) postGoal := by
  have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
  obtain ⟨hb_lt, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_cur hlen_pos pt
  generalize hb_def : hwBisectLoop curSet.vec pt.x.value 0 curSet.vec.length = b at hb_lt hbs_eq
  have hat_128 : ∀ rb_m : MachineRegs, rb_m.x8 = bufPtr → rb_m.x9 = BitVec.ofNat 64 b → rb_m.x14 = 1#64 →
      rb_m.x19 = rb_cur.x19 → rb_m.x20 = rb_cur.x20 → rb_m.x21 = slotPtr → rb_m.x23 = rb_cur.x23 →
      rb_m.x24 = pt.x.value.zeroExtend 64 → rb_m.x25 = rb_cur.x25 → rb_m.x27.truncate 16 = pt.y.value →
      rb_m.x28 = BitVec.ofNat 64 curSet.vec.length → rb_m.x29 = rb_cur.x29 → rb_m.sp = rb_cur.sp → SimdCalleeSaved rb rb_m →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x128)
        (ctx ∗ regsOwn rb_m ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗
          A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR) postGoal := by
    intro rb_m hm8 hm9 hm14 hm19 hm20 hm21 hm23 hm24 hm25 hm27 hm28 hm29 hmsp hmsimd
    have hm_sp_al : rb_m.sp.toNat % 16 = 0 := by rw [hmsp]; exact hsp_align
    have hfocus_b := pt_focus_getElem bufPtr curSet.vec b hb_lt (by omega)
    have hlsl_b : (BitVec.ofNat 64 b) <<< 2 = BitVec.ofNat 64 (b * 4) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.shiftLeft_eq, show b * 2 ^ 2 = b * 4 by omega, Nat.mod_eq_of_lt (by omega : b * 4 < 2 ^ 64)]
    rw [hfocus_b]
    have hm_norm : rb_m = { rb_m with
        x8 := bufPtr, x9 := BitVec.ofNat 64 b, x14 := 1#64, x21 := slotPtr,
        x24 := pt.x.value.zeroExtend 64, x28 := BitVec.ofNat 64 curSet.vec.length } := by
      cases rb_m; simp at hm8 hm9 hm14 hm21 hm24 hm28; subst hm8 hm9 hm14 hm21 hm24 hm28; rfl
    rw [hm_norm]; sym_steps to 0x12c; simp only [hlsl_b]
    sym_steps; sym_branch hbr_ne
    · clear hm_norm; rw [bne_iff_ne] at hbr_ne
      have hne_bx : (curSet.vec[b]'hb_lt).x.value ≠ pt.x.value := mt (zeroExtend32_u16_eq_iff _ _).mpr hbr_ne
      set ins := if (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat then b + 1 else b
      have hrep_eq : (curSet.replace pt).1 = { vec := curSet.vec.take ins ++ (pt :: curSet.vec.drop ins) } := by
        unfold SortedSetPt.replace; rw [hbs_eq]; simp only [hne_bx, ↓reduceIte]; dsimp only [ins]
        by_cases h : (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat <;> simp [h]
      have hins_lt : ins < curSet.vec.length := by
        dsimp only [ins]; split
        · rename_i hlt_b; by_contra hge; have hbeq : b = curSet.vec.length - 1 := by omega
          subst hbeq; omega
        · exact hb_lt
      rw [hrep_eq] at hk
      refine reaches_perm_from_2nd (Q_rest := StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗
          A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR) ?_ (by rw [hfocus_b]; unfold ptsToU16; sep_perm)
      sym_steps
      have hcinc_ins : (if decide (pt.x.value.zeroExtend 32 ≤ (curSet.vec[b]'hb_lt).x.value.zeroExtend 32) = true then
          BitVec.ofNat 64 b else BitVec.ofNat 64 b + 1#64) = BitVec.ofNat 64 ins := by
        have hle_iff : decide (pt.x.value.zeroExtend 32 ≤ (curSet.vec[b]'hb_lt).x.value.zeroExtend 32) =
            decide (pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat) := by
          apply decide_eq_decide.mpr
          rw [BitVec.le_def, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans pt.x.value.isLt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans (curSet.vec[b]'hb_lt).x.value.isLt (by decide))]
        rw [hle_iff]; dsimp only [ins]; by_cases hlt_b : (curSet.vec[b]'hb_lt).x.value.toNat < pt.x.value.toNat
        · simp [hlt_b, show ¬ (pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat) by omega, ← @BitVec.ofNat_add 64 b 1]
        · simp [hlt_b, show pt.x.value.toNat ≤ (curSet.vec[b]'hb_lt).x.value.toNat by omega]
      have hlsl_ins : (BitVec.ofNat 64 ins) <<< 2 = BitVec.ofNat 64 (ins * 4) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ins < 2 ^ 64), Nat.shiftLeft_eq, show ins * 2 ^ 2 = ins * 4 by omega, Nat.mod_eq_of_lt (by omega : ins * 4 < 2 ^ 64)]
      have hsub_ins : BitVec.ofNat 64 curSet.vec.length - BitVec.ofNat 64 ins = BitVec.ofNat 64 (curSet.vec.length - ins) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hcinc_ins]; sym_branch hbr_full
      · have hlen_eq_cap : curSet.vec.length = cap := by
          rw [beq_iff_eq] at hbr_full; have ht := congrArg BitVec.toNat hbr_full
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht
        subst hlen_eq_cap; have _hv1c0 := hpl.ven_add_chunk 0x1c0 (by decide); sym_steps
        obtain ⟨hgrow_max, hgrow_p, hgrow_s⟩ := hgrow_ok curSet.vec.length hlen65536
        have hp_len := ptListLeBytes_length curSet.vec
        have hgrow_pure : slotPtr = slotPtr ∧ slotPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ curSet.vec.length ∧ bufPtr ≠ 0#64 ∧
            (ptListLeBytes curSet.vec).length ≤ 4 * curSet.vec.length ∧ 4 * rawVecGrowOneCap curSet.vec.length ≤ A.maxReq ∧
            A.reallocPhys (4 * rawVecGrowOneCap curSet.vec.length) ≤ remP ∧ A.reallocSlots (4 * rawVecGrowOneCap curSet.vec.length) ≤ remS :=
          ⟨rfl, by omega, hlen_pos, hne, by omega, hgrow_max, by omega, by omega⟩
        have hgrow := grow_one_pt_grow_alloc_ok A hpl.rawVec hraw_ctx slotPtr bufPtr curSet.vec.length (ptListLeBytes curSet.vec) remP remS
        rw [show (curSet.vec.length * 4 : Nat) = (ptListLeBytes curSet.vec).length by omega,
          show ((curSet.vec.length - curSet.vec.length) * 4 : Nat) = 4 * curSet.vec.length - (ptListLeBytes curSet.vec).length by omega,
          show A.Block bufPtr (ptListLeBytes curSet.vec).length = A.Block bufPtr (4 * curSet.vec.length) by rw [hp_len]; congr 1; omega, ← hmsp]
        sym_call hgrow; have hsimd_g := simdCalleeSaved_of_cs hmsimd ‹CalleeSavedPreserved _ _›
        refine reaches_pull_exists_pure_mid4 fun newPtr ⟨hne_new, hal16_new, _, hbnd_new⟩ => ?_
        set newCap := rawVecGrowOneCap curSet.vec.length
        have hnewCap_gt : curSet.vec.length < newCap := by dsimp [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split <;> omega
        have hnewCap_max : newCap ≤ 131072 := by dsimp [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split <;> omega
        sym_steps; simp only [hlsl_ins, hsub_ins]; sym_branch hbr_hi
        · rw [hp_len, show 4 * newCap - curSet.vec.length * 4 = (newCap - curSet.vec.length) * 4 by omega, Nat.mul_comm 4 newCap]
          refine reaches_perm_from_2nd (add_chunk_insert_15c_unified A slotPtr newPtr curSet.vec pt newCap ins
            (remP - A.reallocPhys (newCap * 4) + A.freeRefund (4 * curSet.vec.length)) (remS - A.reallocSlots (newCap * 4))
            (remP - bucketPhys) (remS - bucketSlots) (112 + Nat.max A.allocStackNeed A.reallocStackNeed)
            frameR rb _ postGoal (hpl.ven_add_chunk 0x168 (by decide)) hcode hmemmove
            hslot24 hlen65536 hins_lt hnewCap_gt (by omega) (by omega) hne_new (by omega)
            (by rw [Nat.mul_comm newCap 4]; exact hbnd_new) (by rw [Nat.mul_comm newCap 4]; omega) (by rw [Nat.mul_comm newCap 4]; omega)
            rfl rfl rfl rfl hm27 rfl hm_sp_al (simdCalleeSaved_trans hsimd_g simdCalleeSaved_eq)
            fun rb_d hd14 hd19 hd20 hd23 hd24 hd25 hd29 hdsp hdsimd => ?_) (by sep_perm)
          rw [hmsp] at hdsp ⊢; exact hk rb_d hd14 (hd19.trans hm19) (hd20.trans hm20) (hd23.trans hm23) hd24 (hd25.trans hm25) (hd29.trans hm29) hdsp hdsimd
        · exfalso; simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : ins < 2 ^ 64), Nat.mod_eq_of_lt (by omega : curSet.vec.length < 2 ^ 64)] at hbr_hi; omega
      · have hcap_gt : curSet.vec.length < cap := by
          have hne_c : curSet.vec.length ≠ cap := fun he => by rw [beq_eq_false_iff_ne, he] at hbr_full; exact hbr_full rfl
          omega
        sym_steps; simp only [hlsl_ins, hsub_ins]; sym_branch hbr_ls
        · exfalso; simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : curSet.vec.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ins < 2 ^ 64)] at hbr_ls; omega
        · rw [← hmsp]
          refine reaches_perm_from_2nd (add_chunk_insert_15c_unified A slotPtr bufPtr curSet.vec pt cap ins remP remS
            (remP - bucketPhys) (remS - bucketSlots) (112 + Nat.max A.allocStackNeed A.reallocStackNeed)
            frameR rb _ postGoal (hpl.ven_add_chunk 0x168 (by decide)) hcode hmemmove
            hslot24 hlen65536 hins_lt hcap_gt hc63 hc4_63 hne hal2 hbnd (by omega) (by omega)
            rfl rfl rfl rfl hm27 rfl hm_sp_al (simdCalleeSaved_trans hmsimd simdCalleeSaved_eq)
            fun rb_d hd14 hd19 hd20 hd23 hd24 hd25 hd29 hdsp hdsimd => ?_) (by sep_perm)
          rw [hmsp] at hdsp ⊢; exact hk rb_d hd14 (hd19.trans hm19) (hd20.trans hm20) (hd23.trans hm23) hd24 (hd25.trans hm25) (hd29.trans hm29) hdsp hdsimd
    · clear hm_norm; rw [bne_eq_false_iff_eq] at hbr_ne
      have heq_bx : (curSet.vec[b]'hb_lt).x.value = pt.x.value := (zeroExtend32_u16_eq_iff _ _).mp hbr_ne
      have hrep_eq : (curSet.replace pt).1 = { vec := curSet.vec.set b pt } := by
        unfold SortedSetPt.replace; rw [hbs_eq]; simp only [heq_bx, ↓reduceIte]
      rw [hrep_eq] at hk; sym_steps to 0x40; rw [show BitVec.truncate 16 _ = pt.y.value from hm27, heq_bx]
      refine reaches_perm_from_2nd (hk _ rfl hm19 hm20 hm23 rfl hm25 hm29 hmsp (simdCalleeSaved_trans hmsimd simdCalleeSaved_eq)) ?_
      unfold ptsToU16
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take b)) ∗
          (ptsTo (bufPtr + BitVec.ofNat 64 (b * 4)) .full (leBytes16 pt.x.value) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (b * 4 + 2)) .full (leBytes16 pt.y.value)) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (curSet.vec.drop (b + 1)))) ∗
        (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
        A.Heap remP remS ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗ frameR) ?_
      have hset_len : (curSet.vec.set b pt).length = curSet.vec.length := List.length_set
      rw [pt_join_set bufPtr curSet.vec b hb_lt pt (by omega), ← hset_len, ← sepConj_assoc]
      sep_rw [pack_sortedSetPtOwn (block := A.Block) (cap := cap) (vec := curSet.vec.set b pt) hslot24 (by rw [hset_len]; omega) hc63 hc4_63 hne hal2 hbnd (by omega)]
      sep_rw [A.Heap_mono (Nat.sub_le remP bucketPhys) (Nat.sub_le remS bucketSlots)]; sep_cancel
  have hrb_norm : rb_cur = { rb_cur with
      x8 := bufPtr, x14 := 1#64, x21 := slotPtr, x24 := pt.x.value.zeroExtend 64, x28 := BitVec.ofNat 64 curSet.vec.length } := by
    cases rb_cur; simp at hx8 hx14 hx21 hx24 hx28; subst hx8 hx14 hx21 hx24 hx28; rfl
  rw [hrb_norm]; sym_steps; sym_branch hbr_ne1
  · clear hrb_norm
    have hgt1 : 1 < curSet.vec.length := by
      have hne1 : curSet.vec.length ≠ 1 := fun he => by rw [bne_iff_ne, he] at hbr_ne1; exact hbr_ne1 rfl
      omega
    sym_steps to 0x104
    refine reaches_perm_from_2nd (add_chunk_bisect_loop bufPtr curSet.vec pt.x.value
      (StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 curSet.vec.length) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (curSet.vec.length * 4)) ((cap - curSet.vec.length) * 4) ∗
        A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR)
      postGoal hcode hlen65536 (by omega) curSet.vec.length 0 _ hgt1 (by omega) rfl rfl rfl rfl
      fun rb_b hcs_b hb8 hb9 hb14 => ?_) (by sep_perm)
    rw [hb_def] at hb9
    exact reaches_perm_from_2nd
      (hat_128 rb_b hb8 hb9 hb14 hcs_b.x19_eq hcs_b.x20_eq hcs_b.x21_eq hcs_b.x23_eq hcs_b.x24_eq
        hcs_b.x25_eq (by rw [hcs_b.x27_eq]; exact hx27) hcs_b.x28_eq hcs_b.x29_eq hcs_b.sp_eq (simdCalleeSaved_of_cs hsimd hcs_b)) (by sep_perm)
  · clear hrb_norm
    have heq1 : curSet.vec.length = 1 := by
      rw [bne_eq_false_iff_eq] at hbr_ne1; have ht := congrArg BitVec.toNat hbr_ne1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    have hb0 : b = 0 := by rw [← hb_def, heq1]; unfold hwBisectLoop; simp
    sym_steps to 0x128
    exact hat_128 _ rfl (by rw [hb0]) rfl rfl rfl rfl rfl rfl rfl hx27 rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)

/-! ## 3. Per-Bucket Body (`0x4c..0x40`), Outer 16-Bucket Loop, & Exported `AbiCallOk` -/

private theorem hw10_eval (a b : BitVec 16) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if decide (b.zeroExtend 32 ≤ a.zeroExtend 32) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (if decide (a.zeroExtend 32 ≤ b.zeroExtend 32) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
          else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
      else 18446744073709551615#64)) &&& 1095216660735#64) =
    if a.toNat = b.toNat then 0#32 else if b.toNat < a.toNat then 1#32 else 0xff#32 := by
  have hle_ba : (b.zeroExtend 32 ≤ a.zeroExtend 32) ↔ b.toNat ≤ a.toNat := by
    simp only [BitVec.le_def, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]
  have hle_ab : (a.zeroExtend 32 ≤ b.zeroExtend 32) ↔ a.toNat ≤ b.toNat := by
    simp only [BitVec.le_def, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32)]
  by_cases h1 : b.toNat ≤ a.toNat
  · have hd1 : decide (b.zeroExtend 32 ≤ a.zeroExtend 32) = true := decide_eq_true (hle_ba.mpr h1)
    by_cases h2 : a.toNat ≤ b.toNat
    · have hd2 : decide (a.zeroExtend 32 ≤ b.zeroExtend 32) = true := decide_eq_true (hle_ab.mpr h2)
      have heq : a.toNat = b.toNat := by omega
      simp only [hd1, hd2, heq, ↓reduceIte]; decide
    · have hd2 : decide (a.zeroExtend 32 ≤ b.zeroExtend 32) = false := decide_eq_false (mt hle_ab.mp h2)
      have hne : a.toNat ≠ b.toNat := by omega
      have hlt : b.toNat < a.toNat := by omega
      simp only [hd1, hd2, hne, hlt, ↓reduceIte, Bool.false_eq_true]; decide
  · have hd1 : decide (b.zeroExtend 32 ≤ a.zeroExtend 32) = false := decide_eq_false (mt hle_ba.mp h1)
    have hne : a.toNat ≠ b.toNat := by omega
    have hnl : ¬ b.toNat < a.toNat := by omega
    simp only [hd1, hne, hnl, ↓reduceIte, Bool.false_eq_true]; decide

set_option maxHeartbeats 400000 in
private theorem add_chunk_bucket_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (bucketPhys bucketSlots : Nat) (selfPtr chunkPtr : BitVec 64)
    (dqChunk : Dfrac) (chunk : Chunk) (ptsNeeded i : Nat) (curSet : SortedSetPt)
    (remP remS : Nat) (frameR : SepProp) (rb rb_cur : MachineRegs)
    (postGoal : BitVec 64 → SepProp) (hpl : SpqrPolyAddChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hfresh_ok : 4 * 4 ≤ A.maxReq ∧ A.allocPhys 16 ≤ bucketPhys ∧ A.allocSlots 16 ≤ bucketSlots)
    (hgrow_ok : ∀ c : Nat, c ≤ 65536 →
      4 * rawVecGrowOneCap c ≤ A.maxReq ∧
      A.reallocPhys (4 * rawVecGrowOneCap c) ≤ bucketPhys ∧
      A.reallocSlots (4 * rawVecGrowOneCap c) ≤ bucketSlots)
    (hi16 : i < 16) (hptsN_lt : ptsNeeded < 2 ^ 64) (hchunk_bnd : chunkPtr.toNat + 0x22 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hwf_cur : SortedSetPtWf curSet)
    (hp_bud : bucketPhys ≤ remP) (hs_bud : bucketSlots ≤ remS)
    (hx14 : rb_cur.x14 = 1#64) (hx19 : rb_cur.x19 = chunkPtr) (hx20 : rb_cur.x20 = selfPtr)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 i) (hx24 : rb_cur.x24 = chunk.index.zeroExtend 64)
    (hx25 : rb_cur.x25 = 24#64) (hsp_align : rb_cur.sp.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ rb_done : MachineRegs, rb_done.x14 = 1#64 → rb_done.x19 = chunkPtr → rb_done.x20 = selfPtr →
      rb_done.x23 = BitVec.ofNat 64 i → rb_done.x24 = chunk.index.zeroExtend 64 → rb_done.x25 = 24#64 →
      rb_done.x29 = rb_cur.x29 → rb_done.sp = rb_cur.sp → SimdCalleeSaved rb rb_done →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x40)
        (ctx ∗ regsOwn rb_done ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          SortedSetPtOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) .full (addChunkBucketVal ptsNeeded chunk i curSet) ∗
          ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗
          A.Heap (remP - bucketPhys) (remS - bucketSlots) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x4c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
        SortedSetPtOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) .full curSet ∗
        ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap remP remS ∗ frameR) postGoal := by
  set slotPtr := selfPtr + BitVec.ofNat 64 (i * 24)
  have hlen65536 : curSet.vec.length ≤ 65536 := SortedSetPtWf.length_le_65536 hwf_cur
  refine Reaches.mono_pre (by sep_perm : _ ⊢ SortedSetPtOwn A.Block slotPtr .full curSet ∗
    (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
      ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap remP remS ∗ frameR)) ?_
  unfold SortedSetPtOwn SpqrFlatVecOwn
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  have hp_len := ptListLeBytes_length curSet.vec
  simp only [show (ptListLeBytes curSet.vec).length / 4 = curSet.vec.length by rw [hp_len]; omega, ↓reduceIte]
  refine Reaches.pure_left fun ⟨hslot24, _, hcap_ge, hc63, hc4_63, hne, hal2, hbnd⟩ => ?_
  set len := curSet.vec.length
  set nec := if i < ptsNeeded % 16 then ptsNeeded / 16 + 1 else ptsNeeded / 16
  have hnec64 : nec < 2 ^ 64 := by dsimp [nec]; split <;> omega
  have hmadd : selfPtr + BitVec.ofNat 64 i * 24#64 = slotPtr := by
    dsimp only [slotPtr]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show 24 % 2 ^ 64 = 24 from rfl, Nat.mod_eq_of_lt (by omega : i * 24 < 2 ^ 64)]
  have hlsr4 : (BitVec.ofNat 64 ptsNeeded) >>> 4 = BitVec.ofNat 64 (ptsNeeded / 16) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hptsN_lt, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega : ptsNeeded / 16 < 2 ^ 64)]
  have hand15 : (BitVec.ofNat 64 ptsNeeded) &&& 15#64 = BitVec.ofNat 64 (ptsNeeded % 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptsN_lt,
      show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hcinc_nec : (if decide (BitVec.ofNat 64 (ptsNeeded % 16) ≤ BitVec.ofNat 64 i) = true then
      BitVec.ofNat 64 (ptsNeeded / 16) else BitVec.ofNat 64 (ptsNeeded / 16) + 1#64) = BitVec.ofNat 64 nec := by
    have hle_iff : decide (BitVec.ofNat 64 (ptsNeeded % 16) ≤ BitVec.ofNat 64 i) = decide (ptsNeeded % 16 ≤ i) := by
      apply decide_eq_decide.mpr
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt ptsNeeded (by decide)) (by decide)), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    rw [hle_iff]; dsimp only [nec]; by_cases hlt : i < ptsNeeded % 16
    · simp [hlt, show ¬ (ptsNeeded % 16 ≤ i) by omega, ← @BitVec.ofNat_add 64 (ptsNeeded / 16) 1]
    · simp [hlt, show ptsNeeded % 16 ≤ i by omega]
  have hskip_c : (if decide (BitVec.ofNat 64 nec ≤ chunk.index.zeroExtend 64) = true then
      Carbon.subPState (BitVec.ofNat 64 len) (BitVec.ofNat 64 nec)
    else { n := false, z := false, c := false, v := false }).c = decide (chunk.index.toNat ≥ nec ∧ len ≥ nec) := by
    have hs := skip_cond_eq (nec := nec) (len := len) (idx := chunk.index) hnec64 (by omega)
    dsimp only at hs; simp only [Carbon.conditionHolds_LS_subPState] at hs; exact hs
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb_cur ∗
    ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
    (StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
      (if cap = 0 then emp else ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
      ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap remP remS ∗ frameR)) ?_
  have hrb_norm : rb_cur = { rb_cur with
      x14 := 1#64, x19 := chunkPtr, x20 := selfPtr, x23 := BitVec.ofNat 64 i,
      x24 := chunk.index.zeroExtend 64, x25 := 24#64 } := by
    cases rb_cur; simp at hx14 hx19 hx20 hx23 hx24 hx25; subst hx14 hx19 hx20 hx23 hx24 hx25; rfl
  rw [hrb_norm]; sym_steps to 0x64; simp only [hmadd, hlsr4, hand15, hcinc_nec]
  sym_steps to 0x6c; apply step_atom_ccmp_6c hcode; simp only [Carbon.conditionHolds_LS_subPState]; sym_branch hbr_skip
  · clear hrb_norm; rw [decide_eq_true_eq] at hbr_skip
    have hval_skip : addChunkBucketVal ptsNeeded chunk i curSet = curSet := by
      unfold addChunkBucketVal; dsimp only; simp [show ¬ (chunk.index.toNat < nec) by omega, show ¬ (len < nec) by omega, nec, len]
    rw [hval_skip] at hk
    refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
    have hrepack : (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
        ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗ A.Block bufPtr (cap * 4))) ⊢
        SortedSetPtOwn A.Block slotPtr .full curSet := by
      unfold SortedSetPtOwn SpqrFlatVecOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [show (ptListLeBytes curSet.vec).length / 4 = len by rw [hp_len]; omega, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hslot24, hp_len, hcap_ge, hc63, hc4_63, hne, hal2, hbnd⟩ (by sep_cancel)
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗ A.Block bufPtr (cap * 4))) ∗
      A.Heap remP remS ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
      ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR) ?_
    sep_rw [hrepack]; sep_rw [A.Heap_mono (Nat.sub_le remP bucketPhys) (Nat.sub_le remS bucketSlots)]; sep_cancel
  · clear hrb_norm; rw [decide_eq_false_iff_not] at hbr_skip
    set b0 := chunk.data.toList.getD (2 * i) 0#8; set b1 := chunk.data.toList.getD (2 * i + 1) 0#8
    set pt : Pt := { x := GF16.new chunk.index, y := GF16.new (u16FromBeBytes b0 b1) }
    have hval_push : addChunkBucketVal ptsNeeded chunk i curSet = (curSet.push pt).1 := by
      unfold addChunkBucketVal; dsimp only
      have hor : (chunk.index.toNat < nec || len < nec) = true := by
        rcases Classical.em (chunk.index.toNat < nec) with h1 | h1; { simp [h1] }; { simp [show len < nec by omega] }
      simpa [nec, len, b0, b1, pt] using congrArg (fun c : Bool => if c then (curSet.push pt).1 else curSet) hor
    rw [hval_push] at hk
    have hcsplit := chunk_pair_split chunkPtr dqChunk chunk.data.toList i hi16 chunk.data.toList_length hchunk_bnd
    have hlsl_i : (BitVec.ofNat 64 i) <<< 1 = BitVec.ofNat 64 (2 * i) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq, show i * 2 ^ 1 = 2 * i by omega, Nat.mod_eq_of_lt (by omega : 2 * i < 2 ^ 64)]
    rw [hcsplit, ← hlsl_i]; sym_steps; simp only [hmadd]; rw [hlsl_i]
    refine reaches_perm_from_2nd (Q_rest := StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
        ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
        ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
        ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap remP remS ∗ frameR) ?_ (by rw [hcsplit]; unfold ptsToU16; sep_perm)
    have hy_tr : (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 (b1 ++ b0))))).truncate 16 = pt.y.value := rev16_y_eq b0 b1
    have hx_tr : BitVec.truncate 16 (chunk.index.zeroExtend 64) = pt.x.value := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth, pt, GF16.new]
    sym_branch hbr_empty
    · have hlen0 : len = 0 := by
        rw [beq_iff_eq] at hbr_empty; have ht := congrArg BitVec.toNat hbr_empty
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at ht
      have hvec_nil : curSet.vec = [] := List.eq_nil_of_length_eq_zero hlen0
      have hpush_nil : (curSet.push pt).1 = { vec := [pt] } := by cases curSet with | mk v => dsimp at hvec_nil; subst hvec_nil; rfl
      rw [hpush_nil] at hk; sym_steps; sym_branch hbr_cap0
      · have hcap0 : cap = 0 := by
          rw [beq_iff_eq] at hbr_cap0; have ht := congrArg BitVec.toNat hbr_cap0
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
        subst hcap0; simp only [↓reduceIte, emp_sepConj]
        have _hv188 := hpl.ven_add_chunk 0x188 (by decide); sym_steps
        obtain ⟨hf_max, hf_p, hf_s⟩ := hfresh_ok
        have hf_pure : slotPtr = slotPtr ∧ slotPtr.toNat + 16 ≤ 2 ^ 64 ∧ 4 * 4 ≤ A.maxReq ∧
            A.allocPhys 16 ≤ remP ∧ A.allocSlots 16 ≤ remS := ⟨rfl, by omega, hf_max, by omega, by omega⟩
        have hfresh := grow_one_pt_fresh_alloc_ok A hpl.rawVec hraw_ctx hshim slotPtr bufPtr remP remS
        sym_call hfresh; have hsimd_f := simdCalleeSaved_of_cs hsimd ‹CalleeSavedPreserved _ _›
        refine reaches_pull_exists_pure_mid4 fun newPtr ⟨hne_new, hal16_new, _, hbnd_new⟩ => ?_
        rw [show ptsToUninit newPtr 16 = ptsToUninit newPtr (2 + (2 + 12)) from rfl,
          ptsToUninit_add (addr := newPtr) (m := 2) (n := 2 + 12) (by decide),
          ptsToUninit_add (addr := newPtr + 2#64) (m := 2) (n := 12) (by decide),
          show newPtr + 2#64 + 2#64 = newPtr + 4#64 by rw [BitVec.add_assoc]; rfl]
        sym_steps to 0x40
        simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hx_tr]
        rw [show BitVec.truncate 16 _ = pt.y.value from hy_tr]
        refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd_f simdCalleeSaved_eq)) ?_
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo newPtr .full (leBytes16 pt.x.value) ∗ ptsTo (newPtr + 2#64) .full (leBytes16 pt.y.value)) ∗
          (ptsToU64 slotPtr .full 4#64 ∗ ptsToU64 (slotPtr + 8#64) .full newPtr ∗
            ptsToU64 (slotPtr + 16#64) .full 1#64 ∗ ptsToUninit (newPtr + 4#64) 12 ∗ A.Block newPtr 16) ∗
          A.Heap (remP - A.allocPhys 16) (remS - A.allocSlots 16) ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR) ?_
        rw [write_pt_bytes, show leBytes16 pt.x.value ++ leBytes16 pt.y.value = ptListLeBytes [pt] by rw [ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil], ← sepConj_assoc]
        sep_rw [pack_sortedSetPtOwn (block := A.Block) (cap := 4) (vec := [pt]) hslot24 (by simp) (by decide) (by decide) hne_new (by omega) (by omega) (by decide)]
        sep_rw [A.Heap_mono (by omega : remP - bucketPhys ≤ remP - A.allocPhys 16) (by omega : remS - bucketSlots ≤ remS - A.allocSlots 16)]; sep_cancel
      · have hcap_pos : 1 ≤ cap := by
          by_contra hc0; have h0 : cap = 0 := by omega
          rw [beq_eq_false_iff_ne, h0] at hbr_cap0; exact hbr_cap0 rfl
        simp only [show cap ≠ 0 by omega, ↓reduceIte, hvec_nil, ptListLeBytes_nil, ptsTo_nil, emp_sepConj, hlen0, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
        rw [show ptsToUninit bufPtr (cap * 4) = ptsToUninit bufPtr (2 + (2 + (cap - 1) * 4)) by congr 1; omega,
          ptsToUninit_add (addr := bufPtr) (m := 2) (n := 2 + (cap - 1) * 4) (by omega),
          ptsToUninit_add (addr := bufPtr + 2#64) (m := 2) (n := (cap - 1) * 4) (by omega),
          show bufPtr + 2#64 + 2#64 = bufPtr + 4#64 by rw [BitVec.add_assoc]; rfl]
        sym_steps to 0x40; simp only [hx_tr]
        rw [show BitVec.truncate 16 _ = pt.y.value from hy_tr]
        refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
        refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full (leBytes16 pt.x.value) ∗ ptsTo (bufPtr + 2#64) .full (leBytes16 pt.y.value)) ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full 1#64 ∗
            ptsToUninit (bufPtr + 4#64) ((cap - 1) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
          A.Heap remP remS ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR) ?_
        rw [write_pt_bytes, show leBytes16 pt.x.value ++ leBytes16 pt.y.value = ptListLeBytes [pt] by rw [ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil], ← sepConj_assoc]
        sep_rw [pack_sortedSetPtOwn (block := A.Block) (cap := cap) (vec := [pt]) hslot24 (by omega) hc63 hc4_63 hne hal2 hbnd hcap_pos]
        sep_rw [A.Heap_mono (Nat.sub_le remP bucketPhys) (Nat.sub_le remS bucketSlots)]; sep_cancel
    · have hlen_pos : 1 ≤ len := by
        by_contra h0; have hz : len = 0 := by omega
        rw [beq_eq_false_iff_ne, hz] at hbr_empty; exact hbr_empty rfl
      have hcap_pos : 1 ≤ cap := by omega
      simp only [show cap ≠ 0 by omega, ↓reduceIte]
      have hlast_lt : len - 1 < curSet.vec.length := by omega
      set last := curSet.vec[len - 1]'hlast_lt
      have hgetLast : curSet.vec.getLast? = some last := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt]
      have hfocus_last : ptsTo bufPtr .full (ptListLeBytes curSet.vec) =
          (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (len - 1))) ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 ((len - 1) * 4)) .full last.x.value ∗
            ptsToU16 (bufPtr + BitVec.ofNat 64 ((len - 1) * 4) + 2#64) .full last.y.value) :=
        pt_focus_last bufPtr curSet.vec hlen_pos (by omega)
      have hlsl_len : (BitVec.ofNat 64 len) <<< 2 = BitVec.ofNat 64 (len * 4) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.shiftLeft_eq, show len * 2 ^ 2 = len * 4 by omega, Nat.mod_eq_of_lt (by omega : len * 4 < 2 ^ 64)]
      have hx9_eq_p : bufPtr + BitVec.ofNat 64 (len * 4) = (bufPtr + BitVec.ofNat 64 ((len - 1) * 4)) + 4#64 := by
        rw [bv_add_ofNat_add, show (len - 1) * 4 + 4 = len * 4 by omega]
      rw [hfocus_last]; sym_steps to 0x8c; simp only [hlsl_len]; rw [hx9_eq_p]
      generalize hpLast : bufPtr + BitVec.ofNat 64 ((len - 1) * 4) = pLast
      sym_steps; rw [hw10_eval chunk.index last.x.value]
      rcases Nat.lt_trichotomy pt.x.value.toNat last.x.value.toNat with hlt_last | heq_nat | hgt_last
      · subst hpLast; rw [← hx9_eq_p]
        simp only [show chunk.index.toNat ≠ last.x.value.toNat by dsimp [pt, GF16.new] at hlt_last; omega,
          show ¬ (last.x.value.toNat < chunk.index.toNat) by dsimp [pt, GF16.new] at hlt_last; omega, ↓reduceIte]
        have hpush_lt : (curSet.push pt).1 = (curSet.replace pt).1 := by
          unfold SortedSetPt.push; rw [hgetLast]; dsimp only [Pt.cmp]; rw [compare_lt_iff_lt.mpr hlt_last]
        rw [hpush_lt] at hk; sym_steps to 0xec
        refine reaches_perm_from_2nd (add_chunk_replace_ec A bucketPhys bucketSlots slotPtr bufPtr curSet pt cap remP remS
            (ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR)
            rb _ postGoal hpl hcode hraw_ctx hmemmove hgrow_ok hwf_cur hlen_pos hcap_ge hslot24 hc63 hc4_63 hne hal2 hbnd
            hlt_last hp_bud hs_bud rfl rfl rfl rfl hy_tr rfl hsp_align (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)
            fun rb_d hd14 hd19 hd20 hd23 hd24 hd25 hd29 hdsp hdsimd => ?_) (by rw [hfocus_last]; unfold ptsToU16; sep_perm)
        exact reaches_perm_from_2nd (hk rb_d hd14 hd19 hd20 hd23 hd24 hd25 hd29 hdsp hdsimd) (by sep_perm)
      · simp only [show chunk.index.toNat = last.x.value.toNat by simpa [pt, GF16.new] using heq_nat, ↓reduceIte]
        have hpush_eq : (curSet.push pt).1 = { vec := curSet.vec.dropLast ++ [pt] } := by
          unfold SortedSetPt.push; rw [hgetLast]; dsimp only [Pt.cmp]; rw [compare_eq_iff_eq.mpr heq_nat]
        rw [hpush_eq, List.dropLast_eq_take] at hk; sym_steps to 0x40; subst hpLast; simp only [hx_tr]
        rw [show BitVec.truncate 16 _ = pt.y.value from hy_tr]
        have htake_len : (curSet.vec.take (len - 1)).length = len - 1 := List.length_take_of_le (by omega)
        have hnew_len : (curSet.vec.take (len - 1) ++ [pt]).length = len := by simp [htake_len]; omega
        refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
        unfold ptsToU16; rw [← hx9_eq_p]
        refine Entails.trans (by rw [bv_add_ofNat_add]; sep_perm : _ ⊢ (ptsTo bufPtr .full (ptListLeBytes (curSet.vec.take (len - 1))) ∗
            (ptsTo (bufPtr + BitVec.ofNat 64 ((len - 1) * 4)) .full (leBytes16 pt.x.value) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 ((len - 1) * 4 + 2)) .full (leBytes16 pt.y.value))) ∗
          (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
          A.Heap remP remS ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR) ?_
        have hjoin_l := pt_join_snoc bufPtr (curSet.vec.take (len - 1)) pt (by rw [htake_len]; omega)
        rw [htake_len] at hjoin_l; rw [hjoin_l, ← sepConj_assoc]
        have hpack := pack_sortedSetPtOwn (block := A.Block) (cap := cap) (vec := curSet.vec.take (len - 1) ++ [pt]) hslot24 (by rw [hnew_len]; omega) hc63 hc4_63 hne hal2 hbnd hcap_pos
        rw [hnew_len] at hpack; sep_rw [hpack]
        sep_rw [A.Heap_mono (Nat.sub_le remP bucketPhys) (Nat.sub_le remS bucketSlots)]; sep_cancel
      · subst hpLast; rw [← hx9_eq_p]
        simp only [show chunk.index.toNat ≠ last.x.value.toNat by dsimp [pt, GF16.new] at hgt_last; omega,
          show last.x.value.toNat < chunk.index.toNat by simpa [pt, GF16.new] using hgt_last, ↓reduceIte]
        have hpush_gt : (curSet.push pt).1 = { vec := curSet.vec ++ [pt] } := by
          unfold SortedSetPt.push; rw [hgetLast]; dsimp only [Pt.cmp]; rw [compare_gt_iff_gt.mpr hgt_last]
        rw [hpush_gt] at hk; sym_steps to 0xac
        refine reaches_perm_from_2nd (Q_rest := StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
            ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 len) ∗ ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗ A.Block bufPtr (cap * 4) ∗
            ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
            ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap remP remS ∗ frameR) ?_ (by rw [hfocus_last]; unfold ptsToU16; sep_perm)
        sym_steps; sym_branch hbr_full
        · have hlen_eq_cap : len = cap := by
            rw [beq_iff_eq] at hbr_full; have ht := congrArg BitVec.toNat hbr_full
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht
          subst hlen_eq_cap; have _hv198 := hpl.ven_add_chunk 0x198 (by decide); sym_steps
          obtain ⟨hgrow_max, hgrow_p, hgrow_s⟩ := hgrow_ok len hlen65536
          have hgrow_pure : slotPtr = slotPtr ∧ slotPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ len ∧ bufPtr ≠ 0#64 ∧
              (ptListLeBytes curSet.vec).length ≤ 4 * len ∧ 4 * rawVecGrowOneCap len ≤ A.maxReq ∧
              A.reallocPhys (4 * rawVecGrowOneCap len) ≤ remP ∧ A.reallocSlots (4 * rawVecGrowOneCap len) ≤ remS :=
            ⟨rfl, by omega, hlen_pos, hne, by omega, hgrow_max, by omega, by omega⟩
          have hgrow := grow_one_pt_grow_alloc_ok A hpl.rawVec hraw_ctx slotPtr bufPtr len (ptListLeBytes curSet.vec) remP remS
          rw [show (len * 4 : Nat) = (ptListLeBytes curSet.vec).length by omega,
            show ((len - len) * 4 : Nat) = 4 * len - (ptListLeBytes curSet.vec).length by omega,
            show A.Block bufPtr (ptListLeBytes curSet.vec).length = A.Block bufPtr (4 * len) by rw [hp_len]; congr 1; omega]
          sym_call hgrow; have hsimd_g := simdCalleeSaved_of_cs hsimd ‹CalleeSavedPreserved _ _›
          refine reaches_pull_exists_pure_mid4 fun newPtr ⟨hne_new, hal16_new, _, hbnd_new⟩ => ?_
          set newCap := rawVecGrowOneCap len
          have hnewCap_gt : len < newCap := by dsimp [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split <;> omega
          have hnewCap_max : newCap ≤ 131072 := by dsimp [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split <;> omega
          rw [hp_len, show 4 * newCap - len * 4 = 2 + (2 + (newCap - (len + 1)) * 4) by omega,
            ptsToUninit_add (m := 2) (n := 2 + (newCap - (len + 1)) * 4) (by omega),
            ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 (len * 4) + 2#64) (m := 2) (n := (newCap - (len + 1)) * 4) (by omega)]
          simp only [bv_add_ofNat_add, show len * 4 + 2 + 2 = (len + 1) * 4 by omega]
          sym_steps to 0x1b0; simp only [hlsl_len]
          sym_steps to 0x40; simp only [hx_tr]
          rw [show BitVec.truncate 16 _ = pt.y.value from hy_tr, ← @BitVec.ofNat_add 64 len 1, Nat.mul_comm 4 newCap]
          rw [Nat.mul_comm 4 newCap] at hgrow_p hgrow_s
          have hsnoc_len : (curSet.vec ++ [pt]).length = len + 1 := by simp [len]
          refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd_g simdCalleeSaved_eq)) ?_
          refine Entails.trans (by sep_perm : _ ⊢ (ptsTo newPtr .full (ptListLeBytes curSet.vec) ∗
              (ptsTo (newPtr + BitVec.ofNat 64 (len * 4)) .full (leBytes16 pt.x.value) ∗
                ptsTo (newPtr + BitVec.ofNat 64 (len * 4 + 2)) .full (leBytes16 pt.y.value))) ∗
            (ptsToU64 slotPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (slotPtr + 8#64) .full newPtr ∗
              ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (len + 1)) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 ((len + 1) * 4)) ((newCap - (len + 1)) * 4) ∗ A.Block newPtr (newCap * 4)) ∗
            A.Heap (remP - A.reallocPhys (newCap * 4) + A.freeRefund (4 * len)) (remS - A.reallocSlots (newCap * 4)) ∗
            StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
            ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR) ?_
          rw [pt_join_snoc newPtr curSet.vec pt (by omega), ← hsnoc_len, ← sepConj_assoc]
          sep_rw [pack_sortedSetPtOwn (block := A.Block) (cap := newCap) (vec := curSet.vec ++ [pt]) hslot24 (by rw [hsnoc_len]; omega) (by omega) (by omega) hne_new (by omega) (by omega) (by omega)]
          sep_rw [A.Heap_mono (by omega : remP - bucketPhys ≤ remP - A.reallocPhys (newCap * 4) + A.freeRefund (4 * len))
            (by omega : remS - bucketSlots ≤ remS - A.reallocSlots (newCap * 4))]; sep_cancel
        · have hcap_gt : len < cap := by
            have hne_c : len ≠ cap := fun he => by rw [beq_eq_false_iff_ne, he] at hbr_full; exact hbr_full rfl
            omega
          rw [show (cap - len) * 4 = 2 + (2 + (cap - (len + 1)) * 4) by omega,
            ptsToUninit_add (m := 2) (n := 2 + (cap - (len + 1)) * 4) (by omega),
            ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (len * 4) + 2#64) (m := 2) (n := (cap - (len + 1)) * 4) (by omega)]
          simp only [bv_add_ofNat_add, show len * 4 + 2 + 2 = (len + 1) * 4 by omega]
          sym_steps; sym_branch hbr_lo
          · simp only [hx_tr]; rw [show BitVec.truncate 16 _ = pt.y.value from hy_tr, ← @BitVec.ofNat_add 64 len 1]
            have hsnoc_len : (curSet.vec ++ [pt]).length = len + 1 := by simp [len]
            refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
            refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full (ptListLeBytes curSet.vec) ∗
                (ptsTo (bufPtr + BitVec.ofNat 64 (len * 4)) .full (leBytes16 pt.x.value) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (len * 4 + 2)) .full (leBytes16 pt.y.value))) ∗
              (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (len + 1)) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 ((len + 1) * 4)) ((cap - (len + 1)) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
              A.Heap remP remS ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
              ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗ frameR) ?_
            rw [pt_join_snoc bufPtr curSet.vec pt (by omega), ← hsnoc_len, ← sepConj_assoc]
            sep_rw [pack_sortedSetPtOwn (block := A.Block) (cap := cap) (vec := curSet.vec ++ [pt]) hslot24 (by rw [hsnoc_len]; omega) hc63 hc4_63 hne hal2 hbnd hcap_pos]
            sep_rw [A.Heap_mono (Nat.sub_le remP bucketPhys) (Nat.sub_le remS bucketSlots)]; sep_cancel
          · exfalso; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at hbr_lo; omega

private theorem add_chunk_outer_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (bucketPhys bucketSlots : Nat) (selfPtr chunkPtr : BitVec 64)
    (dqChunk : Dfrac) (chunk : Chunk) (ptsNeeded : Nat) (isComplete : Bool)
    (frameR : SepProp) (rb : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyAddChunkPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl)
    (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hfresh_ok : 4 * 4 ≤ A.maxReq ∧ A.allocPhys 16 ≤ bucketPhys ∧ A.allocSlots 16 ≤ bucketSlots)
    (hgrow_ok : ∀ c : Nat, c ≤ 65536 →
      4 * rawVecGrowOneCap c ≤ A.maxReq ∧
      A.reallocPhys (4 * rawVecGrowOneCap c) ≤ bucketPhys ∧
      A.reallocSlots (4 * rawVecGrowOneCap c) ≤ bucketSlots)
    (hptsN_lt : ptsNeeded < 2 ^ 64) (hchunk_bnd : chunkPtr.toNat + 0x22 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) :
    ∀ (rem i : Nat) (donePts remPts : List SortedSetPt) (remP remS : Nat) (rb_cur : MachineRegs),
      1 ≤ rem → i + rem = 16 → donePts.length = i → remPts.length = rem →
      PolyDecoderWf { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ remPts } →
      rem * bucketPhys ≤ remP → rem * bucketSlots ≤ remS →
      rb_cur.x14 = 1#64 → rb_cur.x19 = chunkPtr → rb_cur.x20 = selfPtr → rb_cur.x23 = BitVec.ofNat 64 i →
      rb_cur.x24 = chunk.index.zeroExtend 64 → rb_cur.x25 = 24#64 → rb_cur.sp.toNat % 16 = 0 → SimdCalleeSaved rb rb_cur →
      (∀ rb_end : MachineRegs, rb_end.x29 = rb_cur.x29 → rb_end.sp = rb_cur.sp → SimdCalleeSaved rb rb_end →
        Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x1dc)
          (ctx ∗ regsOwn rb_end ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
            SortedSetSliceOwn A.Block selfPtr .full
              (polyAddChunkLoopVal chunk i rem { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ remPts }).pts ∗
            ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsTo chunkPtr dqChunk chunk.data.toList ∗
            A.Heap (remP - rem * bucketPhys) (remS - rem * bucketSlots) ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x4c)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗
          SortedSetSliceOwn A.Block selfPtr .full (donePts ++ remPts) ∗
          ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
          ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap remP remS ∗ frameR) postGoal := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i donePts remPts remP remS rb_cur _ hi_rem hdone_len hrem_len hwf hp_bud hs_bud hx14 hx19 hx20 hx23 hx24 hx25 hsp_al hsimd hend
    rcases remPts with _ | ⟨curSet, tailPts⟩
    · simp at hrem_len
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hrem_len
      have hwf_cur : SortedSetPtWf curSet := hwf curSet (by simp)
      have hp1 : bucketPhys ≤ remP := by rw [Nat.succ_mul] at hp_bud; omega
      have hs1 : bucketSlots ≤ remS := by rw [Nat.succ_mul] at hs_bud; omega
      rw [sortedSetSliceOwn_append A.Block donePts (curSet :: tailPts) selfPtr, hdone_len]; dsimp only [SortedSetSliceOwn]
      refine reaches_perm_from_2nd (add_chunk_bucket_step A bucketPhys bucketSlots selfPtr chunkPtr dqChunk chunk ptsNeeded i curSet remP remS
        (SortedSetSliceOwn A.Block selfPtr .full donePts ∗ SortedSetSliceOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts ∗ frameR)
        rb rb_cur postGoal hpl hcode hraw_ctx hshim hmemmove hfresh_ok hgrow_ok (by omega) hptsN_lt hchunk_bnd hself_bnd hwf_cur hp1 hs1
        hx14 hx19 hx20 hx23 hx24 hx25 hsp_al hsimd fun rb_d hd14 hd19 hd20 hd23 hd24 hd25 hd29 hdsp hdsimd => ?_) (by sep_perm)
      set curSet' := addChunkBucketVal ptsNeeded chunk i curSet
      have hstep_eq := polyAddChunkStepVal_split chunk i (by omega) ptsNeeded isComplete donePts curSet tailPts hdone_len
      have hwf_next : PolyDecoderWf { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ (curSet' :: tailPts) } := by
        rw [← hstep_eq]; exact polyAddChunkStepVal_wf chunk i hwf
      have hd_norm : rb_d = { rb_d with x23 := BitVec.ofNat 64 i } := by cases rb_d; simp at hd23; subst hd23; rfl
      rw [hd_norm]; sym_steps; sym_branch hbr_eq16
      · clear hd_norm
        have hi1_16 : i + 1 = 16 := by
          rw [beq_iff_eq, ← @BitVec.ofNat_add 64 i 1] at hbr_eq16; have ht := congrArg BitVec.toNat hbr_eq16
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at ht
        have hrem0 : rem' = 0 := by omega
        subst hrem0
        have hloop1 : polyAddChunkLoopVal chunk i 1 { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ (curSet :: tailPts) } =
            { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ (curSet' :: tailPts) } := by unfold polyAddChunkLoopVal; rw [hstep_eq]; rfl
        rw [hdsp]; refine reaches_perm_from_2nd (hend _ hd29 rfl (simdCalleeSaved_trans hdsimd simdCalleeSaved_eq)) ?_
        rw [hloop1, Nat.one_mul, Nat.one_mul, sortedSetSliceOwn_append A.Block donePts (curSet' :: tailPts) selfPtr, hdone_len]; dsimp only [SortedSetSliceOwn]; sep_perm
      · clear hd_norm
        have hi1_ne16 : i + 1 ≠ 16 := fun he => by rw [beq_eq_false_iff_ne, ← @BitVec.ofNat_add 64 i 1, he] at hbr_eq16; exact hbr_eq16 rfl
        have hrem_pos : 1 ≤ rem' := by omega
        have hdone'_eq : donePts ++ (curSet' :: tailPts) = (donePts ++ [curSet']) ++ tailPts := by simp
        have hrejoin : (SortedSetPtOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) .full curSet' ∗
            SortedSetSliceOwn A.Block selfPtr .full donePts ∗ SortedSetSliceOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts) ⊢
            SortedSetSliceOwn A.Block selfPtr .full ((donePts ++ [curSet']) ++ tailPts) := by
          rw [← hdone'_eq, sortedSetSliceOwn_append A.Block donePts (curSet' :: tailPts) selfPtr, hdone_len]; dsimp only [SortedSetSliceOwn]; sep_perm
        rw [hdsp]
        refine reaches_perm_from_2nd (ih (i + 1) (donePts ++ [curSet']) tailPts (remP - bucketPhys) (remS - bucketSlots) _
          hrem_pos (by omega) (by simp [hdone_len]) hrem_len (by rwa [← hdone'_eq])
          (by rw [Nat.succ_mul] at hp_bud; omega) (by rw [Nat.succ_mul] at hs_bud; omega)
          hd14 hd19 hd20 (@BitVec.ofNat_add 64 i 1).symm hd24 hd25 hsp_al (simdCalleeSaved_trans hdsimd simdCalleeSaved_eq)
          fun rb_end he29 hesp hesimd => ?_)
          (by refine Entails.trans (by sep_perm : _ ⊢ (SortedSetPtOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) .full curSet' ∗
                SortedSetSliceOwn A.Block selfPtr .full donePts ∗ SortedSetSliceOwn A.Block (selfPtr + BitVec.ofNat 64 (i * 24) + 24#64) .full tailPts) ∗
              (StackBelow rb_cur.sp (112 + Nat.max A.allocStackNeed A.reallocStackNeed) ∗ ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
                ptsTo chunkPtr dqChunk chunk.data.toList ∗ A.Heap (remP - bucketPhys) (remS - bucketSlots) ∗ frameR)) ?_
              sep_rw [hrejoin]; sep_perm)
        have hloop_step : polyAddChunkLoopVal chunk i (rem' + 1) { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ (curSet :: tailPts) } =
            polyAddChunkLoopVal chunk (i + 1) rem' { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := (donePts ++ [curSet']) ++ tailPts } := by
          (conv_lhs => unfold polyAddChunkLoopVal; rw [hstep_eq, hdone'_eq])
        rw [Nat.sub_sub, Nat.add_comm bucketPhys, ← Nat.succ_mul,
          Nat.sub_sub, Nat.add_comm bucketSlots, ← Nat.succ_mul, ← hloop_step]
        exact hend rb_end (he29.trans hd29) hesp hesimd

set_option maxHeartbeats 400000 in
/-- Parametric `AllocIface` atom-level `AbiCallOk` contract for `<PolyDecoder as Decoder>::add_chunk`. -/
theorem poly_decoder_add_chunk_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (bucketPhys bucketSlots : Nat) (selfPtr chunkPtr : BitVec 64)
    (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyAddChunkPlacement pl) (hctx : ctx ⊢ SpqrPolyAddChunkCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hfresh_ok : 4 * 4 ≤ A.maxReq ∧ A.allocPhys 16 ≤ bucketPhys ∧ A.allocSlots 16 ≤ bucketSlots)
    (hgrow_ok : ∀ c : Nat, c ≤ 65536 →
      4 * rawVecGrowOneCap c ≤ A.maxReq ∧
      A.reallocPhys (4 * rawVecGrowOneCap c) ≤ bucketPhys ∧
      A.reallocSlots (4 * rawVecGrowOneCap c) ≤ bucketSlots) :
    AbiCallOk onExit (pl.atomAddr polyDecoderAddChunkAtom.id) ctx
      (polyDecoderAddChunkUnifiedSpec A.Heap A.Block bucketPhys bucketSlots
        selfPtr chunkPtr dqChunk dec chunk physAvail slotsAvail A.allocStackNeed A.reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl := Entails.trans hctx (by unfold SpqrPolyAddChunkCodeCtx; sep_cancel)
  have hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl := Entails.trans hctx (by unfold SpqrPolyAddChunkCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [polyDecoderAddChunkUnifiedSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hwf, hp_bud, hs_bud⟩ => ?_; subst hx0 hx1
  refine Reaches.mono_pre (by sep_perm : _ ⊢ PolyDecoderOwn A.Block rb.x0 .full dec ∗
    (ChunkOwn rb.x1 dqChunk chunk ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + (112 + Nat.max A.allocStackNeed A.reallocStackNeed)) ∗ A.Heap physAvail slotsAvail)) ?_
  unfold PolyDecoderOwn; rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pad
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hself_bnd, hpts16, hptsN_lt, hpad7⟩ => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ChunkOwn rb.x1 dqChunk chunk ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + (112 + Nat.max A.allocStackNeed A.reallocStackNeed)) ∗
      SortedSetSliceOwn A.Block rb.x0 .full dec.pts ∗ ptsToU64 (rb.x0 + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (rb.x0 + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗ ptsTo (rb.x0 + 0x189#64) .full pad ∗ A.Heap physAvail slotsAvail)) ?_
  unfold ChunkOwn; rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun hchunk_bnd => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗
    StackBelow rb.sp (96 + (112 + Nat.max A.allocStackNeed A.reallocStackNeed)) ∗ ptsToU16 (rb.x1 + 0x20#64) dqChunk chunk.index ∗
    (SortedSetSliceOwn A.Block rb.x0 .full dec.pts ∗ ptsToU64 (rb.x0 + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsTo rb.x1 dqChunk chunk.data.toList ∗ A.Heap physAvail slotsAvail ∗
      ptsToU8 (rb.x0 + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗ ptsTo (rb.x0 + 0x189#64) .full pad)) ?_
  sym_stack_alloc 96
  have hspFrame_toNat : (rb.sp - 96#64).toNat = rb.sp.toNat - 96 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hspFrame_align : (rb.sp - 96#64).toNat % 16 = 0 := by omega
  sym_steps to 0x4c
  simp only [Nat.add_sub_cancel_left]
  have hdec_eta : dec = { ptsNeeded := dec.ptsNeeded, isComplete := dec.isComplete, pts := [] ++ dec.pts } := by cases dec; rfl
  refine reaches_perm_from_2nd (add_chunk_outer_loop A bucketPhys bucketSlots rb.x0 rb.x1 dqChunk chunk dec.ptsNeeded dec.isComplete
    (ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (rb.sp - 96#64 + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗ ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsToU16 (rb.x1 + 0x20#64) dqChunk chunk.index ∗
      ptsToU8 (rb.x0 + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗ ptsTo (rb.x0 + 0x189#64) .full pad)
    rb _ hpl hcode hraw_ctx hshim hmemmove hfresh_ok hgrow_ok hptsN_lt hchunk_bnd hself_bnd 16 0 [] dec.pts physAvail slotsAvail _ (by omega) (by omega) rfl hpts16 (by rwa [← hdec_eta])
    hp_bud hs_bud rfl rfl rfl rfl rfl rfl hspFrame_align simdCalleeSaved_eq fun rb_end he29 hesp hesimd => ?_) (by sep_perm)
  have hval_eq : polyAddChunkLoopVal chunk 0 16 { ptsNeeded := dec.ptsNeeded, isComplete := dec.isComplete, pts := [] ++ dec.pts } =
      polyAddChunkVal dec chunk := by unfold polyAddChunkVal; rw [← hdec_eta]
  rw [hval_eq]; rcases polyAddChunkVal_fields dec chunk hpts16 with ⟨hout16, hout_nec, hout_comp⟩
  generalize hpts_out : (polyAddChunkVal dec chunk).pts = outPts at hout16 ⊢
  have hend_norm : rb_end = { rb_end with x29 := rb.sp - 96#64, sp := rb.sp - 96#64 } := by cases rb_end; simp at he29 hesp; subst he29 hesp; rfl
  rw [hend_norm]; have _hcs_init := hesimd.cs
  sym_steps; sym_stack_free; sym_ret; apply entails_bupd
  refine Entails.trans ?_ (sepExists_intro _ pad)
  simp only [hout_nec]
  exact pure_sepConj_intro_left ⟨by omega, hout16, by omega, hpad7⟩ (by sep_cancel)

/-- Atom-level `AbiCallOk` contract for `<PolyDecoder as Decoder>::add_chunk`. -/
theorem poly_decoder_add_chunk_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr chunkPtr : BitVec 64)
    (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyAddChunkPlacement pl) (hctx : ctx ⊢ SpqrPolyAddChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderAddChunkAtom.id) ctx
      (polyDecoderAddChunkSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec chunk physAvail slotsAvail allocSN reallocSN) :=
  poly_decoder_add_chunk_unified_atom_ok hdeps.toAllocIface addChunkBucketPhysCost addChunkBucketSlotsCost
    selfPtr chunkPtr dqChunk dec chunk physAvail slotsAvail hpl hctx hdeps.shim_ok hdeps.memmove_ok
    fresh_pt_cost_le (fun _ hc => grow_pt_cost_le hc)

theorem spqr_poly_decoder_add_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec : PolyDecoder) (chunk : Chunk)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat) (hpl : SpqrPolyAddChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyAddChunkCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx
      (polyDecoderAddChunkSpec m.Heap m.Block selfPtr chunkPtr dqChunk dec chunk physAvail slotsAvail allocSN reallocSN) := by
  rw [hpl.sym_add_chunk]; exact poly_decoder_add_chunk_atom_ok m selfPtr chunkPtr dqChunk dec chunk physAvail slotsAvail allocSN deallocSN reallocSN hpl hctx hdeps

end LibsignalBinary.Proofs.Spqr.PolyAddChunk
